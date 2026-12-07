#!/usr/bin/env python3
"""
Verification, anti-tamper, milestone-binding, and anti-cheat guard for Deepmodeling-math/t2-crypto.

Checks:
  1. Protected-path & spec immutability guard (SHA-256 manifest + git diff against --base-ref)
     covering T2Crypto/Spec.lean, T2Crypto/Suggested.lean, T2Crypto.lean,
     lakefile.toml, lean-toolchain, lake-manifest.json, scripts/, .github/, and roadmap.json bindings.
  2. Static anti-cheat guard on T2Crypto.lean, T2Crypto/Spec.lean, and T2Crypto/Proofs/**/*.lean
     (forbids sorry/admit/axiom/unsafe/native_decide/bv_decide/metaprogramming/blanket Mathlib import
     and unauthorized .lean files outside T2Crypto/Proofs/).
  3. Lean 4 kernel build (`lake build`), dynamic milestone & reduction `example` type verification,
     and `#print axioms` whitelist check (only {propext, Classical.choice, Quot.sound} allowed).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT_MODULE = "T2Crypto"
REPO_FULL = "Deepmodeling-math/t2-crypto"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PROTECTED_EXACT_FILES = (
    f"{ROOT_MODULE}/Spec.lean",
    f"{ROOT_MODULE}/Suggested.lean",
    f"{ROOT_MODULE}.lean",
    "lakefile.toml",
    "lean-toolchain",
    "lake-manifest.json",
)
PROTECTED_PREFIXES = (
    "scripts/",
    ".github/",
)
CHECKSUM_MANIFEST_REL = "scripts/spec_checksums.json"

# Forbidden standalone tokens in T2Crypto/Proofs/**/*.lean and T2Crypto.lean
FORBIDDEN_PROOF_TOKENS = [
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "native_decide",
    "bv_decide",
    "ofReduceBool",
    "trustCompiler",
    "macro",
    "macro_rules",
    "elab",
    "elab_rules",
    "syntax",
    "declare_syntax_cat",
]

# Additional forbidden patterns (applied after stripping comments/strings)
FORBIDDEN_PATTERNS = [
    (re.compile(r"(?m)^\s*import\s+Mathlib\s*$"), "blanket `import Mathlib` (use fine-grained `import Mathlib.<Module>`)"),
    (re.compile(rf"(?m)^\s*import\s+{re.escape(ROOT_MODULE)}\.Suggested\b"), f"importing `{ROOT_MODULE}.Suggested` in verified code"),
    (re.compile(r"@\[\s*(?:implemented_by|extern)\b"), "FFI/runtime override attribute"),
    (re.compile(r"\bset_option\s+debug\."), "`set_option debug.*` override"),
]


def is_protected_path(rel: str) -> bool:
    rel = rel.lstrip("./")
    return rel in PROTECTED_EXACT_FILES or any(rel.startswith(p) for p in PROTECTED_PREFIXES)


def is_ignored_cache_path(rel: str) -> bool:
    parts = Path(rel).parts
    return "__pycache__" in parts or rel.endswith(".pyc")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_roadmap_bindings_hash(roadmap_data: dict) -> str:
    """Hash the immutable binding schema of roadmap.json (allows status/owner updates only)."""
    immutable = {
        "repo": roadmap_data.get("repo"),
        "lean_toolchain": roadmap_data.get("lean_toolchain"),
        "spec_files": roadmap_data.get("spec_files", []),
        "milestones": [
            {
                "id": m.get("id"),
                "file": m.get("file"),
                "declarations": m.get("declarations", []),
                "bindings": m.get("bindings", []),
            }
            for m in roadmap_data.get("milestones", [])
        ],
    }
    payload = json.dumps(immutable, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def enumerate_protected_files_for_manifest(repo_root: Path) -> list[str]:
    """Return sorted relative paths of all protected files that belong in spec_checksums.json."""
    found: set[str] = set()
    for rel in PROTECTED_EXACT_FILES:
        if (repo_root / rel).is_file():
            found.add(rel)
    for prefix in PROTECTED_PREFIXES:
        base_dir = repo_root / prefix.rstrip("/")
        if base_dir.is_dir():
            for p in base_dir.rglob("*"):
                if not p.is_file():
                    continue
                rel = p.relative_to(repo_root).as_posix()
                if rel == CHECKSUM_MANIFEST_REL or is_ignored_cache_path(rel):
                    continue
                found.add(rel)
    return sorted(found)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 line comments (-- ...), nested block comments (/- ... -/), and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def check_static_file(repo_root: Path, path: Path, is_spec: bool = False) -> list[str]:
    errors: list[str] = []
    rel = path.relative_to(repo_root).as_posix()
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    tokens_to_ban = ["sorry", "sorryAx", "admit", "axiom", "unsafe"] if is_spec else FORBIDDEN_PROOF_TOKENS
    for tok in tokens_to_ban:
        pattern = re.compile(rf"(?<![A-Za-z0-9_'])\b{re.escape(tok)}\b(?![A-Za-z0-9_'])")
        for m in pattern.finditer(cleaned):
            line_no = cleaned.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line_no}: forbidden token `{tok}`")

    if not is_spec:
        for pat, desc in FORBIDDEN_PATTERNS:
            for m in pat.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line_no}: forbidden construct: {desc}")

    return errors


def check_unauthorized_lean_files(repo_root: Path) -> list[str]:
    """Ensure contributors do not smuggle .lean files outside T2Crypto/Proofs/."""
    errors: list[str] = []
    allowed_exact = {
        f"{ROOT_MODULE}.lean",
        f"{ROOT_MODULE}/Spec.lean",
        f"{ROOT_MODULE}/Suggested.lean",
    }
    proofs_prefix = f"{ROOT_MODULE}/Proofs/"
    for p in sorted(repo_root.rglob("*.lean")):
        rel = p.relative_to(repo_root).as_posix()
        parts = p.relative_to(repo_root).parts
        if parts and parts[0] in {".lake", ".git"}:
            continue
        if rel in allowed_exact or rel.startswith(proofs_prefix):
            continue
        errors.append(
            f"Unauthorized Lean source file `{rel}` outside `{proofs_prefix}` "
            f"(proof PRs may only add/modify files under `{proofs_prefix}`)"
        )
    return errors


def load_trusted_roadmap(repo_root: Path, base_ref: str | None, allow_spec_change: bool) -> tuple[dict | None, list[str]]:
    errors: list[str] = []
    roadmap_path = repo_root / "roadmap.json"
    if not roadmap_path.exists():
        return None, ["Missing `roadmap.json`"]

    try:
        head_roadmap = json.loads(roadmap_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return None, [f"Invalid JSON in `roadmap.json`: {exc}"]

    if base_ref and not allow_spec_change:
        proc = subprocess.run(
            ["git", "show", f"{base_ref}:roadmap.json"],
            cwd=repo_root,
            capture_output=True,
            text=True,
        )
        if proc.returncode == 0:
            try:
                base_roadmap = json.loads(proc.stdout)
                if canonical_roadmap_bindings_hash(base_roadmap) != canonical_roadmap_bindings_hash(head_roadmap):
                    errors.append(
                        "PR modifies immutable milestone bindings/files in `roadmap.json` "
                        "(only `status` and `owner` may change in proof PRs)"
                    )
                # Use base bindings as authoritative, merged with HEAD status for DONE-claim checks
                head_status = {m["id"]: m.get("status") for m in head_roadmap.get("milestones", []) if "id" in m}
                merged = json.loads(json.dumps(base_roadmap))
                for m in merged.get("milestones", []):
                    if m.get("id") in head_status:
                        m["status"] = head_status[m["id"]]
                return merged, errors
            except Exception as exc:
                errors.append(f"Failed parsing `{base_ref}:roadmap.json`: {exc}")

    return head_roadmap, errors


def check_protected_immutability(
    repo_root: Path,
    manifest_path: Path,
    base_ref: str | None,
    allow_spec_change: bool,
) -> list[str]:
    if allow_spec_change:
        return []

    errors: list[str] = []

    # 1. Verify SHA-256 manifest (covers specs, root module, build configs, scripts/, .github/, roadmap bindings)
    if not manifest_path.exists():
        errors.append(f"Missing protected-file checksum manifest: {manifest_path}")
    else:
        raw_manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        file_hashes = raw_manifest.get("files", raw_manifest)

        # Every expected protected file must exist and match SHA-256
        for rel, expected in sorted(file_hashes.items()):
            if not isinstance(expected, str):
                continue
            fpath = repo_root / rel
            if not fpath.exists():
                errors.append(f"Protected file missing: `{rel}`")
                continue
            actual = sha256_file(fpath)
            if expected != actual:
                errors.append(
                    f"Protected file modified (`{rel}`): SHA-256 {actual[:12]} != expected {expected[:12]}"
                )

        # Every required exact protected file must be covered by the manifest
        for rel in PROTECTED_EXACT_FILES:
            if rel not in file_hashes:
                errors.append(f"Manifest missing required protected file entry: `{rel}`")

        # Reject any unexpected extra file added under scripts/ or .github/
        present_protected = set(enumerate_protected_files_for_manifest(repo_root))
        extra = sorted(present_protected - set(file_hashes.keys()))
        for rel in extra:
            errors.append(f"Unexpected protected file added outside manifest: `{rel}`")

        # Verify immutable roadmap bindings hash
        expected_roadmap_hash = raw_manifest.get("roadmap_bindings_sha256")
        roadmap_path = repo_root / "roadmap.json"
        if expected_roadmap_hash and roadmap_path.exists():
            try:
                actual_roadmap_hash = canonical_roadmap_bindings_hash(
                    json.loads(roadmap_path.read_text(encoding="utf-8"))
                )
                if actual_roadmap_hash != expected_roadmap_hash:
                    errors.append(
                        f"Protected `roadmap.json` milestone bindings modified: "
                        f"SHA-256 {actual_roadmap_hash[:12]} != expected {expected_roadmap_hash[:12]}"
                    )
            except Exception as exc:
                errors.append(f"Failed to verify `roadmap.json` bindings hash: {exc}")

    # 2. If base_ref provided, check committed PR diff (`base_ref...HEAD`), working-tree diff, and untracked files
    if base_ref:
        diff_cmds = [
            (["git", "diff", "--name-only", f"{base_ref}...HEAD"], "committed PR diff"),
            (["git", "diff", "--name-only", base_ref], "working-tree diff"),
            (["git", "ls-files", "--others", "--exclude-standard"], "untracked files"),
        ]
        reported: set[str] = set()
        for cmd, label in diff_cmds:
            proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True)
            if proc.returncode != 0:
                errors.append(f"git check ({label}) against `{base_ref}` failed: {proc.stderr.strip()}")
                continue
            for line in proc.stdout.splitlines():
                rel = line.strip()
                if not rel or is_ignored_cache_path(rel):
                    continue
                if is_protected_path(rel) and rel not in reported:
                    reported.add(rel)
                    errors.append(
                        f"PR modifies/adds protected file `{rel}` ({label}; not allowed in proof PRs)"
                    )

    return errors


def extract_proof_declarations(path: Path) -> tuple[list[str], list[str]]:
    """
    Extract fully-qualified public declarations from a Lean file (tracking namespace/section scopes).
    Returns (theorem_like_decls, all_public_decls).
    """
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    scope_stack: list[tuple[str, str | None]] = []
    theorem_decls: list[str] = []
    all_decls: list[str] = []

    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    sec_open_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
    scope_end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*"
        r"((?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)"
        r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
    )

    for line in cleaned.splitlines():
        m_ns = ns_open_re.match(line)
        if m_ns:
            scope_stack.append(("ns", m_ns.group(1)))
            continue

        m_sec = sec_open_re.match(line)
        if m_sec:
            scope_stack.append(("sec", m_sec.group(1)))
            continue

        m_end = scope_end_re.match(line)
        if m_end:
            target = m_end.group(1)
            if target is None:
                if scope_stack:
                    scope_stack.pop()
            elif scope_stack:
                kind, name = scope_stack[-1]
                if name == target:
                    scope_stack.pop()
                elif kind == "ns" and name and name.endswith("." + target):
                    scope_stack[-1] = ("ns", name[: -(len(target) + 1)])
                else:
                    # Search backwards for matching named scope
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == target:
                            del scope_stack[idx:]
                            break
                    else:
                        scope_stack.pop()
            continue

        m_decl = decl_re.match(line)
        if m_decl:
            mods = m_decl.group(1) or ""
            kind = m_decl.group(2)
            name = m_decl.group(3)
            if re.search(r"\bprivate\b", mods):
                continue
            ns_parts = [s_name for s_kind, s_name in scope_stack if s_kind == "ns" and s_name]
            prefix = ".".join(ns_parts)
            fqn = f"{prefix}.{name}" if prefix else name
            all_decls.append(fqn)
            if kind in {"theorem", "lemma"}:
                theorem_decls.append(fqn)

    return theorem_decls, all_decls


def find_lake_binary() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file() and os.access(elan_lake, os.X_OK):
        return str(elan_lake)
    return None


def collect_milestone_checks(
    repo_root: Path,
    roadmap: dict | None,
    all_public_decls: set[str],
) -> tuple[list[tuple[str, str, str]], list[tuple[str, str, str]], list[str]]:
    """
    Build direct milestone proof binding checks and reduction chain checks.
    Returns (direct_checks, reduction_checks, errors).
      - direct_checks: list of (milestone_id, target_prop, proof_decl)
      - reduction_checks: list of (milestone_id, target_prop, reduction_decl)
    """
    direct_checks: list[tuple[str, str, str]] = []
    reduction_checks: list[tuple[str, str, str]] = []
    errors: list[str] = []

    if not roadmap:
        return direct_checks, reduction_checks, ["Cannot verify milestone bindings: roadmap.json not loaded"]

    known_reduction_decls: set[str] = set()

    for m in roadmap.get("milestones", []):
        m_id = m.get("id", "?")
        m_file = m.get("file", "")
        m_exists = bool(m_file) and (repo_root / m_file).exists()
        m_done = m.get("status") == "DONE"
        bindings = m.get("bindings", [])
        milestone_matched_any = False

        for b in bindings:
            target_prop = b["target_prop"]
            proof_candidates = [b["proof_decl"]] + list(b.get("proof_aliases", []))
            reduction_candidates = list(b.get("reduction_decls", []))
            known_reduction_decls.update(reduction_candidates)

            found_proofs = [d for d in proof_candidates if d in all_public_decls]
            found_reductions = [d for d in reduction_candidates if d in all_public_decls]

            if found_proofs or found_reductions:
                milestone_matched_any = True

            for d in found_proofs:
                direct_checks.append((m_id, target_prop, d))
            for r in found_reductions:
                reduction_checks.append((m_id, target_prop, r))

            if m_done and not found_proofs:
                errors.append(
                    f"Milestone {m_id} is marked `DONE`, but required direct proof declaration "
                    f"`{b['proof_decl']}` (type `{target_prop}`) was not found."
                )

        if m_exists and not m_done and bindings and not milestone_matched_any:
            expected_proofs = [b["proof_decl"] for b in bindings]
            expected_reds = [r for b in bindings for r in b.get("reduction_decls", [])[:1]]
            errors.append(
                f"Milestone file `{m_file}` exists for {m_id}, but defines neither an expected proof "
                f"declaration ({expected_proofs}) nor a canonical reduction ({expected_reds})."
            )

    # Catch unregistered `*_reduce` public declarations so reductions cannot bypass target verification
    for decl in sorted(all_public_decls):
        if decl.endswith("_reduce") and decl not in known_reduction_decls:
            errors.append(
                f"Unregistered reduction declaration `{decl}`: name reductions using a milestone entry "
                f"from `roadmap.json` (e.g. `{ROOT_MODULE}.Proofs.M3_reduce`) so CI can type-verify its target."
            )

    return direct_checks, reduction_checks, errors


def run_lean_checks(
    repo_root: Path,
    proof_files: list[Path],
    roadmap: dict | None,
    require_lean: bool,
) -> list[str]:
    lake_bin = find_lake_binary()
    if not lake_bin:
        msg = "Lean/Lake binary not found on PATH."
        if require_lean:
            return [msg]
        print(f"[SKIP] {msg} Skipping Lean kernel build, binding & axiom checks.")
        return []

    errors: list[str] = []
    modules: list[str] = [ROOT_MODULE]
    theorem_decls: list[str] = []
    all_public_decls: list[str] = []

    for pf in sorted(proof_files):
        rel = pf.relative_to(repo_root).with_suffix("")
        mod = ".".join(rel.parts)
        modules.append(mod)
        thms, pubs = extract_proof_declarations(pf)
        theorem_decls.extend(thms)
        all_public_decls.extend(pubs)

    # Deduplicate preserving order
    theorem_decls = list(dict.fromkeys(theorem_decls))
    all_public_decls_set = set(all_public_decls)

    # 1. Build root library and every proof module
    print(f"[INFO] Running `{lake_bin} build {' '.join(modules)}`...")
    build_proc = subprocess.run(
        [lake_bin, "build", *modules],
        cwd=repo_root,
        capture_output=True,
        text=True,
    )
    if build_proc.stdout:
        print(build_proc.stdout)
    if build_proc.stderr:
        print(build_proc.stderr, file=sys.stderr)
    if build_proc.returncode != 0:
        errors.append(f"`lake build` failed with exit code {build_proc.returncode}")
        return errors

    combined_out = (build_proc.stdout or "") + "\n" + (build_proc.stderr or "")
    if "declaration uses 'sorry'" in combined_out or "declaration uses `sorry`" in combined_out:
        errors.append("`lake build` reported a declaration using `sorry`")

    # 2. Milestone direct proof & reduction binding checks (`example : <TargetProp> := <ProofTerm>`)
    direct_checks, reduction_checks, bind_meta_errors = collect_milestone_checks(
        repo_root, roadmap, all_public_decls_set
    )
    errors.extend(bind_meta_errors)

    if direct_checks or reduction_checks:
        bind_lines = [f"import {m}" for m in modules]
        bind_lines.append("")
        if reduction_checks:
            bind_lines.extend(
                [
                    "namespace _VerifyPR",
                    "class IsReductionTail (Target : Prop) (T : Prop) : Prop",
                    "instance (priority := 1000) {Target : Prop} : IsReductionTail Target Target where",
                    "instance (priority := 10) {Target P T : Prop} [IsReductionTail Target T] :",
                    "    IsReductionTail Target (P → T) where",
                    "theorem verifyReduction {Target P T : Prop} [IsReductionTail Target T] (_ : P → T) : True := trivial",
                    "end _VerifyPR",
                    "",
                ]
            )
        for m_id, target_prop, proof_decl in direct_checks:
            bind_lines.append(f"-- Direct milestone binding ({m_id})")
            bind_lines.append(f"example : {target_prop} := {proof_decl}")
        for m_id, target_prop, red_decl in reduction_checks:
            bind_lines.append(f"-- Decomposition reduction binding ({m_id})")
            bind_lines.append(
                f"example : True := _VerifyPR.verifyReduction (Target := {target_prop}) {red_decl}"
            )

        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", delete=False, encoding="utf-8"
        ) as tmp:
            tmp.write("\n".join(bind_lines) + "\n")
            bind_probe = Path(tmp.name)

        try:
            print(
                f"[INFO] Verifying {len(direct_checks)} milestone binding(s) and "
                f"{len(reduction_checks)} reduction chain(s)..."
            )
            bind_proc = subprocess.run(
                [lake_bin, "env", "lean", str(bind_probe)],
                cwd=repo_root,
                capture_output=True,
                text=True,
            )
            if bind_proc.stdout:
                print(bind_proc.stdout)
            if bind_proc.stderr:
                print(bind_proc.stderr, file=sys.stderr)
            if bind_proc.returncode != 0:
                errors.append(
                    "Milestone binding / reduction `example` type verification failed "
                    "(proof or reduction type does not match frozen Spec target proposition)"
                )
        finally:
            bind_probe.unlink(missing_ok=True)

    # 3. Axiom whitelist check via `#print axioms` on all theorems + all bound proofs/reductions
    axiom_decls = list(
        dict.fromkeys(
            theorem_decls
            + [d for _, _, d in direct_checks]
            + [r for _, _, r in reduction_checks]
        )
    )
    if not axiom_decls:
        print(f"[INFO] No public theorem/lemma declarations found in {ROOT_MODULE}/Proofs/ to check axioms.")
        return errors

    probe_lines = [f"import {m}" for m in modules]
    probe_lines.append("")
    for decl in axiom_decls:
        probe_lines.append(f"#print axioms {decl}")

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", delete=False, encoding="utf-8"
    ) as tmp:
        tmp.write("\n".join(probe_lines) + "\n")
        probe_path = Path(tmp.name)

    try:
        print(f"[INFO] Checking `#print axioms` for {len(axiom_decls)} declaration(s)...")
        ax_proc = subprocess.run(
            [lake_bin, "env", "lean", str(probe_path)],
            cwd=repo_root,
            capture_output=True,
            text=True,
        )
        if ax_proc.stdout:
            print(ax_proc.stdout)
        if ax_proc.stderr:
            print(ax_proc.stderr, file=sys.stderr)
        if ax_proc.returncode != 0:
            errors.append(f"`lake env lean` axiom check failed with exit code {ax_proc.returncode}")
            return errors

        dep_re = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$")
        none_re = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
        checked: set[str] = set()

        for line in ax_proc.stdout.splitlines():
            m_none = none_re.match(line.strip())
            if m_none:
                checked.add(m_none.group(1))
                continue
            m_dep = dep_re.match(line.strip())
            if m_dep:
                decl_name = m_dep.group(1)
                checked.add(decl_name)
                axioms = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
                bad = sorted(axioms - ALLOWED_AXIOMS)
                if bad:
                    errors.append(
                        f"Declaration `{decl_name}` uses forbidden axiom(s): {bad} "
                        f"(allowed: {sorted(ALLOWED_AXIOMS)})"
                    )

        missing = [d for d in axiom_decls if d not in checked]
        if missing:
            errors.append(f"Could not verify `#print axioms` output for: {missing}")
    finally:
        probe_path.unlink(missing_ok=True)

    return errors


def update_checksum_manifest(repo_root: Path, manifest_path: Path) -> None:
    files_data: dict[str, str] = {}
    for rel in enumerate_protected_files_for_manifest(repo_root):
        files_data[rel] = sha256_file(repo_root / rel)

    roadmap_path = repo_root / "roadmap.json"
    if not roadmap_path.exists():
        raise FileNotFoundError("Missing roadmap.json")
    roadmap_hash = canonical_roadmap_bindings_hash(json.loads(roadmap_path.read_text(encoding="utf-8")))

    payload = {
        "schema_version": 2,
        "roadmap_bindings_sha256": roadmap_hash,
        "files": files_data,
    }
    manifest_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[OK] Updated {manifest_path} ({len(files_data)} protected files + roadmap bindings hash)")


def main() -> int:
    parser = argparse.ArgumentParser(
        description=f"Verify {ROOT_MODULE} proofs, protected files, milestone bindings, reductions, and axioms."
    )
    parser.add_argument(
        "--mode",
        choices=["static", "full"],
        default="static",
        help="Verification mode: `static` (anti-cheat + protected-path guard) or `full` (+ lake build + bindings + axioms).",
    )
    parser.add_argument(
        "--base-ref",
        default=None,
        help="Git base ref for PR diff check (e.g. origin/main).",
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Target repository root (allows running a base-pinned copy of verify_pr.py against PR workspace).",
    )
    parser.add_argument(
        "--manifest",
        default=None,
        help="Path to trusted spec_checksums.json manifest (defaults to <repo-root>/scripts/spec_checksums.json).",
    )
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail if `lake` is unavailable in `--mode full`.",
    )
    parser.add_argument(
        "--allow-spec-change",
        action="store_true",
        help="Maintainer-only override to skip protected-path immutability check.",
    )
    parser.add_argument(
        "--update-spec-checksums",
        action="store_true",
        help="Maintainer-only: regenerate scripts/spec_checksums.json from current protected files and exit.",
    )
    args = parser.parse_args()

    repo_root = Path(args.repo_root).resolve() if args.repo_root else Path(__file__).resolve().parent.parent
    manifest_path = Path(args.manifest).resolve() if args.manifest else (repo_root / CHECKSUM_MANIFEST_REL)

    if args.update_spec_checksums:
        update_checksum_manifest(repo_root, manifest_path)
        return 0

    errors: list[str] = []

    # 1. Protected-path immutability & roadmap binding integrity
    errors.extend(check_protected_immutability(repo_root, manifest_path, args.base_ref, args.allow_spec_change))
    roadmap, roadmap_errors = load_trusted_roadmap(repo_root, args.base_ref, args.allow_spec_change)
    errors.extend(roadmap_errors)

    # 2. Static checks & unauthorized Lean file guard
    errors.extend(check_unauthorized_lean_files(repo_root))

    spec_path = repo_root / ROOT_MODULE / "Spec.lean"
    if spec_path.exists():
        errors.extend(check_static_file(repo_root, spec_path, is_spec=True))

    root_path = repo_root / f"{ROOT_MODULE}.lean"
    if root_path.exists():
        errors.extend(check_static_file(repo_root, root_path, is_spec=False))

    proofs_dir = repo_root / ROOT_MODULE / "Proofs"
    proof_files = sorted(proofs_dir.rglob("*.lean")) if proofs_dir.exists() else []
    for pf in proof_files:
        errors.extend(check_static_file(repo_root, pf, is_spec=False))

    # 3. Lean build, milestone/reduction bindings, and axiom whitelist
    if args.mode == "full" and not errors:
        errors.extend(run_lean_checks(repo_root, proof_files, roadmap, require_lean=args.require_lean))

    if errors:
        print("\n[FAIL] Verification failed with the following errors:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(f"[PASS] All `{args.mode}` checks passed ({len(proof_files)} proof file(s) scanned).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
