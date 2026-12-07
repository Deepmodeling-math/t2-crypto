#!/usr/bin/env python3
"""
Verification, anti-tamper, milestone-binding, protected-subproblem-registry, and
anti-cheat guard for Deepmodeling-math/t2-crypto.

Checks:
  1. Protected-path, spec, and subproblem-registry immutability guard
     (SHA-256 manifest + canonical roadmap/subproblem registry hashes + git diff against --base-ref)
     covering T2Crypto/Spec.lean, T2Crypto/Subproblems.lean, T2Crypto/Suggested.lean, T2Crypto.lean,
     lakefile.toml, lean-toolchain, lake-manifest.json, scripts/ (including scripts/subproblems.json),
     .github/, and roadmap.json bindings.
  2. Static anti-cheat guard on T2Crypto.lean, T2Crypto/Spec.lean, T2Crypto/Subproblems.lean,
     and T2Crypto/Proofs/**/*.lean (forbids sorry/admit/axiom/unsafe/native_decide/bv_decide/
     metaprogramming/blanket Mathlib import, unauthorized .lean files outside T2Crypto/Proofs/,
     and proof namespace hijacking outside T2Crypto.Proofs.*), plus strict whitelist-only
     reduction `children` verification against the checksum-protected subproblem registry.
  3. Lean 4 kernel build (`lake build`), exact subproblem registry `rfl` signature checks,
     exact milestone & reduction `example` type verification (`example : C1 → C2 → ... → Target := red_decl`),
     defense-in-depth anti-vacuity child checks, and `#print axioms` whitelist check
     (only {propext, Classical.choice, Quot.sound}).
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

SUBPROBLEMS_FILE_REL = f"{ROOT_MODULE}/Subproblems.lean"
SUBPROBLEMS_REGISTRY_REL = "scripts/subproblems.json"

PROTECTED_EXACT_FILES = (
    f"{ROOT_MODULE}/Spec.lean",
    SUBPROBLEMS_FILE_REL,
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
MANIFEST_SCHEMA_VERSION = 3

# Strict Lean identifier pattern for reduction `children` (prevents code injection & requires named Prop nodes)
CHILD_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_'.]*$")
FORBIDDEN_CHILD_NAMES = {"False", "True"}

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


def normalize_lean_signature(expr: str) -> str:
    """Canonicalize whitespace in a Lean proposition signature for deterministic SHA-256 hashing."""
    return " ".join(expr.strip().split())


def compute_signature_sha256(expr: str) -> str:
    return hashlib.sha256(normalize_lean_signature(expr).encode("utf-8")).hexdigest()


def canonical_roadmap_bindings_hash(roadmap_data: dict) -> str:
    """Hash the immutable binding schema of roadmap.json (allows status/owner/reductions updates only)."""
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


def canonical_subproblems_registry_hash(registry_data: dict) -> str:
    """Hash the canonical protected subproblem registry (including normalized signatures and checksums)."""
    entries = []
    for item in registry_data.get("subproblems", []):
        if not isinstance(item, dict):
            continue
        norm_sig = normalize_lean_signature(str(item.get("prop_signature", "")))
        entries.append(
            {
                "id": item.get("id"),
                "decl": item.get("decl"),
                "source_file": item.get("source_file"),
                "milestone": item.get("milestone"),
                "target_prop": item.get("target_prop"),
                "prop_signature": norm_sig,
                "signature_sha256": compute_signature_sha256(norm_sig),
            }
        )
    entries.sort(key=lambda e: (str(e["milestone"]), str(e["target_prop"]), str(e["decl"]), str(e["id"])))
    canonical = {
        "schema_version": registry_data.get("schema_version"),
        "repo": registry_data.get("repo"),
        "root_module": registry_data.get("root_module"),
        "subproblems_file": registry_data.get("subproblems_file"),
        "subproblems": entries,
    }
    payload = json.dumps(canonical, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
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
        SUBPROBLEMS_FILE_REL,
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
                        "(only `status`, `owner`, and `reductions` may change in proof PRs)"
                    )
                # Use base bindings as authoritative, merged with HEAD status & reductions
                head_by_id = {m["id"]: m for m in head_roadmap.get("milestones", []) if "id" in m}
                merged = json.loads(json.dumps(base_roadmap))
                for m in merged.get("milestones", []):
                    mid = m.get("id")
                    if mid in head_by_id:
                        hm = head_by_id[mid]
                        m["status"] = hm.get("status")
                        if "reductions" in hm:
                            m["reductions"] = hm["reductions"]
                        else:
                            m.setdefault("reductions", [])
                return merged, errors
            except Exception as exc:
                errors.append(f"Failed parsing `{base_ref}:roadmap.json`: {exc}")

    return head_roadmap, errors


def check_protected_immutability(
    repo_root: Path,
    manifest_path: Path,
    subproblems_path: Path,
    base_ref: str | None,
    allow_spec_change: bool,
) -> list[str]:
    if allow_spec_change:
        return []

    errors: list[str] = []

    # 1. Verify SHA-256 manifest (covers specs, subproblems, root module, build configs, scripts/, .github/, hashes)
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

        # Every required exact protected file + subproblem registry must be covered by the manifest
        for rel in (*PROTECTED_EXACT_FILES, SUBPROBLEMS_REGISTRY_REL):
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
        if not expected_roadmap_hash:
            errors.append("Manifest missing required `roadmap_bindings_sha256`.")
        elif roadmap_path.exists():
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

        # Verify immutable subproblem registry canonical hash
        expected_sub_hash = raw_manifest.get("subproblems_registry_sha256")
        if not expected_sub_hash:
            errors.append("Manifest missing required `subproblems_registry_sha256`.")
        elif not subproblems_path.exists():
            errors.append(f"Missing protected subproblem registry: `{subproblems_path}`")
        else:
            try:
                actual_sub_hash = canonical_subproblems_registry_hash(
                    json.loads(subproblems_path.read_text(encoding="utf-8"))
                )
                if actual_sub_hash != expected_sub_hash:
                    errors.append(
                        f"Protected subproblem registry hash mismatch (`{subproblems_path}`): "
                        f"SHA-256 {actual_sub_hash[:12]} != expected {expected_sub_hash[:12]}"
                    )
            except Exception as exc:
                errors.append(f"Failed to verify subproblem registry hash: {exc}")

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


def _update_scope_stack(
    scope_stack: list[tuple[str, str | None]],
    line: str,
) -> tuple[bool, str | None]:
    """Update Lean namespace/section stack for a line; returns (matched_scope_directive, opened_namespace_fqn)."""
    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    sec_open_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
    scope_end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")

    m_ns = ns_open_re.match(line)
    if m_ns:
        scope_stack.append(("ns", m_ns.group(1)))
        ns_parts = [s_name for s_kind, s_name in scope_stack if s_kind == "ns" and s_name]
        return True, ".".join(ns_parts)

    m_sec = sec_open_re.match(line)
    if m_sec:
        scope_stack.append(("sec", m_sec.group(1)))
        return True, None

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
                for idx in range(len(scope_stack) - 1, -1, -1):
                    if scope_stack[idx][1] == target:
                        del scope_stack[idx:]
                        break
                else:
                    scope_stack.pop()
        return True, None

    return False, None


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

    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*"
        r"((?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)"
        r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
    )

    for line in cleaned.splitlines():
        matched_scope, _ = _update_scope_stack(scope_stack, line)
        if matched_scope:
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


def check_proof_namespace_isolation(repo_root: Path, path: Path) -> list[str]:
    """
    Ensure files under <ROOT_MODULE>/Proofs/ cannot hijack or shadow protected namespaces
    (such as <ROOT_MODULE>.Subproblems or <ROOT_MODULE>.*) via namespace directives or `_root_.` names.
    """
    errors: list[str] = []
    rel = path.relative_to(repo_root).as_posix()
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    allowed_ns_prefix = f"{ROOT_MODULE}.Proofs."
    forbidden_sub_ns = f"{ROOT_MODULE}.Subproblems"
    scope_stack: list[tuple[str, str | None]] = []

    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*"
        r"((?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*)"
        r"(theorem|lemma|def|abbrev|opaque|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
    )

    for line_no, line in enumerate(cleaned.splitlines(), start=1):
        matched_scope, opened_ns = _update_scope_stack(scope_stack, line)
        if matched_scope:
            if opened_ns and (
                opened_ns == forbidden_sub_ns
                or opened_ns.startswith(forbidden_sub_ns + ".")
                or opened_ns.startswith("_root_.")
            ):
                errors.append(
                    f"{rel}:{line_no}: forbidden namespace `{opened_ns}` in proof file "
                    f"(proofs must declare exclusively inside `{ROOT_MODULE}.Proofs`)"
                )
            continue

        m_decl = decl_re.match(line)
        if m_decl:
            name = m_decl.group(3)
            if name.startswith("_root_.") or "._root_." in name:
                errors.append(
                    f"{rel}:{line_no}: forbidden `_root_.` declaration `{name}` in proof file "
                    f"(proofs must stay inside `{ROOT_MODULE}.Proofs`)"
                )
                continue
            ns_parts = [s_name for s_kind, s_name in scope_stack if s_kind == "ns" and s_name]
            prefix = ".".join(ns_parts)
            fqn = f"{prefix}.{name}" if prefix else name
            if not fqn.startswith(allowed_ns_prefix):
                errors.append(
                    f"{rel}:{line_no}: declaration `{fqn}` escapes `{ROOT_MODULE}.Proofs` namespace "
                    f"(wrap proof declarations in `namespace {ROOT_MODULE}.Proofs`)"
                )

    return errors


def load_and_validate_subproblems_registry(
    repo_root: Path,
    registry_path: Path,
    roadmap: dict | None,
) -> tuple[list[dict], dict[tuple[str, str], dict[str, dict]], list[str]]:
    """
    Load and validate the maintainer-protected subproblem registry (`scripts/subproblems.json`).
    Returns (entries, allowed_by_target, errors), where:
      - entries: list of validated subproblem dicts
      - allowed_by_target[(milestone_id, target_prop)][decl] = entry
    """
    errors: list[str] = []
    entries: list[dict] = []
    allowed_by_target: dict[tuple[str, str], dict[str, dict]] = {}

    if not registry_path.exists():
        return entries, allowed_by_target, [f"Missing protected subproblem registry: `{registry_path}`"]

    try:
        data = json.loads(registry_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return entries, allowed_by_target, [f"Invalid JSON in subproblem registry `{registry_path}`: {exc}"]

    if not isinstance(data, dict):
        return entries, allowed_by_target, [f"Subproblem registry `{registry_path}` must be a JSON object."]

    if data.get("repo") != REPO_FULL:
        errors.append(f"Subproblem registry `repo` mismatch: {data.get('repo')!r} != {REPO_FULL!r}")
    if data.get("root_module") != ROOT_MODULE:
        errors.append(f"Subproblem registry `root_module` mismatch: {data.get('root_module')!r} != {ROOT_MODULE!r}")
    if data.get("subproblems_file") != SUBPROBLEMS_FILE_REL:
        errors.append(
            f"Subproblem registry `subproblems_file` mismatch: {data.get('subproblems_file')!r} != {SUBPROBLEMS_FILE_REL!r}"
        )

    allowed_sources = {f"{ROOT_MODULE}/Spec.lean", SUBPROBLEMS_FILE_REL}
    source_decls: dict[str, set[str]] = {}
    for src_rel in sorted(allowed_sources):
        src_path = repo_root / src_rel
        if not src_path.exists():
            errors.append(f"Protected Lean file missing: `{src_rel}`")
            source_decls[src_rel] = set()
        else:
            _, pubs = extract_proof_declarations(src_path)
            source_decls[src_rel] = set(pubs)

    valid_targets: set[tuple[str, str]] = set()
    if roadmap:
        for m in roadmap.get("milestones", []):
            mid = m.get("id")
            for b in m.get("bindings", []):
                tprop = b.get("target_prop")
                if isinstance(mid, str) and isinstance(tprop, str):
                    valid_targets.add((mid, tprop.strip()))

    raw_items = data.get("subproblems")
    if not isinstance(raw_items, list):
        return entries, allowed_by_target, errors + ["Subproblem registry `subproblems` field must be a list."]

    seen_keys: set[tuple[str, str, str]] = set()
    proofs_ns_prefix = f"{ROOT_MODULE}.Proofs."

    for idx, item in enumerate(raw_items):
        if not isinstance(item, dict):
            errors.append(f"Subproblem registry entry #{idx} must be an object.")
            continue
        req_fields = ("id", "decl", "source_file", "milestone", "target_prop", "prop_signature", "signature_sha256")
        missing = [f for f in req_fields if not isinstance(item.get(f), str) or not item[f].strip()]
        if missing:
            errors.append(f"Subproblem registry entry #{idx} missing/empty field(s): {missing}")
            continue

        sid = item["id"].strip()
        decl = item["decl"].strip()
        source_file = item["source_file"].strip()
        milestone = item["milestone"].strip()
        target_prop = item["target_prop"].strip()
        prop_sig = item["prop_signature"].strip()
        sig_hash = item["signature_sha256"].strip()

        if not CHILD_IDENT_RE.match(decl):
            errors.append(f"Subproblem `{sid}` has invalid Lean identifier `{decl}`.")
            continue
        if decl.startswith(proofs_ns_prefix):
            errors.append(
                f"Subproblem `{sid}` (`{decl}`) must not reside in contributor namespace `{proofs_ns_prefix}`."
            )
            continue
        short = decl.rsplit(".", 1)[-1]
        if decl in FORBIDDEN_CHILD_NAMES or short in FORBIDDEN_CHILD_NAMES:
            errors.append(f"Subproblem `{sid}` forbids trivial/vacuous name `{decl}`.")
            continue
        target_short = target_prop.rsplit(".", 1)[-1] if CHILD_IDENT_RE.match(target_prop) else None
        if decl == target_prop or (target_short is not None and short == target_short):
            errors.append(f"Subproblem `{sid}` (`{decl}`) cannot equal its own target `{target_prop}`.")
            continue
        if source_file not in allowed_sources:
            errors.append(
                f"Subproblem `{sid}` (`{decl}`) has unauthorized `source_file` `{source_file}` "
                f"(allowed: {sorted(allowed_sources)})."
            )
            continue
        if decl not in source_decls.get(source_file, set()):
            errors.append(
                f"Subproblem `{sid}` declares `{decl}` in `{source_file}`, "
                f"but no matching public Lean declaration was found there."
            )
            continue
        if valid_targets and (milestone, target_prop) not in valid_targets:
            errors.append(
                f"Subproblem `{sid}` (`{decl}`) targets unknown milestone/prop `({milestone}, {target_prop})`."
            )
            continue

        expected_sig_hash = compute_signature_sha256(prop_sig)
        if sig_hash != expected_sig_hash:
            errors.append(
                f"Subproblem `{sid}` (`{decl}`) signature SHA-256 mismatch: "
                f"{sig_hash[:12]} != expected {expected_sig_hash[:12]}."
            )
            continue

        key = (milestone, target_prop, decl)
        if key in seen_keys:
            errors.append(f"Duplicate subproblem registration for `{key}`.")
            continue
        seen_keys.add(key)

        normalized_entry = {
            "id": sid,
            "decl": decl,
            "source_file": source_file,
            "milestone": milestone,
            "target_prop": target_prop,
            "prop_signature": prop_sig,
            "signature_sha256": sig_hash,
        }
        entries.append(normalized_entry)
        allowed_by_target.setdefault((milestone, target_prop), {})[decl] = normalized_entry

    return entries, allowed_by_target, errors


def find_lake_binary() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file() and os.access(elan_lake, os.X_OK):
        return str(elan_lake)
    return None


def validate_reduction_children(
    m_id: str,
    target_prop: str,
    red_decl: str,
    children: object,
    allowed_by_target: dict[tuple[str, str], dict[str, dict]],
) -> list[str]:
    """
    Statically validate that a reduction's `children` list is non-empty, safe, excludes Target/False/True,
    and consists EXCLUSIVELY of maintainer-registered, checksum-verified subproblems for (m_id, target_prop).
    """
    errors: list[str] = []
    if not isinstance(children, list) or len(children) == 0:
        return [
            f"Reduction `{red_decl}` ({m_id}) must register a non-empty `children` list in `roadmap.json` "
            f"(empty reductions are forbidden)."
        ]

    target_stripped = target_prop.strip()
    target_short = target_stripped.rsplit(".", 1)[-1] if CHILD_IDENT_RE.match(target_stripped) else None
    proofs_ns_prefix = f"{ROOT_MODULE}.Proofs."
    allowed_map = allowed_by_target.get((m_id, target_stripped), {})
    seen: set[str] = set()

    for idx, child in enumerate(children):
        if not isinstance(child, str) or not child.strip():
            errors.append(f"Reduction `{red_decl}` ({m_id}) child #{idx + 1} must be a non-empty string.")
            continue
        c = child.strip()
        if not CHILD_IDENT_RE.match(c):
            errors.append(
                f"Reduction `{red_decl}` ({m_id}) child `{c}` must be a qualified Lean proposition identifier "
                f"(matching `{CHILD_IDENT_RE.pattern}`; use a maintainer-registered subproblem from `{SUBPROBLEMS_REGISTRY_REL}`)."
            )
            continue

        parts = set(c.split("."))
        bad_toks = sorted(parts.intersection(FORBIDDEN_PROOF_TOKENS))
        if bad_toks:
            errors.append(f"Reduction `{red_decl}` ({m_id}) child `{c}` contains forbidden token(s): {bad_toks}.")
            continue

        short = c.rsplit(".", 1)[-1]
        if c in FORBIDDEN_CHILD_NAMES or short in FORBIDDEN_CHILD_NAMES:
            errors.append(
                f"Reduction `{red_decl}` ({m_id}) forbids trivial/vacuous child `{c}` (`False`/`True` not allowed)."
            )
            continue

        if c == target_stripped or (target_short is not None and short == target_short):
            errors.append(
                f"Reduction `{red_decl}` ({m_id}) forbids self-referential child `{c}` matching target `{target_stripped}`."
            )
            continue

        if c in seen:
            errors.append(f"Reduction `{red_decl}` ({m_id}) lists duplicate child `{c}`.")
            continue
        seen.add(c)

        if c.startswith(proofs_ns_prefix):
            errors.append(
                f"Reduction `{red_decl}` ({m_id}) forbids contributor-defined child `{c}` in `{proofs_ns_prefix}` "
                f"(anti-cheat P1: ad-hoc/wrapped subproblems cannot be self-defined in Proofs/; "
                f"use a maintainer-registered subproblem from `{SUBPROBLEMS_FILE_REL}` + `{SUBPROBLEMS_REGISTRY_REL}`)."
            )
            continue

        if c not in allowed_map:
            allowed_list = sorted(allowed_map.keys())
            errors.append(
                f"Reduction `{red_decl}` ({m_id}) references unregistered or unauthorized child `{c}` "
                f"for target `{target_stripped}`. Only maintainer-registered subproblems in "
                f"`{SUBPROBLEMS_REGISTRY_REL}` (verified by `{CHECKSUM_MANIFEST_REL}`) are permitted "
                f"(currently registered for {m_id}/{target_stripped}: {allowed_list})."
            )
            continue

    return errors


def collect_milestone_checks(
    repo_root: Path,
    roadmap: dict | None,
    all_public_decls: set[str],
    allowed_by_target: dict[tuple[str, str], dict[str, dict]],
) -> tuple[list[tuple[str, str, str]], list[tuple[str, str, str, list[str]]], list[str]]:
    """
    Build direct milestone proof binding checks and exact-type reduction checks.
    Returns (direct_checks, reduction_checks, errors).
      - direct_checks: list of (milestone_id, target_prop, proof_decl)
      - reduction_checks: list of (milestone_id, target_prop, reduction_decl, children)
    """
    direct_checks: list[tuple[str, str, str]] = []
    reduction_checks: list[tuple[str, str, str, list[str]]] = []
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

        # Map allowed reduction decl -> target_prop within this milestone
        milestone_red_to_target: dict[str, str] = {}
        for b in bindings:
            tprop = b["target_prop"]
            for r in b.get("reduction_decls", []):
                milestone_red_to_target[r] = tprop
                known_reduction_decls.add(r)

        # Validate `reductions` registrations in roadmap.json for this milestone
        raw_reductions = m.get("reductions", [])
        registered_reductions: dict[str, list[str]] = {}
        seen_in_roadmap_decls: set[str] = set()

        if raw_reductions is None:
            raw_reductions = []
        if not isinstance(raw_reductions, list):
            errors.append(f"Milestone {m_id} field `reductions` in `roadmap.json` must be a list.")
        else:
            for idx, entry in enumerate(raw_reductions):
                if not isinstance(entry, dict):
                    errors.append(f"Milestone {m_id} `reductions[{idx}]` in `roadmap.json` must be an object.")
                    continue
                decl = entry.get("decl")
                if not isinstance(decl, str) or not decl.strip():
                    errors.append(f"Milestone {m_id} `reductions[{idx}]` in `roadmap.json` is missing string field `decl`.")
                    continue
                decl = decl.strip()
                if decl not in milestone_red_to_target:
                    errors.append(
                        f"Milestone {m_id} `reductions[{idx}]` registers unknown reduction `{decl}` "
                        f"(expected one of {sorted(milestone_red_to_target.keys())})."
                    )
                    continue
                if decl in seen_in_roadmap_decls:
                    errors.append(f"Milestone {m_id} has duplicate `reductions` entry for `{decl}` in `roadmap.json`.")
                    continue
                seen_in_roadmap_decls.add(decl)

                child_errs = validate_reduction_children(
                    m_id,
                    milestone_red_to_target[decl],
                    decl,
                    entry.get("children"),
                    allowed_by_target,
                )
                errors.extend(child_errs)

                if decl not in all_public_decls:
                    errors.append(
                        f"Reduction `{decl}` is registered in `roadmap.json` ({m_id}), "
                        f"but no matching public declaration was found in `{ROOT_MODULE}/Proofs/`."
                    )
                elif not child_errs:
                    registered_reductions[decl] = [c.strip() for c in entry["children"]]

        for b in bindings:
            target_prop = b["target_prop"]
            proof_candidates = [b["proof_decl"]] + list(b.get("proof_aliases", []))
            reduction_candidates = list(b.get("reduction_decls", []))

            found_proofs = [d for d in proof_candidates if d in all_public_decls]
            found_reductions = [d for d in reduction_candidates if d in all_public_decls]

            if found_proofs or found_reductions:
                milestone_matched_any = True

            for d in found_proofs:
                direct_checks.append((m_id, target_prop, d))
            for r in found_reductions:
                if r in registered_reductions:
                    reduction_checks.append((m_id, target_prop, r, registered_reductions[r]))
                elif r not in seen_in_roadmap_decls:
                    errors.append(
                        f"Reduction declaration `{r}` ({m_id}) is missing a `children` registration in `roadmap.json` "
                        f"(add `{{\"decl\": \"{r}\", \"children\": [\"<RegisteredSubProp>\", ...]}}` under {m_id}.reductions "
                        f"using maintainer-registered subproblems from `{SUBPROBLEMS_REGISTRY_REL}`)."
                    )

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
                f"from `roadmap.json` (e.g. `{ROOT_MODULE}.Proofs.M3_reduce`) and register its `children`."
            )

    return direct_checks, reduction_checks, errors


def _qualify_if_ident(expr: str) -> str:
    stripped = expr.strip()
    if CHILD_IDENT_RE.match(stripped) and not stripped.startswith("_root_."):
        return f"_root_.{stripped}"
    return stripped


def run_lean_checks(
    repo_root: Path,
    proof_files: list[Path],
    roadmap: dict | None,
    registry_entries: list[dict],
    allowed_by_target: dict[tuple[str, str], dict[str, dict]],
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
    modules: list[str] = [ROOT_MODULE, f"{ROOT_MODULE}.Subproblems"]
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
    modules = list(dict.fromkeys(modules))
    theorem_decls = list(dict.fromkeys(theorem_decls))
    all_public_decls_set = set(all_public_decls)

    # 1. Build root library, protected subproblems module, and every proof module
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

    # 2. Milestone direct proof & exact reduction binding checks (`example : C1 → ... → Target := red`)
    direct_checks, reduction_checks, bind_meta_errors = collect_milestone_checks(
        repo_root, roadmap, all_public_decls_set, allowed_by_target
    )
    errors.extend(bind_meta_errors)

    if registry_entries or direct_checks or reduction_checks:
        bind_lines = [f"import {m}" for m in modules]
        bind_lines.append("")

        # 2a. Verify every protected subproblem in scripts/subproblems.json matches its frozen Lean signature by `rfl`
        seen_sig_checks: set[tuple[str, str]] = set()
        for entry in registry_entries:
            decl = entry["decl"]
            prop_sig = entry["prop_signature"]
            sig_key = (decl, prop_sig)
            if sig_key in seen_sig_checks:
                continue
            seen_sig_checks.add(sig_key)
            q_decl = _qualify_if_ident(decl)
            bind_lines.append(f"-- Protected subproblem kernel signature check ({entry['id']}: {decl})")
            bind_lines.append(f"example : Prop := {q_decl}")
            bind_lines.append(f"example : ({q_decl}) = ({prop_sig}) := rfl")

        # 2b. Verify direct milestone proof bindings
        for m_id, target_prop, proof_decl in direct_checks:
            bind_lines.append(f"-- Direct milestone binding ({m_id})")
            bind_lines.append(f"example : ({_qualify_if_ident(target_prop)}) := {_qualify_if_ident(proof_decl)}")

        # 2c. Verify exact reduction types + defense-in-depth anti-vacuity checks on registered children
        for m_id, target_prop, red_decl, children in reduction_checks:
            q_target = _qualify_if_ident(target_prop)
            bind_lines.append(
                f"-- Decomposition reduction binding ({m_id}): exact type & defense-in-depth anti-vacuity checks"
            )
            for c in children:
                qc = _qualify_if_ident(c)
                bind_lines.append(f"example : Prop := ({qc})")
                bind_lines.extend(
                    [
                        "example : True := by",
                        f"  fail_if_success (suffices _ : ({qc}) = ({q_target}) from trivial; exact rfl)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h ())",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h.1)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h.2)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h trivial)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => h.elim id id)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => Classical.byContradiction h)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => let ⟨_, ht⟩ := h; ht)",
                        f"  fail_if_success (suffices _ : ({qc}) = False from trivial; exact rfl)",
                        f"  fail_if_success (suffices _ : ({qc}) → ({q_target}) from trivial; exact fun h => False.elim h)",
                        f"  fail_if_success (suffices _ : ¬({qc}) from trivial; intro h; cases h; done)",
                        f"  fail_if_success (suffices _ : ¬({qc}) from trivial; simp [{qc}]; done)",
                        f"  fail_if_success (suffices _ : ¬({qc}) from trivial; dsimp [{qc}]; decide; done)",
                        "  trivial",
                    ]
                )
            for i in range(len(children)):
                for j in range(i + 1, len(children)):
                    qci = _qualify_if_ident(children[i])
                    qcj = _qualify_if_ident(children[j])
                    bind_lines.extend(
                        [
                            "example : True := by",
                            f"  fail_if_success (suffices _ : ({qci}) → ({qcj}) → False from trivial; exact fun h1 h2 => h1 h2)",
                            f"  fail_if_success (suffices _ : ({qci}) → ({qcj}) → False from trivial; exact fun h1 h2 => h2 h1)",
                            "  trivial",
                        ]
                    )
            arrow_chain = " → ".join([f"({_qualify_if_ident(c)})" for c in children] + [f"({q_target})"])
            bind_lines.append(f"example : {arrow_chain} := {_qualify_if_ident(red_decl)}")

        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".lean", delete=False, encoding="utf-8"
        ) as tmp:
            tmp.write("\n".join(bind_lines) + "\n")
            bind_probe = Path(tmp.name)

        try:
            print(
                f"[INFO] Verifying {len(seen_sig_checks)} protected subproblem signature(s), "
                f"{len(direct_checks)} milestone binding(s), and {len(reduction_checks)} exact reduction(s)..."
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
                    "Protected subproblem signature / milestone binding / exact reduction type or anti-vacuity "
                    "verification failed in Lean 4 kernel"
                )
        finally:
            bind_probe.unlink(missing_ok=True)

    # 3. Axiom whitelist check via `#print axioms` on all theorems + bound proofs/reductions + subproblems
    subproblem_decls = [e["decl"] for e in registry_entries if e["source_file"] == SUBPROBLEMS_FILE_REL]
    axiom_decls = list(
        dict.fromkeys(
            theorem_decls
            + [d for _, _, d in direct_checks]
            + [r for _, _, r, _ in reduction_checks]
            + subproblem_decls
        )
    )
    if not axiom_decls:
        print(f"[INFO] No public declarations found to check axioms.")
        return errors

    probe_lines = [f"import {m}" for m in modules]
    probe_lines.append("")
    for decl in axiom_decls:
        probe_lines.append(f"#print axioms {_qualify_if_ident(decl)}")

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


def update_checksum_manifest(repo_root: Path, manifest_path: Path, subproblems_path: Path) -> None:
    if not subproblems_path.exists():
        raise FileNotFoundError(f"Missing subproblem registry: {subproblems_path}")
    roadmap_path = repo_root / "roadmap.json"
    if not roadmap_path.exists():
        raise FileNotFoundError("Missing roadmap.json")

    # 1. Recompute canonical signature_sha256 for every entry in scripts/subproblems.json
    reg_data = json.loads(subproblems_path.read_text(encoding="utf-8"))
    for item in reg_data.get("subproblems", []):
        if isinstance(item, dict) and isinstance(item.get("prop_signature"), str):
            item["signature_sha256"] = compute_signature_sha256(item["prop_signature"])
    subproblems_path.write_text(
        json.dumps(reg_data, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    # 2. Validate subproblem registry against roadmap.json and Spec.lean / Subproblems.lean
    roadmap_data = json.loads(roadmap_path.read_text(encoding="utf-8"))
    _, _, reg_errors = load_and_validate_subproblems_registry(repo_root, subproblems_path, roadmap_data)
    if reg_errors:
        raise ValueError("Subproblem registry validation failed:\n  - " + "\n  - ".join(reg_errors))

    # 3. Compute file SHA-256s + roadmap bindings hash + subproblem registry canonical hash
    files_data: dict[str, str] = {}
    for rel in enumerate_protected_files_for_manifest(repo_root):
        files_data[rel] = sha256_file(repo_root / rel)

    roadmap_hash = canonical_roadmap_bindings_hash(roadmap_data)
    subproblems_hash = canonical_subproblems_registry_hash(reg_data)

    payload = {
        "schema_version": MANIFEST_SCHEMA_VERSION,
        "roadmap_bindings_sha256": roadmap_hash,
        "subproblems_registry_sha256": subproblems_hash,
        "files": files_data,
    }
    manifest_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(
        f"[OK] Updated {manifest_path} ({len(files_data)} protected files, "
        f"{len(reg_data.get('subproblems', []))} registered subproblems, schema_version={MANIFEST_SCHEMA_VERSION})"
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description=f"Verify {ROOT_MODULE} proofs, protected files, subproblem registry, milestone bindings, reductions, and axioms."
    )
    parser.add_argument(
        "--mode",
        choices=["static", "full"],
        default="static",
        help="Verification mode: `static` (anti-cheat + protected-path & subproblem registry guard) or `full` (+ lake build + bindings + axioms).",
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
        "--subproblems",
        default=None,
        help="Path to trusted scripts/subproblems.json registry (defaults to <repo-root>/scripts/subproblems.json).",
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
        help="Maintainer-only: recompute subproblem signature hashes and regenerate scripts/spec_checksums.json.",
    )
    args = parser.parse_args()

    repo_root = Path(args.repo_root).resolve() if args.repo_root else Path(__file__).resolve().parent.parent
    manifest_path = Path(args.manifest).resolve() if args.manifest else (repo_root / CHECKSUM_MANIFEST_REL)
    subproblems_path = Path(args.subproblems).resolve() if args.subproblems else (repo_root / SUBPROBLEMS_REGISTRY_REL)

    if args.update_spec_checksums:
        update_checksum_manifest(repo_root, manifest_path, subproblems_path)
        return 0

    errors: list[str] = []

    # 1. Protected-path immutability, roadmap binding integrity & protected subproblem registry
    errors.extend(
        check_protected_immutability(
            repo_root, manifest_path, subproblems_path, args.base_ref, args.allow_spec_change
        )
    )
    roadmap, roadmap_errors = load_trusted_roadmap(repo_root, args.base_ref, args.allow_spec_change)
    errors.extend(roadmap_errors)
    registry_entries, allowed_by_target, reg_errors = load_and_validate_subproblems_registry(
        repo_root, subproblems_path, roadmap
    )
    errors.extend(reg_errors)

    # 2. Static checks, unauthorized Lean file guard & proof namespace isolation
    errors.extend(check_unauthorized_lean_files(repo_root))

    spec_path = repo_root / ROOT_MODULE / "Spec.lean"
    if spec_path.exists():
        errors.extend(check_static_file(repo_root, spec_path, is_spec=True))

    sub_lean_path = repo_root / SUBPROBLEMS_FILE_REL
    if sub_lean_path.exists():
        errors.extend(check_static_file(repo_root, sub_lean_path, is_spec=True))
    else:
        errors.append(f"Missing protected subproblem declaration file `{SUBPROBLEMS_FILE_REL}`")

    root_path = repo_root / f"{ROOT_MODULE}.lean"
    if root_path.exists():
        errors.extend(check_static_file(repo_root, root_path, is_spec=False))

    proofs_dir = repo_root / ROOT_MODULE / "Proofs"
    proof_files = sorted(proofs_dir.rglob("*.lean")) if proofs_dir.exists() else []
    for pf in proof_files:
        errors.extend(check_static_file(repo_root, pf, is_spec=False))
        errors.extend(check_proof_namespace_isolation(repo_root, pf))

    # 2b. Static milestone & whitelist-only reduction registration checks
    if roadmap is not None:
        all_public_decls_static: set[str] = set()
        for pf in proof_files:
            _, pubs = extract_proof_declarations(pf)
            all_public_decls_static.update(pubs)
        _, _, meta_errors = collect_milestone_checks(
            repo_root, roadmap, all_public_decls_static, allowed_by_target
        )
        errors.extend(meta_errors)

    # 3. Lean build, protected subproblem signature checks, milestone/reduction bindings, and axiom whitelist
    if args.mode == "full" and not errors:
        errors.extend(
            run_lean_checks(
                repo_root,
                proof_files,
                roadmap,
                registry_entries,
                allowed_by_target,
                require_lean=args.require_lean,
            )
        )

    if errors:
        print("\n[FAIL] Verification failed with the following errors:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(
        f"[PASS] All `{args.mode}` checks passed "
        f"({len(proof_files)} proof file(s) scanned, {len(registry_entries)} registered subproblem(s))."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
