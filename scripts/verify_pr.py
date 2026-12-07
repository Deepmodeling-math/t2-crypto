#!/usr/bin/env python3
"""
Verification & anti-cheat guard for Deepmodeling-math/t2-crypto.

Checks:
  1. Static anti-cheat guard on T2Crypto.lean, T2Crypto/Spec.lean, and T2Crypto/Proofs/*.lean
     (forbids sorry/admit/axiom/unsafe/native_decide/bv_decide/metaprogramming/blanket Mathlib import).
  2. Spec immutability guard (SHA-256 manifest + git diff against --base-ref).
  3. Lean 4 kernel build (`lake build`) + `#print axioms` whitelist check
     (only {propext, Classical.choice, Quot.sound} allowed).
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

REPO_ROOT = Path(__file__).resolve().parent.parent
CHECKSUM_MANIFEST = REPO_ROOT / "scripts" / "spec_checksums.json"
FROZEN_FILES = [
    "T2Crypto/Spec.lean",
    "T2Crypto/Suggested.lean",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Forbidden standalone tokens in T2Crypto/Proofs/*.lean and T2Crypto.lean
FORBIDDEN_PROOF_TOKENS = [
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "native_decide",
    "bv_decide",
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
    (re.compile(r"(?m)^\s*import\s+T2Crypto\.Suggested\b"), "importing `T2Crypto.Suggested` in verified code"),
    (re.compile(r"@\[\s*(?:implemented_by|extern)\b"), "FFI/runtime override attribute"),
    (re.compile(r"\bset_option\s+debug\."), "`set_option debug.*` override"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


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
            # Line comment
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


def check_static_file(path: Path, is_spec: bool = False) -> list[str]:
    errors: list[str] = []
    rel = path.relative_to(REPO_ROOT).as_posix()
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    tokens_to_ban = ["sorry", "admit", "axiom", "unsafe"] if is_spec else FORBIDDEN_PROOF_TOKENS
    for tok in tokens_to_ban:
        # Match standalone Lean identifier token (not part of another identifier)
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


def check_spec_immutability(base_ref: str | None, allow_spec_change: bool) -> list[str]:
    if allow_spec_change:
        return []

    errors: list[str] = []

    # 1. Check SHA-256 manifest
    if not CHECKSUM_MANIFEST.exists():
        errors.append(f"Missing spec checksum manifest: {CHECKSUM_MANIFEST.relative_to(REPO_ROOT)}")
    else:
        manifest = json.loads(CHECKSUM_MANIFEST.read_text(encoding="utf-8"))
        for rel in FROZEN_FILES:
            fpath = REPO_ROOT / rel
            if not fpath.exists():
                errors.append(f"Frozen spec file missing: {rel}")
                continue
            expected = manifest.get(rel)
            actual = sha256_file(fpath)
            if expected != actual:
                errors.append(
                    f"Frozen spec file modified (`{rel}`): SHA-256 {actual[:12]} != expected {str(expected)[:12]}"
                )

    # 2. If base_ref provided, also check git diff so PRs cannot edit both spec and manifest
    if base_ref:
        proc = subprocess.run(
            ["git", "diff", "--name-only", f"{base_ref}...HEAD"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            errors.append(f"git diff against `{base_ref}` failed: {proc.stderr.strip()}")
        else:
            changed = {line.strip() for line in proc.stdout.splitlines() if line.strip()}
            protected = set(FROZEN_FILES) | {"scripts/spec_checksums.json"}
            touched = sorted(changed & protected)
            for rel in touched:
                errors.append(f"PR modifies protected specification file `{rel}` (not allowed in proof PRs)")

    return errors


def extract_proof_declarations(path: Path) -> list[str]:
    """Extract fully-qualified theorem/lemma names from a Lean file (tracking namespaces)."""
    raw = path.read_text(encoding="utf-8")
    cleaned = strip_lean_comments_and_strings(raw)

    ns_stack: list[str] = []
    decls: list[str] = []

    # Simple line-based tracker for `namespace Foo.Bar`, `end Foo.Bar`, and `theorem`/`lemma`
    ns_open_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    ns_end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$")
    decl_re = re.compile(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )

    for line in cleaned.splitlines():
        m_open = ns_open_re.match(line)
        if m_open:
            ns_stack.append(m_open.group(1))
            continue

        m_end = ns_end_re.match(line)
        if m_end:
            target = m_end.group(1)
            if target is None:
                if ns_stack:
                    ns_stack.pop()
            elif ns_stack and ns_stack[-1] == target:
                ns_stack.pop()
            elif ns_stack:
                # Handle partial suffix close
                if ns_stack[-1].endswith("." + target):
                    ns_stack[-1] = ns_stack[-1][: -(len(target) + 1)]
                else:
                    ns_stack.pop()
            continue

        m_decl = decl_re.match(line)
        if m_decl:
            name = m_decl.group(1)
            if line.lstrip().startswith("private "):
                # Skip private helper lemmas for external #print axioms (still checked transitively via public theorems)
                continue
            prefix = ".".join(ns_stack)
            fqn = f"{prefix}.{name}" if prefix else name
            decls.append(fqn)

    return decls


def find_lake_binary() -> str | None:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.is_file() and os.access(elan_lake, os.X_OK):
        return str(elan_lake)
    return None


def run_lean_checks(proof_files: list[Path], require_lean: bool) -> list[str]:
    lake_bin = find_lake_binary()
    if not lake_bin:
        msg = "Lean/Lake binary not found on PATH."
        if require_lean:
            return [msg]
        print(f"[SKIP] {msg} Skipping Lean kernel build & axiom check.")
        return []

    errors: list[str] = []
    modules: list[str] = ["T2Crypto"]
    all_decls: list[str] = []

    for pf in sorted(proof_files):
        rel = pf.relative_to(REPO_ROOT).with_suffix("")
        mod = ".".join(rel.parts)
        modules.append(mod)
        all_decls.extend(extract_proof_declarations(pf))

    # 1. Build T2Crypto and every proof module
    print(f"[INFO] Running `{lake_bin} build {' '.join(modules)}`...")
    build_proc = subprocess.run(
        [lake_bin, "build", *modules],
        cwd=REPO_ROOT,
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

    # Check build output for any sorry warnings
    combined_out = (build_proc.stdout or "") + "\n" + (build_proc.stderr or "")
    if "declaration uses 'sorry'" in combined_out:
        errors.append("`lake build` reported `declaration uses 'sorry'`")

    # 2. Axiom whitelist check via `#print axioms`
    if not all_decls:
        print("[INFO] No public theorem/lemma declarations found in T2Crypto/Proofs/ to check axioms.")
        return errors

    probe_lines = [f"import {m}" for m in modules]
    probe_lines.append("")
    for decl in all_decls:
        probe_lines.append(f"#print axioms {decl}")

    with tempfile.NamedTemporaryFile(
        mode="w", suffix=".lean", dir=REPO_ROOT, delete=False, encoding="utf-8"
    ) as tmp:
        tmp.write("\n".join(probe_lines) + "\n")
        probe_path = Path(tmp.name)

    try:
        print(f"[INFO] Checking `#print axioms` for {len(all_decls)} declaration(s)...")
        ax_proc = subprocess.run(
            [lake_bin, "env", "lean", str(probe_path)],
            cwd=REPO_ROOT,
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

        missing = [d for d in all_decls if d not in checked]
        if missing:
            errors.append(f"Could not verify `#print axioms` output for: {missing}")
    finally:
        probe_path.unlink(missing_ok=True)

    return errors


def update_checksum_manifest() -> None:
    data = {}
    for rel in FROZEN_FILES:
        fpath = REPO_ROOT / rel
        if not fpath.exists():
            raise FileNotFoundError(f"Missing {rel}")
        data[rel] = sha256_file(fpath)
    CHECKSUM_MANIFEST.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[OK] Updated {CHECKSUM_MANIFEST.relative_to(REPO_ROOT)}")


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify T2Crypto proofs, spec integrity, and axioms.")
    parser.add_argument(
        "--mode",
        choices=["static", "full"],
        default="static",
        help="Verification mode: `static` (anti-cheat + spec guard) or `full` (+ lake build + axioms).",
    )
    parser.add_argument(
        "--base-ref",
        default=None,
        help="Git base ref for PR diff check (e.g. origin/main).",
    )
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail if `lake` is unavailable in `--mode full`.",
    )
    parser.add_argument(
        "--allow-spec-change",
        action="store_true",
        help="Maintainer-only override to skip spec immutability check.",
    )
    parser.add_argument(
        "--update-spec-checksums",
        action="store_true",
        help="Maintainer-only: regenerate scripts/spec_checksums.json from current spec files and exit.",
    )
    args = parser.parse_args()

    if args.update_spec_checksums:
        update_checksum_manifest()
        return 0

    errors: list[str] = []

    # 1. Spec immutability
    errors.extend(check_spec_immutability(args.base_ref, args.allow_spec_change))

    # 2. Static checks on T2Crypto/Spec.lean, T2Crypto.lean, and T2Crypto/Proofs/*.lean
    spec_path = REPO_ROOT / "T2Crypto" / "Spec.lean"
    if spec_path.exists():
        errors.extend(check_static_file(spec_path, is_spec=True))

    root_path = REPO_ROOT / "T2Crypto.lean"
    if root_path.exists():
        errors.extend(check_static_file(root_path, is_spec=False))

    proofs_dir = REPO_ROOT / "T2Crypto" / "Proofs"
    proof_files = sorted(proofs_dir.rglob("*.lean")) if proofs_dir.exists() else []
    for pf in proof_files:
        errors.extend(check_static_file(pf, is_spec=False))

    # 3. Lean build & axiom whitelist
    if args.mode == "full" and not errors:
        errors.extend(run_lean_checks(proof_files, require_lean=args.require_lean))

    if errors:
        print("\n[FAIL] Verification failed with the following errors:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print(f"[PASS] All `{args.mode}` checks passed ({len(proof_files)} proof file(s) scanned).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
