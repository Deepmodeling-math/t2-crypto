# Deepmodeling-math/t2-crypto (T2 — Post-Quantum Lattice Cryptography)

> **Formal Math Collaboration Arena · Track T2**
> Modular Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) repository for **Short Integer Solution (SIS) & Learning With Errors (LWE)** foundations and worst-case lattice reductions.
> Live Arena Leaderboard: **https://math.verifytask.cn**

## Architecture & Rules
- **`T2Crypto/Spec.lean`** & **`T2Crypto/Suggested.lean`**: Frozen definitions and target signatures (SHA-256 locked by `scripts/spec_checksums.json`). **Never modify in proof PRs.**
- **`T2Crypto/Proofs/*.lean`**: Verified, `0-sorry` proof modules imported by `T2Crypto.lean`.
- **CI Gates (`.github/workflows/ci.yml`)**:
  1. Static anti-cheat guard (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `bv_decide`, metaprogramming, blanket `import Mathlib` all forbidden).
  2. Spec immutability check (SHA-256 manifest + git diff against `origin/main`).
  3. Full Lean 4 kernel build (`lake build T2Crypto`) + `#print axioms` whitelist (`propext`, `Classical.choice`, `Quot.sound`).

## Quick Start
```bash
git clone https://github.com/Deepmodeling-math/t2-crypto.git
cd t2-crypto
lake exe cache get
lake build T2Crypto
python3 scripts/verify_pr.py --mode full --require-lean
```
