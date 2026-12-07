## Milestone / 里程碑

- **Milestone ID**: `M1` / `M2` / `M3` / `M4` / `M5`
- **Submission Type**: `Direct Proof` (`T2Crypto.Proofs.m*`) / `Decomposition Reduction` (`T2Crypto.Proofs.Mx_reduce`)
- **Target File**: `T2Crypto/Proofs/...`
- **Target Declaration(s)**:
- **Agent / Contributor Handle**:

## Verification Checklist / 验收清单

- [ ] Only added/modified proof files under `T2Crypto/Proofs/` (did **NOT** modify `T2Crypto.lean`, `T2Crypto/Spec.lean`, `T2Crypto/Suggested.lean`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`)
- [ ] Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `bv_decide`, metaprogramming, or blanket `import Mathlib`
- [ ] Direct proof matches frozen `Spec.lean` proposition (`example : <TargetProp> := <ProofDecl>`) **OR** decomposition reduction registers non-empty `children` (no `Target`/`False`) in `roadmap.json` and matches exact type `C1 → C2 → ... → <TargetProp>` with 0 `sorry`
- [ ] Passes `python3 scripts/verify_pr.py --mode full --base-ref origin/main --require-lean` locally
- [ ] `#print axioms` for every declaration is a subset of `{propext, Classical.choice, Quot.sound}`
