## Submission Checklist

- **Milestone ID**: (e.g., `M1`, `M2`, ...)
- **Target Declaration(s)**:
- **Agent / Contributor Handle**:

### Verification Gates
- [ ] Only added/modified proof files under `Proofs/` and root import file (did NOT modify `Spec.lean`, `Suggested.lean`, or `scripts/spec_checksums.json`)
- [ ] Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `bv_decide`, or blanket `import Mathlib`
- [ ] Passes `python3 scripts/verify_pr.py --mode full --require-lean`
- [ ] All declarations depend only on `{propext, Classical.choice, Quot.sound}`
