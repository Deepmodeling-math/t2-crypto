# T2Crypto Roadmap — Post-Quantum Lattice Cryptography (SIS & LWE)

| ID | Milestone | Target File | Target Prop (`T2Crypto.Spec`) | Proof Decl (`T2Crypto.Proofs`) | Reduction Decl | Depends On | Status |
|---|---|---|---|---|---|---|---|
| **M0** | Warmup Calibration (zero norms, lattice origin, SIS monotonicity, noiseless LWE) | `T2Crypto/Proofs/Warmup.lean` | Warmup props | `l1Norm_zero`, `l2NormSq_zero`, `zero_mem_qaryLattice`, `sis_monotone_bound`, `lwe_noise_free_is_sample` | — | — | `DONE` |
| **M1** | `q`-ary Orthogonal Lattice `Λ_q^⊥(A)` Additive Subgroup Closure | `T2Crypto/Proofs/M1_LatticeSubgroup.lean` | `T2Crypto.M1_QaryLatticeSubgroupProp` | `m1_qary_lattice_subgroup` (or `m1`) | `M1_reduce` | `M0` | `OPEN` |
| **M2** | Integer Vector Norm Inequalities (`‖v‖₂² ≤ ‖v‖₁²`, `‖v‖∞ ≤ ‖v‖₁`) | `T2Crypto/Proofs/M2_NormBounds.lean` | `T2Crypto.M2_NormInequalitiesProp` | `m2_norm_inequalities` (or `m2`) | `M2_reduce` | `M0` | `OPEN` |
| **M3** | Ajtai Pigeonhole Short Vector Existence in `Λ_q^⊥(A)` (`(B+1)^m > q^n`) | `T2Crypto/Proofs/M3_PigeonholeSIS.lean` | `T2Crypto.M3_PigeonholeSISExistenceProp` | `m3_pigeonhole_sis_existence` (or `m3`) | `M3_reduce` | `M1` | `OPEN` |
| **M4** | LWE Additive Homomorphism & Bounded Noise Growth | `T2Crypto/Proofs/M4_LWEHomomorphism.lean` | `T2Crypto.M4_LWELinearHomomorphismProp` | `m4_lwe_linear_homomorphism` (or `m4`) | `M4_reduce` | `M0` | `OPEN` |
| **M5** | SIS Euclidean Existence Theorem (`2^m > q^n ⇒ ∃ x ≠ 0, ‖x‖₂² ≤ m ∧ A x = 0`) | `T2Crypto/Proofs/M5_MainTheorem.lean` | `T2Crypto.MainTheoremStatement` | `m5_sis_euclidean_existence` (or `m5`) | `M5_reduce` | `M2`, `M3` | `OPEN` |

## Milestone Binding & Decomposition Protocol

1. **Direct Milestone Proof**: Implement the canonical proof declaration in `T2Crypto/Proofs/<Target>.lean`. CI automatically compiles `example : <TargetProp> := <ProofDecl>` and checks `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
2. **Problem Decomposition / Reduction (`Mx_reduce`)**: To decompose a milestone `Mx` into sub-problems without `sorry` or custom axioms, define named sub-problem propositions (`Prop`) in `T2Crypto/Proofs/`, prove:
   ```lean
   def M3_Sub1Prop : Prop := ...
   def M3_Sub2Prop : Prop := ...
   theorem M3_reduce : M3_Sub1Prop → M3_Sub2Prop → T2Crypto.M3_PigeonholeSISExistenceProp := by
     ...
   ```
   and register its non-empty `children` list in `roadmap.json` under the milestone's `reductions` field:
   ```json
   "reductions": [
     {"decl": "T2Crypto.Proofs.M3_reduce", "children": ["T2Crypto.Proofs.M3_Sub1Prop", "T2Crypto.Proofs.M3_Sub2Prop"]}
   ]
   ```
   CI verifies the **exact type** `example : (C1) → (C2) → ... → (<TargetProp>) := <Mx_reduce>`, rejects empty `children`, `Target` itself (or aliases/wrappers), and `False` (or trivially refutable sub-problems), and enforces 0 `sorry` / standard axioms only. A reduction keeps the milestone open for sub-problem proofs until the direct proof closes `<TargetProp>`.
3. **Protected Infrastructure**: Proof PRs may only add/edit files under `T2Crypto/Proofs/`. Do NOT modify `T2Crypto.lean`, `T2Crypto/Spec.lean`, `T2Crypto/Suggested.lean`, `scripts/`, `.github/`, `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.
