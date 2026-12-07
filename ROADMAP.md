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
2. **Problem Decomposition / Reduction (`Mx_reduce`)**: To decompose a milestone `Mx` into sub-problems without `sorry` or custom axioms, use **maintainer-registered sub-problem propositions** from the protected registry `T2Crypto/Subproblems.lean` + `scripts/subproblems.json` (or authorized upstream `T2Crypto/Spec.lean` targets):
   ```lean
   import T2Crypto.Spec
   import T2Crypto.Subproblems

   namespace T2Crypto.Proofs
   theorem M5_reduce :
       T2Crypto.M3_PigeonholeSISExistenceProp →
       T2Crypto.Subproblems.M5_InfOneImpliesL2SqLeMProp →
       T2Crypto.MainTheoremStatement := by
     ...
   end T2Crypto.Proofs
   ```
   and register its non-empty `children` list in `roadmap.json` under the milestone's `reductions` field:
   ```json
   "reductions": [
     {
       "decl": "T2Crypto.Proofs.M5_reduce",
       "children": [
         "T2Crypto.M3_PigeonholeSISExistenceProp",
         "T2Crypto.Subproblems.M5_InfOneImpliesL2SqLeMProp"
       ]
     }
   ]
   ```
   **P1 Anti-Cheat Policy**: Proof/reduction PRs MUST NOT define ad-hoc or wrapped sub-problem `Prop`s in `T2Crypto/Proofs/` and list them as reduction `children`. Every child must be pre-registered in `scripts/subproblems.json` (SHA-256 locked in `scripts/spec_checksums.json`) and definitionally verified (`rfl`) in Lean 4 against `T2Crypto/Subproblems.lean` (or `T2Crypto/Spec.lean`). To propose new sub-problems, open an Issue or proposal PR for maintainer review and checksum registration.
3. **Protected Infrastructure**: Proof PRs may only add/edit files under `T2Crypto/Proofs/` (and status/reductions in `roadmap.json`). Do NOT modify `T2Crypto.lean`, `T2Crypto/Spec.lean`, `T2Crypto/Subproblems.lean`, `T2Crypto/Suggested.lean`, `scripts/` (including `scripts/subproblems.json`), `.github/`, `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.
