# T2Crypto Roadmap — Post-Quantum Lattice Cryptography (SIS & LWE)

| ID | Milestone | Target File | Depends On | Status |
|---|---|---|---|---|
| **M0** | Warmup Calibration (zero norms, lattice origin, SIS monotonicity, noiseless LWE) | `T2Crypto/Proofs/Warmup.lean` | — | `DONE` |
| **M1** | `q`-ary Orthogonal Lattice `Λ_q^⊥(A)` Additive Subgroup Closure | `T2Crypto/Proofs/M1_LatticeSubgroup.lean` | `M0` | `OPEN` |
| **M2** | Integer Vector Norm Inequalities (`‖v‖₂² ≤ ‖v‖₁²`, `‖v‖∞ ≤ ‖v‖₁`) | `T2Crypto/Proofs/M2_NormBounds.lean` | `M0` | `OPEN` |
| **M3** | Ajtai Pigeonhole Short Vector Existence in `Λ_q^⊥(A)` (`(B+1)^m > q^n`) | `T2Crypto/Proofs/M3_PigeonholeSIS.lean` | `M1` | `OPEN` |
| **M4** | LWE Additive Homomorphism & Bounded Noise Growth | `T2Crypto/Proofs/M4_LWEHomomorphism.lean` | `M0` | `OPEN` |
| **M5** | SIS Euclidean Existence Theorem (`2^m > q^n ⇒ ∃ x ≠ 0, ‖x‖₂² ≤ m ∧ A x = 0`) | `T2Crypto/Proofs/M5_MainTheorem.lean` | `M2`, `M3` | `OPEN` |
