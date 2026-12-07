import T2Crypto.Spec
import T2Crypto.Subproblems
import T2Crypto.Proofs.Warmup

/-!
# T2Crypto: Post-Quantum Lattice Cryptography — SIS & LWE Reductions (T2)

Root module of the verified library.
Only `T2Crypto.Spec` (frozen, `sorry`-free definitions and theorem propositions),
`T2Crypto.Subproblems` (maintainer-protected decomposition subproblems), and
verified `sorry`-free modules under `T2Crypto.Proofs.*` may be imported here.
`T2Crypto.Suggested` is intentionally NOT imported so `lake build T2Crypto` stays 0-`sorry`.
-/
