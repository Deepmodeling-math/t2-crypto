import T2Crypto.Spec

/-!
# T2Crypto.Subproblems — Maintainer-Protected Subproblem Registry (DO NOT MODIFY IN PROOF PRs)

This file defines frozen, `sorry`-free subproblem propositions (`Prop`) approved by
maintainers for decomposition reductions (`Mx_reduce`) in `Deepmodeling-math/t2-crypto`.

Security Policy (P1 Anti-Cheat):
- Proof and reduction PRs MUST NOT define ad-hoc subproblems in `T2Crypto/Proofs/` and
  register them as reduction `children` in `roadmap.json`.
- Every `child` listed in `roadmap.json` under `milestones[*].reductions[*].children`
  must be pre-registered in `scripts/subproblems.json`, verified by SHA-256 in
  `scripts/spec_checksums.json`, and definitionally matched (`rfl`) in Lean 4 against
  this protected file (or an authorized upstream milestone target in `T2Crypto/Spec.lean`).
- To propose new decomposition subproblems, open a dedicated proposal Issue / PR for
  maintainer review; once approved, maintainers add the subproblem here and regenerate
  `scripts/spec_checksums.json`.
-/

namespace T2Crypto.Subproblems

/-- **M1.1 Subproblem (Additive Closure)**: `Λ_q^⊥(A)` is closed under vector addition. -/
def M1_LatticeAddClosureProp : Prop :=
  ∀ {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x y : Fin m → ℤ),
    T2Crypto.IsQaryLatticeMem A x →
    T2Crypto.IsQaryLatticeMem A y →
    T2Crypto.IsQaryLatticeMem A (x + y)

/-- **M1.2 Subproblem (Negation Closure)**: `Λ_q^⊥(A)` is closed under vector negation. -/
def M1_LatticeNegClosureProp : Prop :=
  ∀ {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x : Fin m → ℤ),
    T2Crypto.IsQaryLatticeMem A x →
    T2Crypto.IsQaryLatticeMem A (-x)

/-- **M2.1 Subproblem (`ℓ₂² ≤ ℓ₁²`)**: The squared Euclidean norm never exceeds the squared `ℓ₁` norm. -/
def M2_L2SqLeL1SqProp : Prop :=
  ∀ {m : ℕ} (v : Fin m → ℤ), T2Crypto.l2NormSq v ≤ (T2Crypto.l1Norm v) ^ 2

/-- **M2.2 Subproblem (`ℓ∞ ≤ ℓ₁`)**: Every coordinate magnitude is bounded by the `ℓ₁` norm. -/
def M2_InfLeL1Prop : Prop :=
  ∀ {m : ℕ} (v : Fin m → ℤ), T2Crypto.IsInfBounded v (T2Crypto.l1Norm v)

/-- **M5.1 Subproblem (`ℓ∞ ≤ 1 ⇒ ℓ₂² ≤ m`)**: Any `{-1, 0, 1}`-valued vector in `ℤ^m` has squared Euclidean norm at most `m`. -/
def M5_InfOneImpliesL2SqLeMProp : Prop :=
  ∀ {m : ℕ} (x : Fin m → ℤ), T2Crypto.IsInfBounded x 1 → T2Crypto.l2NormSq x ≤ m

end T2Crypto.Subproblems
