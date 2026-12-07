import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# T2Crypto.Spec — Frozen Specification (DO NOT MODIFY IN PROOF PRs)

Target problem family: **Post-Quantum Lattice Cryptography — Short Integer Solution (SIS) &
Learning With Errors (LWE) Foundations and Worst-Case Reductions**.

This file contains ONLY `sorry`-free definitions and proposition types.
PRs proving milestones must live in `T2Crypto/Proofs/` and MUST NOT modify this file.
-/

namespace T2Crypto

/-- `ℓ₁` norm of an integer vector `v : Fin m → ℤ`. -/
def l1Norm {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, (v i).natAbs

/-- Squared Euclidean (`ℓ₂²`) norm of an integer vector `v : Fin m → ℤ`. -/
def l2NormSq {m : ℕ} (v : Fin m → ℤ) : ℕ :=
  ∑ i : Fin m, (v i).natAbs ^ 2

/-- `ℓ∞` norm bound: every coordinate of `v` has absolute value at most `B`. -/
def IsInfBounded {m : ℕ} (v : Fin m → ℤ) (B : ℕ) : Prop :=
  ∀ i : Fin m, (v i).natAbs ≤ B

/-- Matrix-vector product `A * x mod q` for `A ∈ (ℤ/qℤ)^{n × m}` and `x ∈ ℤ^m`. -/
def matVecMod {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x : Fin m → ℤ) : Fin n → ZMod q :=
  fun i => ∑ j : Fin m, A i j * (x j : ZMod q)

/-- Membership in the `q`-ary orthogonal lattice `Λ_q^⊥(A) = { x ∈ ℤ^m : A x ≡ 0 (mod q) }`. -/
def IsQaryLatticeMem {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x : Fin m → ℤ) : Prop :=
  matVecMod A x = 0

/-- A valid Short Integer Solution (`SIS_{n, m, q, β}`): non-zero `x ∈ Λ_q^⊥(A)` with `‖x‖₂ ≤ β`. -/
def IsSISSolution {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (β : ℕ) (x : Fin m → ℤ) : Prop :=
  x ≠ 0 ∧ l2NormSq x ≤ β ^ 2 ∧ IsQaryLatticeMem A x

/-- Inner product `⟨a, s⟩ mod q` used in Learning With Errors (LWE). -/
def lweInner {n q : ℕ} (a s : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, a i * s i

/-- `(a, b)` is a bounded-noise LWE sample for secret `s` with error bound `B`: `b = ⟨a, s⟩ + e (mod q)`, `|e| ≤ B`. -/
def IsLWESample {n q : ℕ} (s : Fin n → ZMod q) (B : ℕ) (a : Fin n → ZMod q) (b : ZMod q) : Prop :=
  ∃ e : ℤ, e.natAbs ≤ B ∧ b = lweInner a s + (e : ZMod q)

/-- **M1 Target Prop (Lattice Closure)**: `Λ_q^⊥(A)` is closed under vector addition and negation. -/
def M1_QaryLatticeSubgroupProp : Prop :=
  ∀ {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x y : Fin m → ℤ),
    IsQaryLatticeMem A x →
    IsQaryLatticeMem A y →
    IsQaryLatticeMem A (x + y) ∧ IsQaryLatticeMem A (-x)

/-- **M2 Target Prop (Norm Inequalities)**: `‖v‖₂² ≤ ‖v‖₁²` and `IsInfBounded v (l1Norm v)`. -/
def M2_NormInequalitiesProp : Prop :=
  ∀ {m : ℕ} (v : Fin m → ℤ),
    l2NormSq v ≤ (l1Norm v) ^ 2 ∧ IsInfBounded v (l1Norm v)

/-- **M3 Target Prop (Ajtai Pigeonhole SIS Existence)**: For `q ≥ 1` and `(B + 1)^m > q^n`, every `A` admits a non-zero short vector in `Λ_q^⊥(A)` with `IsInfBounded x B`. -/
def M3_PigeonholeSISExistenceProp : Prop :=
  ∀ {n m q B : ℕ} (A : Fin n → Fin m → ZMod q),
    1 ≤ q →
    q ^ n < (B + 1) ^ m →
    ∃ x : Fin m → ℤ, x ≠ 0 ∧ IsInfBounded x B ∧ IsQaryLatticeMem A x

/-- **M4 Target Prop (LWE Linear Combination Noise Growth)**: Adding two bounded-noise LWE samples yields a valid LWE sample with bound `B₁ + B₂`. -/
def M4_LWELinearHomomorphismProp : Prop :=
  ∀ {n q B₁ B₂ : ℕ} (s a₁ a₂ : Fin n → ZMod q) (b₁ b₂ : ZMod q),
    IsLWESample s B₁ a₁ b₁ →
    IsLWESample s B₂ a₂ b₂ →
    IsLWESample s (B₁ + B₂) (a₁ + a₂) (b₁ + b₂)

/-- **M5 Main Theorem Statement (SIS Euclidean Existence Bound)**: For `q ≥ 1` and `2^m > q^n`, every `A ∈ (ℤ/qℤ)^{n×m}` has a `{-1,0,1}`-valued SIS solution of squared Euclidean norm at most `m`. -/
def MainTheoremStatement : Prop :=
  ∀ {n m q : ℕ} (A : Fin n → Fin m → ZMod q),
    1 ≤ q →
    q ^ n < 2 ^ m →
    ∃ x : Fin m → ℤ, x ≠ 0 ∧ l2NormSq x ≤ m ∧ IsQaryLatticeMem A x

end T2Crypto
