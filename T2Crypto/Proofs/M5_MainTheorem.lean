import T2Crypto.Spec
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Ring

/-!
# M5 — SIS Euclidean Existence Theorem

For `q ≥ 1` with `2 ^ m > q ^ n`, every matrix `A ∈ (ℤ/qℤ)^{n × m}` admits a non-zero
`{-1, 0, 1}`-valued integer vector `x ∈ ℤ^m` with `A x ≡ 0 (mod q)` and `‖x‖₂² ≤ m`.

Proof (Ajtai pigeonhole over `{0,1}^m`): the map `{0,1}^m → (ℤ/qℤ)^n`, `p ↦ A p`, goes from a
set of `2^m` elements into a set of `q^n` elements, so two distinct `p₁ ≠ p₂` collide. Their
difference `x := p₁ - p₂` is a non-zero `{-1,0,1}`-vector killed by `A`, and its squared
Euclidean norm is at most the number of coordinates, i.e. `m`.
-/

set_option linter.style.haveILetI false

namespace T2Crypto.Proofs

/-- Matrix-vector product over `ℤ` vectors is additive: `A (u - v) = A u - A v`. -/
theorem matVecMod_sub {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (u v : Fin m → ℤ) :
    T2Crypto.matVecMod A (u - v) = T2Crypto.matVecMod A u - T2Crypto.matVecMod A v := by
  funext i
  calc T2Crypto.matVecMod A (u - v) i
      = ∑ j : Fin m, A i j * ((u j - v j : ℤ) : ZMod q) := rfl
    _ = ∑ j : Fin m, (A i j * (u j : ZMod q) - A i j * (v j : ZMod q)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.cast_sub]
        ring
    _ = (∑ j : Fin m, A i j * (u j : ZMod q)) - ∑ j : Fin m, A i j * (v j : ZMod q) :=
        Finset.sum_sub_distrib
          (f := fun j : Fin m => A i j * (u j : ZMod q))
          (g := fun j : Fin m => A i j * (v j : ZMod q))
    _ = T2Crypto.matVecMod A u i - T2Crypto.matVecMod A v i := rfl

/-- The integer vector induced by a `{0,1}`-valued (boolean) vector. -/
def indVec {m : ℕ} (p : Fin m → Bool) : Fin m → ℤ := fun i => if p i then 1 else 0

/-- Every coordinate of a difference of two `{0,1}`-vectors has absolute value at most `1`. -/
theorem indVec_sub_apply_natAbs_le_one {m : ℕ} (p q : Fin m → Bool) (i : Fin m) :
    (indVec p i - indVec q i).natAbs ≤ 1 := by
  unfold indVec
  rcases p i <;> rcases q i <;> simp

/-- A difference of two `{0,1}`-vectors is `ℓ∞`-bounded by `1`. -/
theorem indVec_sub_infBounded {m : ℕ} (p q : Fin m → Bool) :
    T2Crypto.IsInfBounded (indVec p - indVec q) 1 :=
  fun i => indVec_sub_apply_natAbs_le_one p q i

/-- A difference of two `{0,1}`-vectors in `ℤ^m` has squared Euclidean norm at most `m`. -/
theorem indVec_sub_l2NormSq_le {m : ℕ} (p q : Fin m → Bool) :
    T2Crypto.l2NormSq (indVec p - indVec q) ≤ m := by
  have hle : T2Crypto.l2NormSq (indVec p - indVec q) ≤ ∑ _i : Fin m, (1 : ℕ) := by
    rw [T2Crypto.l2NormSq]
    refine Finset.sum_le_sum ?_
    intro i _
    have h := indVec_sub_apply_natAbs_le_one p q i
    have h2 : ((indVec p - indVec q) i).natAbs ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h 2
    simpa using h2
  have hsum : (∑ _i : Fin m, (1 : ℕ)) = m := by simp
  rw [hsum] at hle
  exact hle

/-- Distinct `{0,1}`-vectors have distinct induced integer vectors. -/
theorem indVec_sub_ne_zero {m : ℕ} {p q : Fin m → Bool} (h : p ≠ q) :
    indVec p - indVec q ≠ 0 := by
  intro hzero
  apply h
  funext i
  have hi : indVec p i - indVec q i = 0 := by
    have := congrFun hzero i
    simpa using this
  revert hi
  unfold indVec
  rcases p i <;> rcases q i <;> simp

/-- **M5 — SIS Euclidean Existence Theorem (`‖x‖₂² ≤ m` for `2^m > q^n`).** -/
theorem m5_sis_euclidean_existence : T2Crypto.MainTheoremStatement := by
  intro n m q A hq hlt
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have hcard : Fintype.card (Fin n → ZMod q) < Fintype.card (Fin m → Bool) := by
    rw [Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_bool, ZMod.card q]
    exact hlt
  obtain ⟨p₁, p₂, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun p : Fin m → Bool => T2Crypto.matVecMod A (indVec p))
      hcard
  refine ⟨indVec p₁ - indVec p₂, indVec_sub_ne_zero hne, indVec_sub_l2NormSq_le p₁ p₂, ?_⟩
  show T2Crypto.matVecMod A (indVec p₁ - indVec p₂) = 0
  rw [matVecMod_sub, heq, sub_self]

/-- Alias of `m5_sis_euclidean_existence`. -/
theorem m5 : T2Crypto.MainTheoremStatement := m5_sis_euclidean_existence

end T2Crypto.Proofs
