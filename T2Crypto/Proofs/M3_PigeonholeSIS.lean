import T2Crypto.Spec
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith

/-!
# T2Crypto.Proofs.M3_PigeonholeSIS — Ajtai Pigeonhole SIS Existence (0 `sorry`)

This module proves `T2Crypto.M3_PigeonholeSISExistenceProp`:

> for `q ≥ 1` and `q ^ n < (B + 1) ^ m`, every `A ∈ (ℤ/qℤ)^{n × m}` admits a non-zero
> `x : Fin m → ℤ` with `IsInfBounded x B` and `x ∈ Λ_q^⊥(A)`.

Proof sketch (pigeonhole / Ajtai):
the map `f : {0, …, B}^m → (ℤ/qℤ)^n`, `f v := A · v mod q`, has domain of cardinality
`(B + 1)^m` strictly larger than its codomain of cardinality `q^n`, so by the pigeonhole
principle two distinct vectors `v ≠ w` have `f v = f w`. Their difference `x := v - w` is
non-zero, every coordinate of `x` has magnitude at most `B`, and by linearity of `f` we get
`A · x ≡ A · v - A · w ≡ 0 (mod q)`, i.e. `x ∈ Λ_q^⊥(A)`.
-/

namespace T2Crypto.Proofs

open Finset

/-- Every entry of a vector with values in `{0, …, B}`, i.e. in `Fin (B + 1)`, is at most `B`. -/
private lemma fin_coe_le (B : ℕ) (a : Fin (B + 1)) : (a : ℕ) ≤ B :=
  Nat.lt_succ_iff.mp a.isLt

/-- The difference of two naturals that are both at most `B` has absolute value at most `B`. -/
private lemma int_natAbs_sub_le (B : ℕ) {a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ B := by
  rcases le_total b a with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    exact le_trans (Nat.sub_le a b) ha
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    exact le_trans (Nat.sub_le b a) hb

/-- **M3 (Ajtai Pigeonhole SIS Existence)**: if `q ≥ 1` and `q ^ n < (B + 1) ^ m` then every
`A : Fin n → Fin m → ZMod q` admits a non-zero `B`-bounded vector in `Λ_q^⊥(A)`. -/
theorem m3_pigeonhole_sis_existence : M3_PigeonholeSISExistenceProp := by
  intro n m q B A hq hlt
  have hq0 : q ≠ 0 := Nat.one_le_iff_ne_zero.mp hq
  have : NeZero q := ⟨hq0⟩
  -- The pigeonhole map `v ↦ A · v mod q` on the box `{0, …, B}^m`.
  let f : (Fin m → Fin (B + 1)) → (Fin n → ZMod q) :=
    fun v i => ∑ j, A i j * ((v j : ℕ) : ZMod q)
  have hcard : Fintype.card (Fin n → ZMod q) < Fintype.card (Fin m → Fin (B + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card q, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    exact hlt
  obtain ⟨v, w, hne, hvw⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- The short vector is the difference of the colliding box vectors.
  set x : Fin m → ℤ := fun j => ((v j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) with hxdef
  have hfv : ∀ i, f v i = (∑ j, A i j * ((v j : ℕ) : ZMod q)) := fun _ => rfl
  have hfw : ∀ i, f w i = (∑ j, A i j * ((w j : ℕ) : ZMod q)) := fun _ => rfl
  have hpoint : ∀ i, (∑ j, A i j * ((v j : ℕ) : ZMod q))
      = ∑ j, A i j * ((w j : ℕ) : ZMod q) := by
    intro i
    have h := congrFun hvw i
    rwa [hfv i, hfw i] at h
  refine ⟨x, ?_, ?_, ?_⟩
  · -- `x` is non-zero, because `v` and `w` are distinct box vectors
    intro hx0
    refine hne (funext fun j => Fin.ext ?_)
    have hcoord : ((v j : ℕ) : ℤ) = ((w j : ℕ) : ℤ) := by
      have h := congrFun hx0 j
      simp only [Pi.zero_apply] at h
      simp only [hxdef] at h
      linarith
    exact Int.ofNat_inj.mp hcoord
  · -- every coordinate of `x` has magnitude at most `B`
    intro j
    exact int_natAbs_sub_le B (fin_coe_le B (v j)) (fin_coe_le B (w j))
  · -- linearity: `A · x = A · v - A · w ≡ 0 (mod q)`
    unfold IsQaryLatticeMem matVecMod
    funext i
    have hcast : ∀ j, ((x j : ℤ) : ZMod q)
        = ((v j : ℕ) : ZMod q) - ((w j : ℕ) : ZMod q) := by
      intro j
      simp only [hxdef]
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hsplit : (∑ j, A i j * ((x j : ℤ) : ZMod q))
        = (∑ j, A i j * ((v j : ℕ) : ZMod q))
          - (∑ j, A i j * ((w j : ℕ) : ZMod q)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hcast j, mul_sub]
    rw [hsplit, hpoint i]
    simp

/-- Alias of `m3_pigeonhole_sis_existence` (roadmap proof alias). -/
theorem m3 : M3_PigeonholeSISExistenceProp := m3_pigeonhole_sis_existence

end T2Crypto.Proofs
