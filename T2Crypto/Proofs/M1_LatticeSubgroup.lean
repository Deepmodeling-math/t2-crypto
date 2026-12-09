import T2Crypto.Spec
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# T2Crypto.Proofs.M1_LatticeSubgroup — q-ary orthogonal lattice is an additive subgroup (0 `sorry`)

The `q`-ary orthogonal lattice `Λ_q^⊥(A) = { x : ℤ^m | A x ≡ 0 (mod q) }` is closed under
vector addition and negation: the map `x ↦ A x mod q` is `ℤ`-linear, and `0` is fixed by it.
-/

namespace T2Crypto.Proofs

/-- `matVecMod` is additive in the vector argument. -/
theorem matVecMod_add {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x y : Fin m → ℤ) :
    matVecMod A (x + y) = matVecMod A x + matVecMod A y := by
  unfold matVecMod
  funext i
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

/-- `matVecMod` is compatible with negation of the vector argument. -/
theorem matVecMod_neg {n m q : ℕ} (A : Fin n → Fin m → ZMod q) (x : Fin m → ℤ) :
    matVecMod A (-x) = -matVecMod A x := by
  unfold matVecMod
  funext i
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-- **M1**: `Λ_q^⊥(A)` is closed under addition and negation, i.e. it is an additive subgroup. -/
theorem m1_qary_lattice_subgroup : M1_QaryLatticeSubgroupProp := by
  intro n m q A x y hx hy
  constructor
  · unfold IsQaryLatticeMem at *
    rw [matVecMod_add, hx, hy, add_zero]
  · unfold IsQaryLatticeMem at *
    rw [matVecMod_neg, hx, neg_zero]

end T2Crypto.Proofs
