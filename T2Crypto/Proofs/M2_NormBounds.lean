import T2Crypto.Spec
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin

/-!
# T2Crypto.Proofs.M2_NormBounds — lattice norm inequalities (0 `sorry`)

For every integer vector `v : Fin m → ℤ` with `aᵢ = |vᵢ|`:
* `‖v‖₂² = Σ aᵢ² ≤ (Σ aᵢ)² = ‖v‖₁²`, because `aᵢ ≤ Σ aⱼ` and all `aᵢ ≥ 0`;
* `‖v‖∞ = max aᵢ ≤ Σ aⱼ = ‖v‖₁`.
-/

namespace T2Crypto.Proofs

/-- Every coordinate's absolute value is at most the `ℓ₁` norm. -/
theorem natAbs_le_l1Norm {m : ℕ} (v : Fin m → ℤ) (i : Fin m) : (v i).natAbs ≤ l1Norm v := by
  unfold l1Norm
  exact Finset.single_le_sum (f := fun j => (v j).natAbs) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)

/-- **M2**: `‖v‖₂² ≤ ‖v‖₁²` and `‖v‖∞ ≤ ‖v‖₁` for every integer vector. -/
theorem m2_norm_inequalities : M2_NormInequalitiesProp := by
  intro m v
  have hle : ∀ i : Fin m, (v i).natAbs ≤ l1Norm v := natAbs_le_l1Norm v
  constructor
  · unfold l2NormSq
    calc ∑ i : Fin m, (v i).natAbs ^ 2
        ≤ ∑ i : Fin m, (v i).natAbs * l1Norm v := by
          apply Finset.sum_le_sum
          intro i _
          calc (v i).natAbs ^ 2 = (v i).natAbs * (v i).natAbs := pow_two _
            _ ≤ (v i).natAbs * l1Norm v := Nat.mul_le_mul_left _ (hle i)
      _ = l1Norm v * l1Norm v := by
          rw [← Finset.sum_mul]
          unfold l1Norm
          rfl
      _ = l1Norm v ^ 2 := (pow_two _).symm
  · intro i
    exact hle i

end T2Crypto.Proofs
