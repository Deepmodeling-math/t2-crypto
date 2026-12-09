import Mathlib.Tactic.Ring
import T2Crypto.Spec

/-!
# T2Crypto.Proofs.M4_LWEHomomorphism — LWE Additive Homomorphism & Noise Growth (0 `sorry`)

Adding two bounded-noise LWE samples for the same secret `s` yields a bounded-noise sample
for `s`, with the noise bound adding (`B₁ + B₂`). The witness is `e₁ + e₂`, whose absolute
value is bounded by `Int.natAbs_add_le`.
-/

namespace T2Crypto.Proofs

/-- **M4**: two bounded-noise LWE samples add to a bounded-noise LWE sample with bound `B₁ + B₂`. -/
theorem m4_lwe_linear_homomorphism : M4_LWELinearHomomorphismProp := by
  intro n q B₁ B₂ s a₁ a₂ b₁ b₂ h₁ h₂
  obtain ⟨e₁, he₁, hb₁⟩ := h₁
  obtain ⟨e₂, he₂, hb₂⟩ := h₂
  refine ⟨e₁ + e₂, ?_, ?_⟩
  · calc (e₁ + e₂).natAbs ≤ e₁.natAbs + e₂.natAbs := Int.natAbs_add_le e₁ e₂
      _ ≤ B₁ + B₂ := Nat.add_le_add he₁ he₂
  · rw [hb₁, hb₂]
    unfold lweInner
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add]
    ring

end T2Crypto.Proofs
