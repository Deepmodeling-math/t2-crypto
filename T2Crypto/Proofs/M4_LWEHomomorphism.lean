import T2Crypto.Spec
import Mathlib.Tactic.Ring

/-!
# T2Crypto.Proofs.M4_LWEHomomorphism — LWE Additive Homomorphism (0 `sorry`)

Milestone **M4**: adding two bounded-noise LWE samples for the same secret `s` yields a valid
LWE sample with the combined noise bound `B₁ + B₂` (the noise of `e₁ + e₂` is at most
`|e₁| + |e₂| ≤ B₁ + B₂`).

Target: `T2Crypto.M4_LWELinearHomomorphismProp`.
-/

namespace T2Crypto.Proofs

open T2Crypto

/-- **M4**: `IsLWESample` is additively homomorphic in the samples, with the noise bound
adding: from `(a₁, b₁) = (a₁, ⟨a₁, s⟩ + e₁)` and `(a₂, b₂) = (a₂, ⟨a₂, s⟩ + e₂)` with
`|e₁| ≤ B₁`, `|e₂| ≤ B₂` we get `(a₁ + a₂, b₁ + b₂) = (a₁ + a₂, ⟨a₁ + a₂, s⟩ + (e₁ + e₂))`
with `|e₁ + e₂| ≤ B₁ + B₂`. -/
theorem m4_lwe_linear_homomorphism : M4_LWELinearHomomorphismProp := by
  intro n q B₁ B₂ s a₁ a₂ b₁ b₂ h₁ h₂
  obtain ⟨e₁, he₁, hb₁⟩ := h₁
  obtain ⟨e₂, he₂, hb₂⟩ := h₂
  refine ⟨e₁ + e₂, ?_, ?_⟩
  · exact le_trans (Int.natAbs_add_le e₁ e₂) (Nat.add_le_add he₁ he₂)
  · rw [hb₁, hb₂]
    simp only [lweInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, Int.cast_add]
    ring

/-- Alias of `m4_lwe_linear_homomorphism` registered in `roadmap.json`. -/
theorem m4 : M4_LWELinearHomomorphismProp := m4_lwe_linear_homomorphism

end T2Crypto.Proofs
