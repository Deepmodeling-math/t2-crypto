import T2Crypto.Spec

/-!
# T2Crypto.Proofs.Warmup — Verified Calibration Lemmas (0 `sorry`)

Initial verified lemmas confirming `lake build T2Crypto` and the CI axiom whitelist end-to-end.
-/

namespace T2Crypto.Proofs

/-- The `ℓ₁` norm of the zero vector is `0`. -/
theorem l1Norm_zero {m : ℕ} : l1Norm (0 : Fin m → ℤ) = 0 := by
  unfold l1Norm
  simp

/-- The squared `ℓ₂` norm of the zero vector is `0`. -/
theorem l2NormSq_zero {m : ℕ} : l2NormSq (0 : Fin m → ℤ) = 0 := by
  unfold l2NormSq
  simp

/-- The zero vector belongs to every `q`-ary orthogonal lattice `Λ_q^⊥(A)`. -/
theorem zero_mem_qaryLattice {n m q : ℕ} (A : Fin n → Fin m → ZMod q) :
    IsQaryLatticeMem A 0 := by
  unfold IsQaryLatticeMem matVecMod
  funext i
  simp

/-- Any SIS solution with norm bound `β₁` remains valid for any larger bound `β₂ ≥ β₁`. -/
theorem sis_monotone_bound {n m q : ℕ} (A : Fin n → Fin m → ZMod q)
    {β₁ β₂ : ℕ} (hβ : β₁ ≤ β₂) {x : Fin m → ℤ} (hx : IsSISSolution A β₁ x) :
    IsSISSolution A β₂ x :=
  ⟨hx.1, Nat.le_trans hx.2.1 (Nat.pow_le_pow_left hβ 2), hx.2.2⟩

/-- A noiseless sample `(a, ⟨a, s⟩)` is a valid LWE sample for every noise bound `B`. -/
theorem lwe_noise_free_is_sample {n q : ℕ} (s a : Fin n → ZMod q) (B : ℕ) :
    IsLWESample s B a (lweInner a s) :=
  ⟨0, Nat.zero_le B, by simp⟩

end T2Crypto.Proofs
