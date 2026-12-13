import T2Crypto.Spec
import T2Crypto.Subproblems
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace T2Crypto.Proofs

/-- Each of the `m` coordinates contributes at most `B ^ 2` to the squared norm. -/
theorem l2NormSq_le_mul_sq_of_isInfBounded {m B : ℕ} {x : Fin m → ℤ}
    (hx : IsInfBounded x B) : l2NormSq x ≤ m * B ^ 2 := by
  simpa only [l2NormSq, Finset.card_fin, Nat.nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i : Fin m => (x i).natAbs ^ 2) (B ^ 2)
      (fun i _ => Nat.pow_le_pow_left (hx i) 2)

/-- M5.1 follows by taking the coordinate bound to be one. -/
theorem m5_inf_one_implies_l2_sq_le_m :
    T2Crypto.Subproblems.M5_InfOneImpliesL2SqLeMProp := by
  intro m x hx
  simpa only [one_pow, mul_one] using l2NormSq_le_mul_sq_of_isInfBounded hx

/-- Apply M3 at `B = 1` and keep its nonzero lattice witness. -/
theorem M5_reduce :
    T2Crypto.M3_PigeonholeSISExistenceProp →
    T2Crypto.Subproblems.M5_InfOneImpliesL2SqLeMProp →
    T2Crypto.MainTheoremStatement := by
  intro hM3 hbound n m q A hq hcard
  obtain ⟨x, hne, hx, hmem⟩ := hM3 (B := 1) A hq hcard
  exact ⟨x, hne, hbound x hx, hmem⟩

/-- The coordinate estimate leaves only the pigeonhole premise. -/
theorem m5_of_m3 :
    T2Crypto.M3_PigeonholeSISExistenceProp → T2Crypto.MainTheoremStatement :=
  fun hM3 => M5_reduce hM3 m5_inf_one_implies_l2_sq_le_m

/-- At arbitrary box width, M3 yields an actual SIS solution for any
natural radius whose square covers the uniform coordinate bound. -/
theorem sis_of_pigeonhole_of_radius (hp : M3_PigeonholeSISExistenceProp)
    {n m q B β : ℕ} (A : Fin n → Fin m → ZMod q)
    (hq : 1 ≤ q) (hcard : q ^ n < (B + 1) ^ m) (hr : m * B ^ 2 ≤ β ^ 2) :
    ∃ x, IsSISSolution A β x := by
  obtain ⟨x, hne, hx, hmem⟩ := hp A hq hcard
  exact ⟨x, hne, (l2NormSq_le_mul_sq_of_isInfBounded hx).trans hr, hmem⟩

end T2Crypto.Proofs
