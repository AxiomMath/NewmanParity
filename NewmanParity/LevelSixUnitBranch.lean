import NewmanParity.LevelThreeJIntegral
import NewmanParity.LevelTwoValuation

/-!
# The degree-three quotient preserves the level-two valuation

A level-three eta coordinate with integral source invariant has unit
valuation at two. Comparing the four actual eta products at `z`, `2z`,
`3z` and `6z` propagates the level-two value across the cyclic-three
quotient, including when that quotient is not yet known to be CM.
-/

open UpperHalfPlane ModularForm

namespace NewmanParity

local notation "v₂" => complexTwoValuationSubring.valuation

private theorem val_le_one_of_algInteger {z : ℂ} (hz : IsIntegral ℤ z) : v₂ z ≤ 1 :=
  (ValuationRing.integers complexTwoValuationSubring ℂ).isIntegral_iff_v_le_one.mp
    (hz.tower_top (A := complexTwoValuationSubring))

/-- An odd rational integer has unit valuation at the chosen place. -/
theorem complexTwoValuation_natCast_eq_one_of_odd (n : ℕ) (hn : n % 2 = 1) :
    v₂ (n : ℂ) = 1 := by
  let a : integralClosure ℤ ℂ := n
  have hval : (a : ℂ) = n := map_natCast (integralClosure ℤ ℂ).val n
  rw [← hval, ← complexTwoResidueMap_ne_zero_iff a, show a = (n : integralClosure ℤ ℂ) by rfl,
    map_natCast]
  have he : (n : ComplexTwoResidue) = 1 := by
    nth_rw 1 [show n = 2 * (n / 2) + 1 by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      CharP.ofNat_eq_zero ComplexTwoResidue 2, zero_mul, zero_add]
  rw [he]
  exact one_ne_zero

/-- The actual cyclic-three eta coordinate is a unit at two whenever its
source invariant is an algebraic integer. -/
theorem levelThreeAnalyticT_valuation_eq_one_of_isIntegral_source {z : ℍ}
    (hj : IsIntegral ℤ (modularJ z)) : v₂ (levelThreeAnalyticT z) = 1 := by
  let t := levelThreeAnalyticT z
  have ht := val_le_one_of_algInteger (isIntegral_levelThreeAnalyticT hj)
  have hival := val_le_one_of_algInteger hj
  apply le_antisymm ht
  by_contra! h
  change v₂ t < 1 at h
  have h27 : v₂ (27 : ℂ) = 1 := complexTwoValuation_natCast_eq_one_of_odd 27 (by decide)
  have h243 : v₂ (243 : ℂ) = 1 := complexTwoValuation_natCast_eq_one_of_odd 243 (by decide)
  have h₁ : v₂ (t + 27) = 1 :=
    ((v₂).map_add_eq_of_lt_right (h.trans_le h27.ge)).trans h27
  have h₂ : v₂ (t + 243) = 1 :=
    ((v₂).map_add_eq_of_lt_right (h.trans_le h243.ge)).trans h243
  have he := modularJ_eq_levelThreeSourceJ z
  change modularJ z = (t + 27) * (t + 243) ^ 3 / t ^ 3 at he
  have hp := congrArg (fun x : ℂ ↦ v₂ x)
    ((eq_div_iff (pow_ne_zero 3 (levelThreeAnalyticT_ne_zero z))).mp he)
  rw [map_mul, map_pow, map_mul, map_pow, h₁, h₂, one_pow, mul_one] at hp
  have htt : v₂ t ^ 3 < 1 := pow_lt_one₀ zero_le h (by decide)
  have hlt := (mul_le_mul_of_nonneg_right hival (zero_le : 0 ≤ v₂ t ^ 3)).trans_lt
    (by simpa only [one_mul] using htt)
  exact (ne_of_lt hlt) hp

private theorem levelTwoAnalyticR_multiply_eta_square (z : ℍ) :
    levelTwoAnalyticR (scalePoint 3 (by decide) z) * levelThreeAnalyticT z ^ 2 =
      levelTwoAnalyticR z * levelThreeAnalyticT (scalePoint 2 (by decide) z) ^ 2 := by
  have h₂ : eta ((z : ℂ) * 2) ≠ 0 := by
    apply eta_ne_zero
    simpa [Complex.mul_im] using (mul_pos z.im_pos (show (0 : ℝ) < 2 by norm_num))
  have h₃ : eta ((z : ℂ) * 3) ≠ 0 := by
    apply eta_ne_zero
    simpa [Complex.mul_im] using (mul_pos z.im_pos (show (0 : ℝ) < 3 by norm_num))
  have h₆ : eta ((z : ℂ) * 6) ≠ 0 := by
    apply eta_ne_zero
    simpa [Complex.mul_im] using (mul_pos z.im_pos (show (0 : ℝ) < 6 by norm_num))
  rw [levelThreeAnalyticT_scalePoint_two]
  simp only [levelTwoAnalyticR, levelThreeAnalyticT, discriminant, coe_scalePoint, Nat.cast_ofNat,
    ← mul_assoc, show (2 : ℂ) * 3 = 6 by norm_num, div_pow, ← pow_mul,
    show (12 * 2 : ℕ) = 24 by decide]
  rw [mul_comm (2 : ℂ) ↑z, mul_comm (3 : ℂ) ↑z, mul_comm (6 : ℂ) ↑z]
  field_simp [h₂, h₃, h₆]

/-- A genuine cyclic-three quotient preserves the value of the level-two
coordinate if both source invariants in the degree-two step are integral. -/
theorem levelTwoAnalyticR_valuation_scaleThree (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z)) (h₂ : IsIntegral ℤ (modularJ (scalePoint 2 (by decide) z))) :
    v₂ (levelTwoAnalyticR (scalePoint 3 (by decide) z)) = v₂ (levelTwoAnalyticR z) := by
  have he := congrArg (fun x : ℂ ↦ v₂ x) (levelTwoAnalyticR_multiply_eta_square z)
  simpa only [map_mul, map_pow,
    levelThreeAnalyticT_valuation_eq_one_of_isIntegral_source h₁,
    levelThreeAnalyticT_valuation_eq_one_of_isIntegral_source h₂, one_pow, mul_one] using he

end NewmanParity
