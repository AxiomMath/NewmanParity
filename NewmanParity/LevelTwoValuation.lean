import NewmanParity.CMResidueField
import NewmanParity.LevelTwoJ

/-!
# Valuative estimates for the level-two correspondence

The estimates use the ordered value group of the common place at two, not a
normalization of it or an assumption that it is Archimedean. Along a cyclic
2-power quotient the value decreases strictly except at the two endpoints.
On the unit branch, the source map preserves the value of a difference and
the target map strictly contracts differences with equal residue.
-/

open UpperHalfPlane

namespace NewmanParity

local notation "v₂" => complexTwoValuationSubring.valuation

private theorem complexTwoValuation_le_one_of_integral {x : ℂ} (hx : IsIntegral ℤ x) :
    v₂ x ≤ 1 :=
  (ValuationRing.integers complexTwoValuationSubring ℂ).isIntegral_iff_v_le_one.mp
    (hx.tower_top (A := complexTwoValuationSubring))

private theorem val16_lt_one : v₂ (16 : ℂ) < 1 := by
  rw [show (16 : ℂ) = 2 ^ 4 by norm_num, map_pow]
  exact pow_lt_one₀ zero_le complexTwoValuation_lt_one (by decide)

private theorem val48_lt_one : v₂ (48 : ℂ) < 1 := by
  rw [show (48 : ℂ) = 16 * 3 by norm_num, map_mul]
  have h3 : v₂ (3 : ℂ) ≤ 1 :=
    complexTwoValuation_le_one_of_integral (isIntegral_algebraMap (R := ℤ) (x := 3))
  exact (mul_le_mul_of_nonneg_left h3 (zero_le : 0 ≤ v₂ (16 : ℂ))).trans_lt
    (by simpa using val16_lt_one)

private theorem val256_lt_one : v₂ (256 : ℂ) < 1 := by
  rw [show (256 : ℂ) = 2 ^ 8 by norm_num, map_pow]
  exact pow_lt_one₀ zero_le complexTwoValuation_lt_one (by decide)

private theorem val4096_lt_val256 : v₂ (4096 : ℂ) < v₂ (256 : ℂ) := by
  rw [show (4096 : ℂ) = 16 * 256 by norm_num, map_mul]
  simpa using mul_lt_mul_of_pos_right val16_lt_one ((v₂).pos_iff.mpr (by norm_num))

private theorem val4096_lt_one : v₂ (4096 : ℂ) < 1 :=
  val4096_lt_val256.trans val256_lt_one

private theorem val_levelTwoSourceJ_of_one_lt {r : ℂ} (h : 1 < v₂ r) :
    v₂ (levelTwoSourceJ r) = v₂ r := by
  have ha : v₂ (r + 256) = v₂ r := (v₂).map_add_eq_of_lt_left (val256_lt_one.trans h)
  unfold levelTwoSourceJ
  rw [(v₂).map_div, map_pow, map_pow, ha, pow_succ, mul_div_cancel_left₀]
  exact pow_ne_zero _ (ne_of_gt (zero_lt_one.trans h))

/-- Integral source and target invariants bound the eta coordinate between
`v(4096)` and `1` at the chosen place at two. -/
theorem levelTwoAnalyticR_valuation_bounds (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z)) (h₂ : IsIntegral ℤ (modularJ (scalePoint 2 (by decide) z))) :
    v₂ (4096 : ℂ) ≤ v₂ (levelTwoAnalyticR z) ∧ v₂ (levelTwoAnalyticR z) ≤ 1 := by
  have aux (w : ℍ) (hi : IsIntegral ℤ (modularJ w)) : v₂ (levelTwoAnalyticR w) ≤ 1 := by
    by_contra! h
    have he := complexTwoValuation_le_one_of_integral hi
    rw [modularJ_eq_levelTwoSourceJ, val_levelTwoSourceJ_of_one_lt h] at he
    exact h.not_ge he
  refine ⟨?_, aux z h₁⟩
  have hi : IsIntegral ℤ (modularJ (levelTwoFricke z)) := by
    rw [levelTwoFricke, modularJ_smul]
    exact h₂
  have he := aux (levelTwoFricke z) hi
  rw [levelTwoAnalyticR_fricke, (v₂).map_div, div_le_one₀ ((v₂).pos_iff.mpr
    (levelTwoAnalyticR_ne_zero _))] at he
  exact he

/-- At either ordinary endpoint of the level-two coordinate the source `j`
has unit valuation. -/
theorem levelTwoSourceJ_valuation_eq_one_of_endpoint {r : ℂ}
    (hr : v₂ r = 1 ∨ v₂ r = v₂ (4096 : ℂ)) : v₂ (levelTwoSourceJ r) = 1 := by
  unfold levelTwoSourceJ
  rw [(v₂).map_div, map_pow, map_pow]
  rcases hr with h | h
  · rw [(v₂).map_add_eq_of_lt_left (val256_lt_one.trans_le h.ge), h, one_pow, one_pow, div_one]
  · rw [(v₂).map_add_eq_of_lt_right (h.trans_lt val4096_lt_val256), h,
      ← map_pow, ← map_pow, show (256 : ℂ) ^ 3 = 4096 ^ 2 by norm_num,
      div_self (((v₂).pos_iff.mpr (by norm_num)).ne')]

private theorem val_levelTwoQuadraticCoeff_lt {r : ℂ} (hr : v₂ r < 1) (hr0 : r ≠ 0) :
    v₂ (r ^ 2 + 48 * r) < v₂ r := by
  have hpos : 0 < v₂ r := (v₂).pos_iff.mpr hr0
  apply (v₂).map_add_lt
  · rw [map_pow, pow_two]
    simpa using mul_lt_mul_of_pos_right hr hpos
  · rw [map_mul]
    simpa using mul_lt_mul_of_pos_right val48_lt_one hpos

/-- A nondual consecutive step decreases the value strictly at every
interior value of `r`. -/
theorem levelTwoQuadratic_valuation_lt {r s : ℂ} (hs : s ≠ 0)
    (hmin : v₂ (4096 : ℂ) < v₂ r) (hmax : v₂ r < 1)
    (he : s ^ 2 = (r ^ 2 + 48 * r) * s + 4096 * r) : v₂ s < v₂ r := by
  by_contra! h
  have hr0 : 0 < v₂ r := ((v₂).pos_iff.mpr (by norm_num : (4096 : ℂ) ≠ 0)).trans hmin
  have hs0 := (v₂).pos_iff.mpr hs
  have h₁ : v₂ ((r ^ 2 + 48 * r) * s) < v₂ s ^ 2 := by
    rw [map_mul, pow_two (v₂ s)]
    exact mul_lt_mul_of_pos_right ((val_levelTwoQuadraticCoeff_lt hmax
      ((v₂).pos_iff.mp hr0)).trans_le h) hs0
  have h₂ : v₂ (4096 * r) < v₂ s ^ 2 := by
    rw [map_mul]
    exact (mul_lt_mul_of_pos_right hmin hr0).trans_le (by
      rw [← pow_two]; exact pow_le_pow_left₀ zero_le h _)
  have hlt := (v₂).map_add_lt h₁ h₂
  rw [← he, map_pow] at hlt
  exact hlt.false

/-- At the lower endpoint a nondual step cannot increase the value. -/
theorem levelTwoQuadratic_valuation_le_at_lower {r s : ℂ}
    (hmin : v₂ r = v₂ (4096 : ℂ))
    (he : s ^ 2 = (r ^ 2 + 48 * r) * s + 4096 * r) : v₂ s ≤ v₂ r := by
  by_contra! h
  have hr0 : 0 < v₂ r := hmin ▸ (v₂).pos_iff.mpr (by norm_num)
  have hs0 := hr0.trans h
  have h₁ : v₂ ((r ^ 2 + 48 * r) * s) < v₂ s ^ 2 := by
    rw [map_mul, pow_two (v₂ s)]
    have hr' : v₂ r < 1 := hmin.trans_lt val4096_lt_one
    exact mul_lt_mul_of_pos_right ((val_levelTwoQuadraticCoeff_lt hr'
      ((v₂).pos_iff.mp hr0)).trans h) hs0
  have h₂ : v₂ (4096 * r) < v₂ s ^ 2 := by
    rw [map_mul, ← hmin, ← pow_two]
    exact pow_lt_pow_left₀ h zero_le (by decide)
  have hlt := (v₂).map_add_lt h₁ h₂
  rw [← he, map_pow] at hlt
  exact hlt.false

/-- With both coordinates in the integral interval, a nondual step weakly
decreases the value; interior values give a strict decrease. -/
theorem levelTwoQuadratic_valuation_le {r s : ℂ} (hs : s ≠ 0)
    (hr : v₂ (4096 : ℂ) ≤ v₂ r) (hs' : v₂ s ≤ 1)
    (he : s ^ 2 = (r ^ 2 + 48 * r) * s + 4096 * r) : v₂ s ≤ v₂ r := by
  rcases le_or_gt 1 (v₂ r) with ht | ht
  · exact hs'.trans ht
  rcases hr.eq_or_lt with hm | hm
  · exact levelTwoQuadratic_valuation_le_at_lower hm.symm he
  · exact (levelTwoQuadratic_valuation_lt hs hm ht he).le

private theorem levelTwoSourceJ_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    levelTwoSourceJ a - levelTwoSourceJ b = (a - b) *
      (1 - 3 * 256 ^ 2 / (a * b) - 256 ^ 3 * (a + b) / (a ^ 2 * b ^ 2)) := by
  unfold levelTwoSourceJ
  field_simp [ha, hb]
  ring

private theorem levelTwoTargetJ_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    levelTwoTargetJ a - levelTwoTargetJ b = (a - b) * (a + b + 48 - 4096 / (a * b)) := by
  unfold levelTwoTargetJ
  field_simp [ha, hb]
  ring

/-- The actual source map is isometric for differences of unit coordinates. -/
theorem levelTwoSourceJ_sub_valuation {a b : ℂ} (ha : v₂ a = 1) (hb : v₂ b = 1) :
    v₂ (levelTwoSourceJ a - levelTwoSourceJ b) = v₂ (a - b) := by
  have ha₀ : a ≠ 0 := (v₂).pos_iff.mp (ha ▸ zero_lt_one)
  have hb₀ : b ≠ 0 := (v₂).pos_iff.mp (hb ▸ zero_lt_one)
  have h₃ : v₂ (3 : ℂ) ≤ 1 :=
    complexTwoValuation_le_one_of_integral (isIntegral_algebraMap (R := ℤ) (x := 3))
  have hsum : v₂ (a + b) ≤ 1 := (v₂).map_add_le ha.le hb.le
  have h₁ : v₂ (3 * 256 ^ 2 / (a * b)) < 1 := by
    rw [(v₂).map_div, map_mul, map_mul, map_pow, ha, hb, mul_one, div_one]
    exact (mul_le_mul_of_nonneg_right h₃ (zero_le : 0 ≤ v₂ (256 : ℂ) ^ 2)).trans_lt (by
      simpa only [one_mul] using pow_lt_one₀ zero_le val256_lt_one (by decide : 2 ≠ 0))
  have h₂ : v₂ (256 ^ 3 * (a + b) / (a ^ 2 * b ^ 2)) < 1 := by
    rw [(v₂).map_div, map_mul, map_mul, map_pow, map_pow, map_pow, ha, hb,
      one_pow, mul_one, div_one]
    exact (mul_le_mul_of_nonneg_left hsum (zero_le : 0 ≤ v₂ (256 : ℂ) ^ 3)).trans_lt (by
      simpa only [mul_one] using pow_lt_one₀ zero_le val256_lt_one (by decide : 3 ≠ 0))
  have hC₁ : v₂ (1 - 3 * 256 ^ 2 / (a * b)) = 1 := by
    rw [sub_eq_add_neg, (v₂).map_add_eq_of_lt_left, map_one]
    simpa only [Valuation.map_neg, map_one] using h₁
  have hC₂ : v₂ (1 - 3 * 256 ^ 2 / (a * b) - 256 ^ 3 * (a + b) / (a ^ 2 * b ^ 2)) = 1 := by
    rw [sub_eq_add_neg, (v₂).map_add_eq_of_lt_left, hC₁]
    simpa only [Valuation.map_neg, hC₁] using h₂
  rw [levelTwoSourceJ_sub ha₀ hb₀, map_mul, hC₂, mul_one]

/-- A nonzero difference of unit coordinates with equal residue contracts
strictly after the target map. -/
theorem levelTwoTargetJ_sub_valuation_lt {a b : ℂ} (ha : v₂ a = 1) (hb : v₂ b = 1)
    (hn : a ≠ b) (he : v₂ (a - b) < 1) :
    v₂ (levelTwoTargetJ a - levelTwoTargetJ b) < v₂ (a - b) := by
  have ha₀ : a ≠ 0 := (v₂).pos_iff.mp (ha ▸ zero_lt_one)
  have hb₀ : b ≠ 0 := (v₂).pos_iff.mp (hb ▸ zero_lt_one)
  have hsum : v₂ (a + b) < 1 := by
    rw [show a + b = (a - b) + 2 * b by ring]
    exact (v₂).map_add_lt he (by simpa only [map_mul, hb, mul_one] using complexTwoValuation_lt_one)
  have hrec : v₂ ((4096 : ℂ) / (a * b)) < 1 := by
    simpa only [(v₂).map_div, map_mul, ha, hb, mul_one, div_one] using val4096_lt_one
  have hc : v₂ (a + b + 48 - 4096 / (a * b)) < 1 := by
    rw [sub_eq_add_neg]
    exact (v₂).map_add_lt ((v₂).map_add_lt hsum val48_lt_one)
      (by simpa only [Valuation.map_neg] using hrec)
  rw [levelTwoTargetJ_sub ha₀ hb₀, map_mul]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hc ((v₂).pos_iff.mpr (sub_ne_zero.mpr hn))

end NewmanParity
