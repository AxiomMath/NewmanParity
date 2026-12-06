module

public import NewmanParity.EtaCuspLimit
public import NewmanParity.EtaMultiplier
public import NewmanParity.LevelOneIntegral
import Mathlib.Tactic.FieldSimp

/-!
# Principal parts of the level-three `j`-maps

The regular functions `qj` and `qt` are computed in the same genuine analytic
cusp coordinate. Their first coefficients suffice to cancel both principal parts.
-/

public section

open Complex Filter ModularForm PowerSeries UpperHalfPlane
open scoped Topology ArithmeticFunction.sigma

namespace NewmanParity

/-- The classical modular invariant, normalized to have leading term `q⁻¹`. -/
@[expose] noncomputable def modularJ (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z

/-- The proposed source map in the level-three eta coordinate. -/
@[expose] noncomputable def levelThreeSourceJ (t : ℂ) : ℂ :=
  (t + 27) * (t + 243) ^ 3 / t ^ 3

/-- The proposed target map in the level-three eta coordinate. -/
@[expose] noncomputable def levelThreeTargetJ (t : ℂ) : ℂ :=
  (t + 27) * (t + 3) ^ 3 / t

private noncomputable def q (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)

private theorem q_ne_zero (z : ℍ) : q z ≠ 0 :=
  Function.Periodic.qParam_ne_zero _

private theorem q_tendsto_zero : Tendsto q atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty zero_lt_one

private theorem q_scale_three (z : ℍ) :
    q (scalePoint 3 (by decide) z) = q z ^ 3 := by
  unfold q Function.Periodic.qParam
  rw [coe_scalePoint, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private noncomputable def A (r : ℂ) : ℂ :=
  cuspFunction 1 E₄ r ^ 3 / etaProductAnalytic r ^ 24

private noncomputable def B (r : ℂ) : ℂ := etaRatioAnalytic 1 r ^ 12

private theorem etaProduct_zero : etaProductAnalytic 0 = 1 := by
  simp [etaProductAnalytic]

private theorem analyticAt_etaProduct : AnalyticAt ℂ etaProductAnalytic 0 :=
  differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))

private theorem analyticAt_E4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private theorem analyticAt_A : AnalyticAt ℂ A 0 :=
  (analyticAt_E4.fun_pow 3).fun_div (analyticAt_etaProduct.fun_pow 24)
    (by simp [etaProduct_zero])

private theorem analyticAt_B : AnalyticAt ℂ B 0 :=
  (analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 12

private theorem q_mul_modularJ (z : ℍ) : q z * modularJ z = A (q z) := by
  have hq : ‖q z‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.coe_im_pos
  have hΔ : discriminant z = q z * etaProductAnalytic (q z) ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod]
    rw [etaProductAnalytic, ← (ModularForm.multipliable_one_sub_pow hq).tprod_pow]
    rfl
  have hE : cuspFunction 1 E₄ (q z) = E₄ z := by
    unfold q
    exact SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  rw [modularJ, A, hΔ, hE, ← mul_div_assoc, mul_div_mul_left _ _ (q_ne_zero z)]

private theorem q_mul_levelThreeAnalyticT (z : ℍ) :
    q z * levelThreeAnalyticT z = B (q z) := qParam_mul_levelThreeAnalyticT z

private theorem complexTaylor_E4 :
    complexTaylor (cuspFunction 1 E₄) =
      PowerSeries.map (Int.castRingHom ℂ) E4SeriesInt := by
  rw [map_E4SeriesInt_complex]
  ext n
  rw [coeff_complexTaylor, qExpansion_coeff, div_eq_mul_inv, mul_comm]

private theorem etaProduct_coeff_one : (etaProduct ℂ).coeff 1 = -1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (1 : ℤ)
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def]] at h
  simpa [etaProduct] using h

private theorem etaProduct_coeff_two : (etaProduct ℂ).coeff 2 = -1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1 : ℤ)
  rw [show pentagonal (-1) = 2 by norm_num [pentagonal_def]] at h
  simpa [etaProduct] using h

private theorem coeff_two_pow_of_constantCoeff_one (F : PowerSeries ℂ)
    (hF : F.constantCoeff = 1) (n : ℕ) :
    (F ^ n).coeff 2 = (n : ℂ) * F.coeff 2 +
      (n : ℂ) * ((n : ℂ) - 1) / 2 * (F.coeff 1) ^ 2 := by
  induction n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_two_mul_complex, ih, coeff_one_pow, hF]
    simp only [map_pow, hF, one_pow, mul_one, one_mul, Nat.cast_succ]
    ring

private theorem A_coeffs :
    (complexTaylor A).constantCoeff = 1 ∧ (complexTaylor A).coeff 1 = 744 ∧
      (complexTaylor A).coeff 2 = 196884 := by
  let P := (complexTaylor etaProductAnalytic) ^ 24
  let Q := (complexTaylor (cuspFunction 1 E₄)) ^ 3
  have he : complexTaylor A * P = Q := by
    dsimp only [P, Q]
    rw [← complexTaylor_pow analyticAt_etaProduct, ← complexTaylor_pow analyticAt_E4,
      ← complexTaylor_mul analyticAt_A (analyticAt_etaProduct.fun_pow 24)]
    apply complexTaylor_eq_of_eventuallyEq
    filter_upwards [analyticAt_etaProduct.continuousAt.eventually_ne
      (show etaProductAnalytic 0 ≠ 0 by simp [etaProduct_zero])] with r hr
    exact div_mul_cancel₀ _ (pow_ne_zero _ hr)
  have hp0 : P.constantCoeff = 1 := by simp [P, complexTaylor_etaProductAnalytic]
  have hp1 : P.coeff 1 = -24 := by
    norm_num [P, complexTaylor_etaProductAnalytic, coeff_one_pow, etaProduct_coeff_one]
  have hE0 : (complexTaylor (cuspFunction 1 E₄)).constantCoeff = 1 := by
    rw [complexTaylor_E4, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hq0 : Q.constantCoeff = 1 := by simp [Q, hE0]
  have hq1 : Q.coeff 1 = 720 := by
    dsimp only [Q]
    rw [coeff_one_pow, hE0, complexTaylor_E4, PowerSeries.coeff_map, coeff_one_E4SeriesInt]
    norm_num
  have h0 := congrArg PowerSeries.constantCoeff he
  rw [map_mul, hp0, mul_one, hq0] at h0
  refine ⟨h0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) he
  rw [coeff_one_mul, hp0, hp1, hq1, h0] at h1
  have hA1 : (complexTaylor A).coeff 1 = 744 := by linear_combination h1
  refine ⟨hA1, ?_⟩
  have hp2 : P.coeff 2 = 252 := by
    dsimp only [P]
    rw [coeff_two_pow_of_constantCoeff_one _ (by simp [complexTaylor_etaProductAnalytic]),
      complexTaylor_etaProductAnalytic, etaProduct_coeff_one, etaProduct_coeff_two]
    norm_num
  have hE2 : (complexTaylor (cuspFunction 1 E₄)).coeff 2 = 2160 := by
    rw [complexTaylor_E4, PowerSeries.coeff_map]
    have h : E4SeriesInt.coeff 2 = 2160 := by
      norm_num [E4SeriesInt, show (σ 3 2 : ℕ) = 9 by decide +kernel]
    rw [h]
    norm_num
  have hq2 : Q.coeff 2 = 179280 := by
    dsimp only [Q]
    rw [coeff_two_pow_of_constantCoeff_one _ hE0, hE2,
      complexTaylor_E4, PowerSeries.coeff_map, coeff_one_E4SeriesInt]
    norm_num
  have h2 := congrArg (PowerSeries.coeff 2) he
  rw [coeff_two_mul_complex, hp0, hp1, hp2, hq2, h0, hA1] at h2
  linear_combination h2

/-- The `q²` coefficient of the regularized classical invariant `qj` is `196884`. -/
theorem coeff_two_regularizedModularJ :
    (complexTaylor (fun q : ℂ ↦ cuspFunction 1 E₄ q ^ 3 / etaProductAnalytic q ^ 24)).coeff 2 =
      196884 := A_coeffs.2.2

/-- The genuine width-one expansion of the classical modular invariant, including its
first positive Laurent coefficient and an analytic remainder. -/
theorem exists_modularJ_cusp_expansion_through_one :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧ ∀ᶠ z : ℍ in atImInfty,
      let r := Function.Periodic.qParam 1 (z : ℂ)
      modularJ z = r⁻¹ + 744 + 196884 * r + r ^ 2 * a r := by
  obtain ⟨a, ha, he⟩ := analyticAt_A.exists_eventuallyEq_sum_add_pow_mul 3
  have h0 : A 0 = 1 := by
    simpa [← coeff_zero_eq_constantCoeff] using A_coeffs.1
  have h1 : iteratedDeriv 1 A 0 = 744 := by
    have h := A_coeffs.2.1
    rw [coeff_complexTaylor] at h
    simpa using h
  have h2 : iteratedDeriv 2 A 0 = 393768 := by
    have h := A_coeffs.2.2
    rw [coeff_complexTaylor] at h
    norm_num [Nat.factorial] at h
    linear_combination 2 * h
  have htail : ∀ᶠ r in 𝓝 (0 : ℂ), A r = 1 + 744 * r + 196884 * r ^ 2 + r ^ 3 * a r :=
    he.mono fun r hr ↦ hr.trans (by
      simp [Finset.sum_range_succ, h0, h1, h2, Nat.factorial, smul_eq_mul]
      ring)
  refine ⟨a, ha, ?_⟩
  filter_upwards [q_tendsto_zero.eventually htail] with z hz
  change modularJ z = (q z)⁻¹ + 744 + 196884 * q z + q z ^ 2 * a (q z)
  apply mul_left_cancel₀ (q_ne_zero z)
  rw [q_mul_modularJ z, hz]
  field_simp [q_ne_zero z]

private theorem B_coeffs :
    (complexTaylor B).constantCoeff = 1 ∧ (complexTaylor B).coeff 1 = -12 ∧
      (complexTaylor B).coeff 2 = 54 := by
  have h : complexTaylor B = etaRatio ℂ ^ 12 := by
    unfold B
    rw [complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
      complexTaylor_etaRatioAnalytic 1 one_ne_zero, expand_one_apply]
  rw [h]
  have h1 (n : ℕ) : ((etaRatio ℂ) ^ n).coeff 1 = -(n : ℂ) := by
    simp [coeff_one_pow, coeff_one_etaRatio]
  refine ⟨by simp, h1 12, ?_⟩
  have hs (m n : ℕ) :
      (etaRatio ℂ ^ (m+n)).coeff 2 =
        (etaRatio ℂ ^ m).coeff 2 + (m : ℂ) * (n : ℂ) + (etaRatio ℂ ^ n).coeff 2 := by
    rw [pow_add, coeff_two_mul_complex, h1, h1]
    simp only [map_pow, constantCoeff_etaRatio, one_pow, mul_one, one_mul, neg_mul_neg]
    ring
  have h2 : (etaRatio ℂ ^ 2).coeff 2 = -1 := by
    rw [show (2 : ℕ) = 1+1 by decide, hs]
    norm_num [coeff_two_etaRatio_complex]
  have h4 : (etaRatio ℂ ^ 4).coeff 2 = 2 := by
    rw [show (4 : ℕ) = 2+2 by decide, hs, h2]
    norm_num
  have h8 : (etaRatio ℂ ^ 8).coeff 2 = 20 := by
    rw [show (8 : ℕ) = 4+4 by decide, hs, h4]
    norm_num
  rw [show (12 : ℕ) = 8+4 by decide, hs, h8, h4]
  norm_num

private theorem exists_A_tail :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℂ), A r = 1 + 744 * r + r ^ 2 * a r := by
  obtain ⟨a, ha, he⟩ := analyticAt_A.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨a, ha, he.mono fun r hr ↦ hr.trans ?_⟩
  have h0 : A 0 = 1 := by
    simpa [← coeff_zero_eq_constantCoeff] using A_coeffs.1
  have h1 : iteratedDeriv 1 A 0 = 744 := by
    have h := A_coeffs.2.1
    rw [coeff_complexTaylor] at h
    norm_num at h
    simpa using h
  simp [Finset.sum_range_succ, h0, h1, smul_eq_mul, mul_comm]

private theorem exists_B_tail :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℂ), B r = 1 - 12 * r + 54 * r ^ 2 + r ^ 3 * b r := by
  obtain ⟨b, hb, he⟩ := analyticAt_B.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨b, hb, he.mono fun r hr ↦ hr.trans ?_⟩
  have h0 : B 0 = 1 := by
    simpa [← coeff_zero_eq_constantCoeff] using B_coeffs.1
  have h1 : iteratedDeriv 1 B 0 = -12 := by
    have h := B_coeffs.2.1
    rw [coeff_complexTaylor] at h
    norm_num at h
    simpa using h
  have h2 : iteratedDeriv 2 B 0 = 108 := by
    have h := B_coeffs.2.2
    rw [coeff_complexTaylor] at h
    norm_num [Nat.factorial] at h
    linear_combination 2 * h
  simp [Finset.sum_range_succ, h0, h1, h2, Nat.factorial, smul_eq_mul]
  ring

/-- The level-three eta coordinate has expansion `q⁻¹ - 12 + 54q` up to `q²`
times an analytic function at the cusp at infinity. -/
theorem exists_levelThreeAnalyticT_cusp_expansion_through_one :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ ∀ᶠ z : ℍ in atImInfty,
      let r := Function.Periodic.qParam 1 (z : ℂ)
      levelThreeAnalyticT z = r⁻¹ - 12 + 54 * r + r ^ 2 * b r := by
  obtain ⟨b, hb, htail⟩ := exists_B_tail
  refine ⟨b, hb, ?_⟩
  filter_upwards [q_tendsto_zero.eventually htail] with z hz
  change levelThreeAnalyticT z = (q z)⁻¹ - 12 + 54 * q z + q z ^ 2 * b (q z)
  apply mul_left_cancel₀ (q_ne_zero z)
  rw [q_mul_levelThreeAnalyticT z, hz]
  field_simp [q_ne_zero z]

private theorem levelThreeAnalyticT_inv_tendsto :
    Tendsto (fun z ↦ (levelThreeAnalyticT z)⁻¹) atImInfty (𝓝 0) := by
  have hb : B 0 = 1 := by simp [B, etaRatioAnalytic, etaProduct_zero]
  have hB := analyticAt_B.continuousAt.tendsto.comp q_tendsto_zero
  rw [hb] at hB
  have h := q_tendsto_zero.div hB one_ne_zero
  simp only [zero_div, Function.comp_def] at h
  apply h.congr
  intro z
  change q z / B (q z) = _
  rw [q_mul_levelThreeAnalyticT z |>.symm, div_mul_eq_div_div,
    div_self (q_ne_zero z), one_div]

private theorem levelThreeSourceJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelThreeSourceJ t = t + 756 + 196830 * t⁻¹ +
      19131876 * (t⁻¹) ^ 2 + 387420489 * (t⁻¹) ^ 3 := by
  unfold levelThreeSourceJ
  field_simp [ht]
  ring

private theorem levelThreeTargetJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelThreeTargetJ t = t ^ 3 + 36 * t ^ 2 + 270 * t + 756 + 729 * t⁻¹ := by
  unfold levelThreeTargetJ
  field_simp [ht]
  ring

/-- The source formula has the same pole and constant term as the classical
modular invariant at the cusp at infinity. -/
theorem tendsto_modularJ_sub_levelThreeSourceJ :
    Tendsto (fun z ↦ modularJ z - levelThreeSourceJ (levelThreeAnalyticT z))
      atImInfty (𝓝 0) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_B_tail
  let R (z : ℍ) := q z * a (q z) - 54 * q z - q z ^ 2 * b (q z)
  have hR : Tendsto R atImInfty (𝓝 0) := by
    have ha' := ha.continuousAt.tendsto.comp q_tendsto_zero
    have hb' := hb.continuousAt.tendsto.comp q_tendsto_zero
    simpa only [R, Function.comp_def, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      using ((q_tendsto_zero.mul ha').sub (q_tendsto_zero.const_mul 54)).sub
        ((q_tendsto_zero.pow 2).mul hb')
  have hi := levelThreeAnalyticT_inv_tendsto
  have h := ((hR.sub (hi.const_mul 196830)).sub
    ((hi.pow 2).const_mul 19131876)).sub ((hi.pow 3).const_mul 387420489)
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [q_tendsto_zero.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ z
  have hB := q_mul_levelThreeAnalyticT z
  rw [haz] at hA
  rw [hbz] at hB
  have hcancel : modularJ z - (levelThreeAnalyticT z + 756) = R z := by
    apply mul_left_cancel₀ (q_ne_zero z)
    unfold R
    linear_combination hA - hB
  rw [levelThreeSourceJ_laurent (levelThreeAnalyticT_ne_zero z)]
  linear_combination -hcancel

private noncomputable def targetTail (r b : ℂ) : ℂ :=
  b ^ 3 * r ^ 6 + 162 * b ^ 2 * r ^ 5 + 8748 * b * r ^ 4 +
    (3 * b ^ 2 + 157464) * r ^ 3 + 162 * b * r ^ 2 + 3 * b + 216

private theorem target_principal_parts (r b : ℂ) :
    let c := 1 - 12 * r + 54 * r ^ 2 + r ^ 3 * b
    c ^ 3 + 36 * r * c ^ 2 + 270 * r ^ 2 * c = 1 + r ^ 3 * targetTail r b := by
  dsimp only [targetTail]
  ring

/-- After rescaling to the cusp at infinity, the target formula has the
same principal part as `j(3z)`. In particular the difference has a finite limit. -/
theorem exists_tendsto_modularJ_scaleThree_sub_levelThreeTargetJ :
    ∃ c : ℂ, Tendsto
      (fun z ↦ modularJ (scalePoint 3 (by decide) z) -
        levelThreeTargetJ (levelThreeAnalyticT z)) atImInfty (𝓝 c) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_B_tail
  have hq3 : Tendsto (fun z ↦ q z ^ 3) atImInfty (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using q_tendsto_zero.pow 3
  let R (r : ℂ) := 744 + r ^ 3 * a (r ^ 3) - targetTail r (b r) - 756
  have hR : ContinuousAt R 0 := by
    have ha' : ContinuousAt (fun r : ℂ ↦ a (r ^ 3)) 0 := by
      have ha₀ : ContinuousAt a ((0 : ℂ) ^ 3) := by simpa using ha.continuousAt
      exact ha₀.comp (f := fun r : ℂ ↦ r ^ 3) (by fun_prop)
    have hb' : ContinuousAt b 0 := hb.continuousAt
    have h₁ : ContinuousAt (fun r : ℂ ↦ 744 + r ^ 3 * a (r ^ 3)) 0 :=
      continuousAt_const.add ((show ContinuousAt (fun r : ℂ ↦ r ^ 3) 0 by fun_prop).mul ha')
    have h₂ : ContinuousAt (fun r : ℂ ↦ targetTail r (b r)) 0 := by
      unfold targetTail
      fun_prop
    exact (h₁.sub h₂).sub continuousAt_const
  have h := (hR.tendsto.comp q_tendsto_zero).sub
    (levelThreeAnalyticT_inv_tendsto.const_mul 729)
  simp only [mul_zero, sub_zero] at h
  refine ⟨R 0, h.congr' ?_⟩
  filter_upwards [hq3.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ (scalePoint 3 (by decide) z)
  rw [q_scale_three, haz] at hA
  have hB := q_mul_levelThreeAnalyticT z
  have hcanon := target_principal_parts (q z) (b (q z))
  dsimp only at hcanon
  rw [← hbz, ← hB] at hcanon
  have hcancel : modularJ (scalePoint 3 (by decide) z) -
      ((levelThreeAnalyticT z) ^ 3 + 36 * (levelThreeAnalyticT z) ^ 2 +
        270 * levelThreeAnalyticT z + 756) = R (q z) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (q_ne_zero z))
    unfold R
    linear_combination hA - hcanon
  rw [levelThreeTargetJ_laurent (levelThreeAnalyticT_ne_zero z)]
  dsimp only [Function.comp_apply]
  linear_combination -hcancel

end NewmanParity
