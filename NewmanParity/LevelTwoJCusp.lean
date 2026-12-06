module

public import NewmanParity.LevelThreeJCusp
import all NewmanParity.LevelThreeJCusp
import all NewmanParity.EtaTaylor
import Mathlib.Tactic.FieldSimp

/-!
# Principal parts of the actual two-isogeny coordinates

For `r = Δ(z)/Δ(2z)`, the two rational expressions have the same principal
parts at infinity as `j(z)` and `j(2z)`, respectively. This computes them
from the analytic Dedekind eta product, not from an abstract variable.
-/

public section

open Complex Filter ModularForm PowerSeries UpperHalfPlane
open scoped Topology

namespace NewmanParity

/-- The actual eta coordinate `(η(z)/η(2z))²⁴` at level two. -/
@[expose] noncomputable def levelTwoAnalyticR (z : ℍ) : ℂ :=
  discriminant z / discriminant (scalePoint 2 (by decide) z)

/-- The level-two candidate source invariant. -/
@[expose] noncomputable def levelTwoSourceJ (t : ℂ) : ℂ := (t + 256) ^ 3 / t ^ 2

/-- The level-two candidate target invariant. -/
@[expose] noncomputable def levelTwoTargetJ (t : ℂ) : ℂ := (t + 16) ^ 3 / t

theorem levelTwoAnalyticR_ne_zero (z : ℍ) : levelTwoAnalyticR z ≠ 0 :=
  div_ne_zero (discriminant_ne_zero _) (discriminant_ne_zero _)

private theorem q_scale_two (z : ℍ) : q (scalePoint 2 (by decide) z) = q z ^ 2 := by
  unfold q Function.Periodic.qParam
  rw [coe_scalePoint, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private noncomputable def regularR (w : ℂ) : ℂ :=
  etaProductAnalytic w ^ 24 / etaProductAnalytic (w ^ 2) ^ 24

private theorem regularR_zero : regularR 0 = 1 := by simp [regularR, etaProduct_zero]

private theorem analyticAt_regularR : AnalyticAt ℂ regularR 0 :=
  (analyticAt_etaProduct.fun_pow 24).fun_div
    ((analyticAt_etaProductAnalytic_pow 2 (by decide)).fun_pow 24) (by simp [etaProduct_zero])

private theorem q_mul_levelTwoAnalyticR (z : ℍ) : q z * levelTwoAnalyticR z = regularR (q z) := by
  have hΔ (w : ℍ) : discriminant w = q w * etaProductAnalytic (q w) ^ 24 := by
    have hq : ‖q w‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos w.coe_im_pos
    rw [ModularForm.discriminant_eq_q_prod, etaProductAnalytic,
      ← (ModularForm.multipliable_one_sub_pow hq).tprod_pow]
    rfl
  unfold levelTwoAnalyticR regularR
  rw [hΔ, hΔ, q_scale_two, ← mul_div_assoc, ← mul_assoc, ← pow_two, mul_div_mul_left _ _
    (pow_ne_zero _ (q_ne_zero z))]

private theorem regularR_coeff_one : (complexTaylor regularR).coeff 1 = -24 := by
  let P := etaProduct ℂ ^ 24
  let Q := ((etaProduct ℂ).expand 2 (by decide)) ^ 24
  have he : complexTaylor regularR * Q = P := by
    dsimp only [P, Q]
    rw [← complexTaylor_etaProductAnalytic_pow 2 (by decide), ← complexTaylor_etaProductAnalytic,
      ← complexTaylor_pow (analyticAt_etaProductAnalytic_pow 2 (by decide)),
      ← complexTaylor_pow analyticAt_etaProduct,
      ← complexTaylor_mul analyticAt_regularR
        ((analyticAt_etaProductAnalytic_pow 2 (by decide)).fun_pow 24)]
    apply complexTaylor_eq_of_eventuallyEq
    have hn : etaProductAnalytic ((0 : ℂ) ^ 2) ≠ 0 := by simp [etaProduct_zero]
    filter_upwards [(analyticAt_etaProductAnalytic_pow 2 (by decide)).continuousAt.eventually_ne hn]
      with w hw
    exact div_mul_cancel₀ _ (pow_ne_zero 24 hw)
  have hQ0 : Q.constantCoeff = 1 := by simp [Q]
  have hQ1 : Q.coeff 1 = 0 := by simp [Q, coeff_one_pow, coeff_expand]
  have hP1 : P.coeff 1 = -24 := by norm_num [P, coeff_one_pow, etaProduct_coeff_one]
  have h := congrArg (PowerSeries.coeff 1) he
  rwa [coeff_one_mul, hQ0, hQ1, hP1, zero_mul, mul_one, add_zero] at h

private theorem exists_regularR_tail :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), regularR w = 1 - 24 * w + w ^ 2 * b w := by
  obtain ⟨b, hb, h⟩ := analyticAt_regularR.exists_eventuallyEq_sum_add_pow_mul 2
  have h₁ : iteratedDeriv 1 regularR 0 = -24 := by
    have h' := regularR_coeff_one
    rw [coeff_complexTaylor] at h'
    norm_num at h'
    simpa using h'
  refine ⟨b, hb, h.mono fun w hw ↦ hw.trans ?_⟩
  simp [Finset.sum_range_succ, regularR_zero, h₁, smul_eq_mul, mul_comm, sub_eq_add_neg]

/-- The reciprocal of the actual eta coordinate tends to zero at infinity. -/
theorem tendsto_levelTwoAnalyticR_inv :
    Tendsto (fun z ↦ (levelTwoAnalyticR z)⁻¹) atImInfty (𝓝 0) := by
  have hR := analyticAt_regularR.continuousAt.tendsto.comp q_tendsto_zero
  rw [regularR_zero] at hR
  have h := q_tendsto_zero.div hR one_ne_zero
  rw [zero_div] at h
  refine h.congr fun z ↦ ?_
  change q z / regularR (q z) = _
  rw [← q_mul_levelTwoAnalyticR, div_mul_eq_div_div, div_self (q_ne_zero z), one_div]

private theorem levelTwoSourceJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelTwoSourceJ t = t + 768 + 196608 * t⁻¹ + 16777216 * (t⁻¹) ^ 2 := by
  unfold levelTwoSourceJ
  field_simp [ht]
  ring

private theorem levelTwoTargetJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelTwoTargetJ t = t ^ 2 + 48 * t + 768 + 4096 * t⁻¹ := by
  unfold levelTwoTargetJ
  field_simp [ht]
  ring

/-- The proposed source expression has the correct principal part and constant. -/
theorem tendsto_modularJ_sub_levelTwoSourceJ :
    Tendsto (fun z ↦ modularJ z - levelTwoSourceJ (levelTwoAnalyticR z)) atImInfty (𝓝 0) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_regularR_tail
  have hi := tendsto_levelTwoAnalyticR_inv
  let R (z : ℍ) := q z * (a (q z) - b (q z))
  have hR : Tendsto R atImInfty (𝓝 0) := by
    have ha' := ha.continuousAt.tendsto.comp q_tendsto_zero
    have hb' := hb.continuousAt.tendsto.comp q_tendsto_zero
    simpa only [R, Function.comp_apply, zero_mul] using q_tendsto_zero.mul (ha'.sub hb')
  have h := (hR.sub (hi.const_mul 196608)).sub ((hi.pow 2).const_mul 16777216)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [q_tendsto_zero.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ z
  have hB := q_mul_levelTwoAnalyticR z
  rw [haz] at hA
  rw [hbz] at hB
  have hcancel : modularJ z - (levelTwoAnalyticR z + 768) = R z := by
    apply mul_left_cancel₀ (q_ne_zero z)
    unfold R
    linear_combination hA - hB
  rw [levelTwoSourceJ_laurent (levelTwoAnalyticR_ne_zero z)]
  linear_combination -hcancel

/-- The proposed target expression has the correct principal part and the
remaining difference has a finite limit. -/
theorem exists_tendsto_modularJ_scaleTwo_sub_levelTwoTargetJ :
    ∃ c : ℂ, Tendsto (fun z ↦ modularJ (scalePoint 2 (by decide) z) -
      levelTwoTargetJ (levelTwoAnalyticR z)) atImInfty (𝓝 c) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_regularR_tail
  have hq2 : Tendsto (fun z ↦ q z ^ 2) atImInfty (𝓝 0) := by
    simpa using q_tendsto_zero.pow 2
  let R (w : ℂ) := 552 + w ^ 2 * a (w ^ 2) - 2 * b w - w ^ 2 * b w ^ 2
  have hR : ContinuousAt R 0 := by
    have ha' : ContinuousAt (fun r : ℂ ↦ a (r ^ 2)) 0 := by
      have ha₀ : ContinuousAt a ((0 : ℂ) ^ 2) := by simpa using ha.continuousAt
      exact ha₀.comp (f := fun r : ℂ ↦ r ^ 2) (by fun_prop)
    have hb' := hb.continuousAt
    unfold R
    have hw : ContinuousAt (fun w : ℂ ↦ w ^ 2) 0 := by fun_prop
    exact ((continuousAt_const.add (hw.mul ha')).sub (continuousAt_const.mul hb')).sub
      (hw.mul (hb'.pow 2))
  have h := (hR.tendsto.comp q_tendsto_zero).sub (tendsto_levelTwoAnalyticR_inv.const_mul 4096)
  simp only [mul_zero, sub_zero] at h
  refine ⟨R 0, h.congr' ?_⟩
  filter_upwards [hq2.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ (scalePoint 2 (by decide) z)
  rw [q_scale_two, haz] at hA
  have hB := q_mul_levelTwoAnalyticR z
  rw [hbz] at hB
  have he : (q z * levelTwoAnalyticR z) ^ 2 + 48 * q z * (q z * levelTwoAnalyticR z) =
      1 + q z ^ 2 * (2 * b (q z) - 576 + q z ^ 2 * b (q z) ^ 2) := by
    rw [hB]
    ring
  have hcancel : modularJ (scalePoint 2 (by decide) z) -
      ((levelTwoAnalyticR z) ^ 2 + 48 * levelTwoAnalyticR z + 768) = R (q z) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (q_ne_zero z))
    unfold R
    linear_combination hA - he
  rw [levelTwoTargetJ_laurent (levelTwoAnalyticR_ne_zero z)]
  dsimp only [Function.comp_apply]
  linear_combination -hcancel

end NewmanParity
