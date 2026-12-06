module

public import NewmanParity.LevelSixWeightFourPartialFractions
import all NewmanParity.LevelSixDiagonalCuspExpansion
import all NewmanParity.LevelSixDiagonalFormTrace
import all NewmanParity.LevelSixWeightFourRational
import Mathlib.Tactic.FieldSimp

/-!
# The geometric cusp coefficients of the weighted differential

The constant and linear coefficients are the sum of the principal
coefficients and their first Hauptmodul moment. These coefficients are
proved for the actual normalized differential, not a formal Laurent model.
-/

public section

open Complex Filter Function.Periodic Matrix Set Topology UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private noncomputable def qDerivScale : ℂ := 2 * Real.pi * I

private theorem qDerivScale_ne_zero : qDerivScale ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

private theorem hasDerivAt_cuspQ_extended (w : ℂ) :
    HasDerivAt (qParam 1) (qParam 1 w * qDerivScale) w := by
  have h := ((hasDerivAt_id w).const_mul qDerivScale).cexp
  have hf : qParam 1 = fun x ↦ cexp (qDerivScale * x) := by
    funext x
    simp [qParam, qDerivScale, mul_assoc]
  rw [hf]
  simpa [mul_comm] using h

private theorem regularAnalyticJ_zero : levelSixRegularAnalyticJ 0 = 1 := by
  obtain ⟨H, _, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  simpa using he.eq_of_nhds

private theorem deriv_regularAnalyticJ_zero : deriv levelSixRegularAnalyticJ 0 = 0 := by
  obtain ⟨H, hH, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  have h := (((hasDerivAt_id (0 : ℂ)).pow 2).mul hH.differentiableAt.hasDerivAt).const_add 1
  simpa [zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.deriv_eq.trans h.deriv

private noncomputable def regularPrincipalFraction (c t : ℂ) : ℂ :=
  (levelSixRegularAnalyticJ t - t * deriv levelSixRegularAnalyticJ t) /
    (levelSixRegularAnalyticJ t - c * t)

private theorem hasDerivAt_regularPrincipalFraction (c : ℂ) :
    HasDerivAt (regularPrincipalFraction c) c 0 := by
  have hd := analyticAt_levelSixRegularAnalyticJ.differentiableAt.hasDerivAt
  have hdd := analyticAt_levelSixRegularAnalyticJ.deriv.differentiableAt.hasDerivAt
  have hn := hd.sub ((hasDerivAt_id (0 : ℂ)).mul hdd)
  have he := hd.sub ((hasDerivAt_id (0 : ℂ)).const_mul c)
  have hh := hn.div he (by simp [regularAnalyticJ_zero] : levelSixRegularAnalyticJ 0 - c * 0 ≠ 0)
  change HasDerivAt (regularPrincipalFraction c) _ 0 at hh
  simpa [regularAnalyticJ_zero, deriv_regularAnalyticJ_zero] using hh

private theorem eventually_eq_regularPrincipalFraction (c : ℂ) :
    (fun z : ℍ ↦ -(deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) / qDerivScale) /
        (levelSixAnalyticJ z - c)) =ᶠ[atImInfty]
      fun z ↦ regularPrincipalFraction c (cuspQ z) := by
  have ha := analyticAt_levelSixRegularAnalyticJ.eventually_analyticAt
  filter_upwards [cuspQ_tendsto.eventually ha] with z hz
  let q := qParam 1
  have hq := hasDerivAt_cuspQ_extended (z : ℂ)
  have hq₀ : q (z : ℂ) ≠ 0 := qParam_ne_zero _
  have hcomp := hz.differentiableAt.hasDerivAt.comp (z : ℂ) hq
  have hdiv := hcomp.div hq hq₀
  have he : levelSixAnalyticJ ∘ ofComplex =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ levelSixRegularAnalyticJ (q w) / q w := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    have h := qParam_mul_levelSixAnalyticJ (⟨w, hw⟩ : ℍ)
    change q w * levelSixAnalyticJ (⟨w, hw⟩ : ℍ) = levelSixRegularAnalyticJ (q w) at h
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hw, eq_div_iff (qParam_ne_zero _), mul_comm]
    exact h
  have hd := he.deriv_eq.trans hdiv.deriv
  change deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) =
    (deriv levelSixRegularAnalyticJ (q z) * (q z * qDerivScale) * q z -
      levelSixRegularAnalyticJ (q z) * (q z * qDerivScale)) / q z ^ 2 at hd
  have hJ := qParam_mul_levelSixAnalyticJ z
  change q z * levelSixAnalyticJ z = levelSixRegularAnalyticJ (q z) at hJ
  have hreg : levelSixRegularAnalyticJ (q z) - c * q z = q z * (levelSixAnalyticJ z - c) := by
    rw [← hJ]
    ring
  change -(deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) / qDerivScale) /
    (levelSixAnalyticJ z - c) =
      (levelSixRegularAnalyticJ (q z) - q z * deriv levelSixRegularAnalyticJ (q z)) /
        (levelSixRegularAnalyticJ (q z) - c * q z)
  by_cases hzc : levelSixAnalyticJ z - c = 0
  · simp [hreg, hzc]
  rw [hd, hreg]
  field_simp [hq₀, hzc, qDerivScale_ne_zero]
  ring

private theorem cuspJet_deriv_div (c : ℂ) :
    CuspJet (fun z : ℍ ↦ -(deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) / qDerivScale) /
        (levelSixAnalyticJ z - c)) 1 c := by
  have h := (hasDerivAt_regularPrincipalFraction c).tendsto_slope
  have hq : Tendsto cuspQ atImInfty (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨cuspQ_tendsto, .of_forall cuspQ_ne_zero⟩
  apply (h.comp hq).congr'
  filter_upwards [eventually_eq_regularPrincipalFraction c] with z hz
  change slope (regularPrincipalFraction c) 0 (cuspQ z) = _
  rw [slope_def_field, sub_zero, show regularPrincipalFraction c 0 = 1 by
      simp [regularPrincipalFraction, regularAnalyticJ_zero], ← hz]

/-- The ordinary-width normalized determinant differential. The sign is
chosen so that the derivative of the simple polar term contributes `q⁻¹`. -/
noncomputable def levelSixNormalizedWeightFourDifferential {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  -(levelSixDeterminantWeightFourDifferential hn (z : ℂ) / qDerivScale)

/-- The first two width-one cusp coefficients are exactly the fixed-form
principal sum and its first moment. -/
theorem tendsto_levelSixWeightFourTraceJet {n : ℕ} (hn : 0 < n) (repr : ℂ → ℍ)
    (hrepr : ∀ x ∈ levelSixDiagonalFormSupport hn, levelSixAnalyticJ (repr x) = x) :
    Tendsto (fun z : ℍ ↦ (levelSixNormalizedWeightFourDifferential hn z -
        ∑ x ∈ (finite_levelSixDiagonalFormSupport hn).toFinset,
          levelSixDeterminantWeightFourPrincipalCoeff hn (repr x)) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (∑ x ∈ (finite_levelSixDiagonalFormSupport hn).toFinset,
        levelSixDeterminantWeightFourPrincipalCoeff hn (repr x) * x)) := by
  classical
  let S := (finite_levelSixDiagonalFormSupport hn).toFinset
  let a (x : ℂ) := levelSixDeterminantWeightFourPrincipalCoeff hn (repr x)
  let B (x : ℂ) (z : ℍ) := -(deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) / qDerivScale) /
    (levelSixAnalyticJ z - x)
  have hs : CuspJet (fun z ↦ ∑ x ∈ S, a x * B x z)
      (∑ x ∈ S, a x) (∑ x ∈ S, a x * x) := by
    apply CuspJet.sum
    intro x _
    simpa only [mul_one, zero_mul, zero_add] using
      (CuspJet.const (a x)).fun_mul (cuspJet_deriv_div x)
  obtain ⟨P, _, hP⟩ := exists_levelSixDeterminantDiagonalPolynomial hn
  have hP₀ := levelSixDeterminantDiagonalProduct_polynomial_ne_zero hn P hP
  have hJ : Tendsto (fun z : ℍ ↦ ‖levelSixAnalyticJ z‖) atImInfty atTop := by
    simpa only [one_smul] using tendsto_norm_levelSixAnalyticJ_cusp (1 : SL(2, ℤ))
  obtain ⟨R, hR⟩ := P.roots.toFinset.finite_toSet.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  have hreg : ∀ᶠ z in atImInfty, levelSixDeterminantDiagonalProduct hn z ≠ 0 := by
    filter_upwards [hJ.eventually_ge_atTop (R + 1)] with z hz hd
    have hzero := (hP z).trans hd
    have hbound : ‖levelSixAnalyticJ z‖ ≤ R := hR _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₀).mpr hzero))
    linarith
  apply hs.congr'
  filter_upwards [hreg] with z hz
  congr 2
  rw [levelSixNormalizedWeightFourDifferential,
    levelSixDeterminantWeightFourDifferential_eq_deriv_mul_quotient,
    levelSixDeterminantWeightFourQuotient_eq_partialFractions hn repr hrepr z hz]
  let g := deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ)
  let R := ∑ x ∈ S, a x / (levelSixAnalyticJ z - x)
  change (∑ x ∈ S, a x * B x z) = -(g * R / qDerivScale)
  have he : -(g * R / qDerivScale) = -(g / qDerivScale) * R := by ring
  rw [he]
  unfold R
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold B a
  ring

end NewmanParity
