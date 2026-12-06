module

public import NewmanParity.EtaTaylor
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cancellation of the cusp poles of the eta coordinates

At infinity, the difference of the trace of the two level-three coordinates
and `U² + 9U` tends to zero. Clearing `q²` reduces this to three Taylor
coefficients, computed from the Euler product.
-/

public section

open UpperHalfPlane PowerSeries Filter Topology

namespace NewmanParity

/-- The degree-two coefficient of a product is the convolution of the first three coefficients. -/
theorem coeff_two_mul_complex (f g : PowerSeries ℂ) :
    (f * g).coeff 2 = f.constantCoeff * g.coeff 2 + f.coeff 1 * g.coeff 1 +
      f.coeff 2 * g.constantCoeff := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self,
    coeff_zero_eq_constantCoeff]

/-- The denominator of the level-three eta ratio first contributes in degree three. -/
theorem coeff_two_etaRatio_complex : (etaRatio ℂ).coeff 2 = -1 := by
  let f := etaProduct ℂ
  let g := f.expand 3 (by decide)
  have h0 : g.constantCoeff = 1 := by simp [g, f]
  have h1 : g.coeff 1 = 0 := by simp [g, coeff_expand]
  have h2 : g.coeff 2 = 0 := by norm_num [g, coeff_expand]
  have h := congrArg (PowerSeries.coeff 2) (PowerSeries.mul_invOfUnit g 1 (by simpa using h0))
  rw [coeff_two_mul_complex, h0, h1, h2] at h
  have hi : (g.invOfUnit 1).coeff 1 = 0 := by
    have h' := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_invOfUnit g 1 (by simpa using h0))
    rw [coeff_one_mul, h0, h1] at h'
    simpa using h'
  have hf : f.coeff 2 = -1 := by
    have h' := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1 : ℤ)
    rw [show pentagonal (-1) = 2 by norm_num [pentagonal_def]] at h'
    simpa [f, etaProduct] using h'
  change (f * g.invOfUnit 1).coeff 2 = -1
  rw [coeff_two_mul_complex, hi, hf]
  have hj : (g.invOfUnit 1).coeff 2 = 0 := by simpa using h
  simp [hj, PowerSeries.constantCoeff_invOfUnit]

private theorem coeff_low_cusp_difference (n : ℕ) (hn : n < 3) :
    let R := etaRatio ℂ
    let e := PowerSeries.expand (R := ℂ) 2 (by decide)
    let A := R ^ 4 * (e R) ^ 4
    (X * R ^ 12 + (e R) ^ 12 - A ^ 2 - 9 * X * A).coeff n = 0 := by
  let R := etaRatio ℂ
  let e := PowerSeries.expand (R := ℂ) 2 (by decide)
  let A := R ^ 4 * (e R) ^ 4
  change (X * R ^ 12 + (e R) ^ 12 - A ^ 2 - 9 * X * A).coeff n = 0
  have hR0 : R.constantCoeff = 1 := constantCoeff_etaRatio ℂ
  have hR1 : R.coeff 1 = -1 := coeff_one_etaRatio ℂ
  have hR2 : R.coeff 2 = -1 := coeff_two_etaRatio_complex
  have he0 : ∀ f : PowerSeries ℂ, (e f).constantCoeff = f.constantCoeff := by
    intro f; simp [e]
  have he1 : ∀ f : PowerSeries ℂ, (e f).coeff 1 = 0 := by
    intro f; simp [e, coeff_expand]
  have he2 : ∀ f : PowerSeries ℂ, (e f).coeff 2 = f.coeff 1 := by
    intro f; simp [e, coeff_expand]
  have hA0 : A.constantCoeff = 1 := by simp [A, he0, hR0]
  have hpow1 (k : ℕ) : (R ^ k).coeff 1 = -(k : ℂ) := by
    simp [coeff_one_pow, hR0, hR1]
  have hpow2 : (R ^ 8).coeff 2 = 20 := by
    have hs (k : ℕ) : (R ^ (k + k)).coeff 2 =
        (R ^ k).coeff 2 + (k : ℂ) ^ 2 + (R ^ k).coeff 2 := by
      rw [pow_add, coeff_two_mul_complex, hpow1]
      simp [hR0, pow_two]
    rw [show (8 : ℕ) = 4 + 4 by decide, hs, show (4 : ℕ) = 2 + 2 by decide, hs,
      show (2 : ℕ) = 1 + 1 by decide, hs]
    norm_num [hR2]
  have hA1 : A.coeff 1 = -4 := by
    rw [show A = R ^ 4 * e (R ^ 4) by simp [A], coeff_one_mul, he0, he1, hpow1]
    simp [hR0]
  have hA22 : (A ^ 2).coeff 2 = 12 := by
    rw [show A ^ 2 = R ^ 8 * e (R ^ 8) by
      dsimp only [A]
      rw [mul_pow, ← pow_mul, ← pow_mul, map_pow],
      coeff_two_mul_complex, he2, he0, he1, hpow1, hpow2]
    norm_num [hR0]
  have h9 : (9 : PowerSeries ℂ) = PowerSeries.C 9 := (map_ofNat PowerSeries.C 9).symm
  rw [h9]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp [coeff_zero_eq_constantCoeff, hR0, he0, hA0]
  · simp only [map_sub, map_add, coeff_one_mul, coeff_one_pow, map_pow, hR0,
      hA0, hA1, constantCoeff_X, constantCoeff_C, coeff_one_X, he0, he1]
    norm_num
  · rw [map_sub, map_sub, map_add, coeff_two_mul_complex, coeff_two_mul_complex (C 9 * X),
      ← map_pow, he2, hpow1, hA22, hA1, hA0, coeff_two_mul_complex (C 9) X,
      coeff_one_mul (C 9) X, map_mul]
    norm_num [hR0, PowerSeries.coeff_X, PowerSeries.coeff_C]

private theorem complexTaylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q - g q) = complexTaylor f - complexTaylor g := by
  ext n
  rw [coeff_complexTaylor, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div, map_sub,
    coeff_complexTaylor, coeff_complexTaylor]

private theorem complexTaylor_linear (a : ℂ) :
    complexTaylor (fun q ↦ a * q) = PowerSeries.C a * X := by
  have h := complexTaylor_eval (Polynomial.C a * Polynomial.X)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X] using h

/-- The poles and constant terms at infinity of the two eta expressions cancel. -/
theorem tendsto_levelThreeAnalyticT_sum_sub_levelSixAnalyticU :
    Tendsto (fun z : ℍ ↦ levelThreeAnalyticT z +
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ) -
      levelSixAnalyticU z ^ 2 - 9 * levelSixAnalyticU z) atImInfty (𝓝 0) := by
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam 1 (z : ℂ)
  let U := levelSixRegularAnalyticU
  let T := etaRatioAnalytic 1
  let T₂ := etaRatioAnalytic 2
  let H : ℂ → ℂ := fun r ↦ r * T r ^ 12 + T₂ r ^ 12 - U r ^ 2 - 9 * r * U r
  have hT : AnalyticAt ℂ T 0 := analyticAt_etaRatioAnalytic 1 one_ne_zero
  have hT₂ : AnalyticAt ℂ T₂ 0 := analyticAt_etaRatioAnalytic 2 (by decide)
  have hU : AnalyticAt ℂ U 0 := analyticAt_levelSixRegularAnalyticU
  have hId : AnalyticAt ℂ (fun r : ℂ ↦ r) 0 := analyticAt_id
  have hleft := (hId.fun_mul (hT.fun_pow 12)).fun_add (hT₂.fun_pow 12)
  have hright : AnalyticAt ℂ (fun r : ℂ ↦ 9 * r) 0 := analyticAt_const.fun_mul analyticAt_id
  have hH : AnalyticAt ℂ H 0 := (hleft.fun_sub (hU.fun_pow 2)).fun_sub (hright.fun_mul hU)
  have hcoef (n : ℕ) (hn : n < 3) : (complexTaylor H).coeff n = 0 := by
    have hid : complexTaylor (fun r : ℂ ↦ r) = (X : PowerSeries ℂ) := by
      simpa only [Polynomial.eval_X, Polynomial.coe_X] using
        complexTaylor_eval (Polynomial.X : Polynomial ℂ)
    unfold H
    rw [complexTaylor_sub (hleft.fun_sub (hU.fun_pow 2)) (hright.fun_mul hU),
      complexTaylor_sub hleft (hU.fun_pow 2),
      complexTaylor_add (hId.fun_mul (hT.fun_pow 12)) (hT₂.fun_pow 12),
      complexTaylor_mul hId (hT.fun_pow 12), complexTaylor_mul hright hU,
      complexTaylor_linear, hid, complexTaylor_pow hT, complexTaylor_pow hT₂, complexTaylor_pow hU,
      show complexTaylor T = etaRatio ℂ by
        change complexTaylor (etaRatioAnalytic 1) = _
        rw [complexTaylor_etaRatioAnalytic 1 one_ne_zero, expand_one_apply],
      show complexTaylor T₂ = (etaRatio ℂ).expand 2 (by decide) from
        complexTaylor_etaRatioAnalytic 2 (by decide),
      show complexTaylor U = _ from complexTaylor_levelSixRegularAnalyticU,
      map_ofNat C 9]
    exact coeff_low_cusp_difference n hn
  obtain ⟨G, hG, hGid⟩ := hH.exists_eventuallyEq_sum_add_pow_mul 3
  have hfactor : ∀ᶠ r : ℂ in 𝓝 0, H r = r ^ 3 * G r := by
    filter_upwards [hGid] with r hr
    rw [hr, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hz := hcoef i (Finset.mem_range.mp hi)
      rw [coeff_complexTaylor, div_eq_zero_iff] at hz
      have hn : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      rw [hz.resolve_right hn, smul_zero]
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty zero_lt_one
  have hlim : Tendsto (fun z ↦ q z * G (q z)) atImInfty (𝓝 0) := by
    simpa using hq.mul (hG.continuousAt.tendsto.comp hq)
  refine hlim.congr' ?_
  filter_upwards [hq.eventually hfactor] with z hz
  have hz0 : q z ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h₁ : q z * levelThreeAnalyticT z = T (q z) ^ 12 := qParam_mul_levelThreeAnalyticT z
  have h₂ : q z ^ 2 * (ModularForm.eta (2 * (z : ℂ)) /
      ModularForm.eta (6 * (z : ℂ))) ^ 12 = T₂ (q z) ^ 12 :=
    qParam_sq_mul_doubleLevelThreeAnalyticT z
  have h₃ : q z * levelSixAnalyticU z = U (q z) := qParam_mul_levelSixAnalyticU z
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  rw [show q z ^ 2 * (q z * G (q z)) = H (q z) by rw [hz]; ring]
  dsimp only [H]
  rw [← h₁, ← h₂, ← h₃]
  ring

end NewmanParity
