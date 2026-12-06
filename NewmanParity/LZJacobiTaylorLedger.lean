module

public import NewmanParity.LZJacobiActualFourier
import Mathlib.Tactic.FieldSimp

/-!
# Exact formal Taylor expansions of Zagier's theta ratios

The formal variable is `t = exp(πiτ)`. The half-characteristic theta-null
is divided by its constant term before inversion; all three resulting
inverses are reciprocals of series with constant coefficient one. The
identities apply to every Taylor coefficient of the actual Jacobi function.
-/

public section

open Complex UpperHalfPlane ModularForm Filter
open scoped Topology

namespace NewmanParity

/-- The half-characteristic theta-null after division by its constant term. -/
@[expose] noncomputable def jacobiHalfNullSeries (R : Type*) [Semiring R] : PowerSeries R :=
  jacobiSparseSeries (fun m ↦ m * (m + 1)) (fun _ ↦ 1)

/-- The normalized half theta-null has unit constant term. -/
@[simp] theorem constantCoeff_jacobiHalfNullSeries (R : Type*) [Semiring R] :
    (jacobiHalfNullSeries R).constantCoeff = 1 := by
  rw [jacobiHalfNullSeries, jacobiSparseSeries, PowerSeries.constantCoeff_mk]
  simp

/-- The integer theta characteristic has unit constant term. -/
@[simp] theorem constantCoeff_jacobiIntegralSeries {R : Type*} [Semiring R] (z zi : R) :
    (jacobiIntegralSeries z zi).constantCoeff = 1 := by
  simp [jacobiIntegralSeries, jacobiSparseSeries]

/-- Change of coefficient ring for the normalized half theta-null. -/
@[simp] theorem map_jacobiHalfNullSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) : PowerSeries.map f (jacobiHalfNullSeries R) = jacobiHalfNullSeries S := by
  simp [jacobiHalfNullSeries, Function.comp_def]

private theorem jacobiHalfSeries_one_one (R : Type*) [Semiring R] :
    jacobiHalfSeries (1 : R) 1 = 2 * jacobiHalfNullSeries R := by
  ext n
  rw [show (2 : PowerSeries R) = PowerSeries.C (1 + 1) by
    rw [show (1 + 1 : R) = 2 by norm_num, map_ofNat],
    PowerSeries.coeff_C_mul]
  simp only [jacobiHalfSeries, jacobiHalfNullSeries, jacobiSparseSeries,
    PowerSeries.coeff_mk, one_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp

/-- The formal odd-theta/eta generator in the variable `t`. -/
@[expose] noncomputable def jacobiGeneratorATaylor {R : Type*} [CommRing R] (z zi : R) : PowerSeries R :=
  PowerSeries.C z * (jacobiHalfSeries (-z) (-zi) *
    (((etaProduct R).expand 2 (by decide)).invOfUnit 1)^3)^2

/-- The formal sum of three even-theta ratios in the variable `t`. -/
@[expose] noncomputable def jacobiGeneratorBTaylor {R : Type*} [CommRing R] (z zi : R) : PowerSeries R :=
  PowerSeries.C z * (jacobiHalfSeries z zi * (jacobiHalfNullSeries R).invOfUnit 1)^2 +
    4 * ((jacobiIntegralSeries z zi * (jacobiIntegralSeries 1 1).invOfUnit 1)^2 +
      (jacobiIntegralSeries (-z) (-zi) * (jacobiIntegralSeries (-1) (-1)).invOfUnit 1)^2)

private theorem complexTaylor_eval_zero (f : ℂ → ℂ) :
    (complexTaylor f).constantCoeff = f 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem complexTaylor_quotient {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 1) :
    complexTaylor (fun x ↦ f x / g x) = complexTaylor f * (complexTaylor g).invOfUnit 1 := by
  have hconst : (complexTaylor g).constantCoeff = 1 := (complexTaylor_eval_zero _).trans h0
  calc
    _ = (complexTaylor (fun x ↦ f x / g x) * complexTaylor g) *
        (complexTaylor g).invOfUnit 1 := by
      rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst), mul_one]
    _ = _ := by rw [complexTaylor_div_mul hf hg (by rw [h0]; exact one_ne_zero)]

private theorem analyticAt_etaSq : AnalyticAt ℂ (fun t ↦ etaProductAnalytic (t ^ 2)) 0 := by
  have h : AnalyticAt ℂ etaProductAnalytic ((0 : ℂ)^2) := by
    exact differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  exact AnalyticAt.comp (f := fun t : ℂ ↦ t ^ 2) h
    (show AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 by fun_prop)

private theorem complexTaylor_const (c : ℂ) : complexTaylor (fun _ ↦ c) = PowerSeries.C c := by
  simpa using complexTaylor_eval (Polynomial.C c)

/-- The full Taylor expansion of the actual odd-theta generator. -/
theorem complexTaylor_jacobiGeneratorACusp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (jacobiGeneratorACusp ζ) = jacobiGeneratorATaylor ζ ζ⁻¹ := by
  have hh := analyticAt_halfCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  have hs := analyticAt_etaSq
  have h0 : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have hf : jacobiGeneratorACusp ζ = fun t ↦ ζ *
      (halfCharacteristicAnalytic (-ζ) t / etaProductAnalytic (t ^ 2)^3)^2 := by
    funext t
    dsimp [jacobiGeneratorACusp]
    rw [div_pow, ← pow_mul, mul_div_assoc]
  rw [hf, complexTaylor_mul analyticAt_const ((hh.fun_div (hs.fun_pow 3) (by simp [h0])).fun_pow 2),
    complexTaylor_const, complexTaylor_pow (hh.fun_div (hs.fun_pow 3) (by simp [h0])),
    complexTaylor_quotient hh (hs.fun_pow 3) (by simp [h0]), complexTaylor_pow hs,
    complexTaylor_sq (differentiableOn_etaProductAnalytic.analyticAt
      (Metric.isOpen_ball.mem_nhds (by simp))), complexTaylor_etaProductAnalytic,
    complexTaylor_halfCharacteristicSeries (ζ := -ζ) (by simpa using hζ), inv_neg,
    jacobiGeneratorATaylor]
  congr 3
  let g := (etaProduct ℂ).expand 2 (by decide)
  calc
    (g ^ 3).invOfUnit 1 = (g ^ 3).invOfUnit 1 * (g ^ 3 * g.invOfUnit 1 ^ 3) := by
      rw [← mul_pow, PowerSeries.mul_invOfUnit _ 1 (by simp [g]), one_pow, mul_one]
    _ = g.invOfUnit 1 ^ 3 := by
      rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by simp [g]), one_mul]

/-- Dividing the half theta-null by its constant term gives the normalized formal series. -/
theorem complexTaylor_halfNull :
    complexTaylor (fun t ↦ halfCharacteristicAnalytic 1 t / 2) = jacobiHalfNullSeries ℂ := by
  have hh := analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)
  have h := complexTaylor_div_mul hh (analyticAt_const (v := (2 : ℂ))) (by norm_num)
  rw [complexTaylor_const, complexTaylor_halfCharacteristicSeries (ζ := 1) (by simp), inv_one,
    jacobiHalfSeries_one_one] at h
  have hu : IsUnit (PowerSeries.C (2 : ℂ)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℂ) ≠ 0)).map _
  apply hu.mul_right_cancel
  simpa [mul_comm (jacobiHalfNullSeries ℂ), ← map_ofNat PowerSeries.C] using h

/-- The full Taylor expansion of the actual even-theta generator. -/
theorem complexTaylor_jacobiGeneratorBCusp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (jacobiGeneratorBCusp ζ) = jacobiGeneratorBTaylor ζ ζ⁻¹ := by
  let N : ℂ → ℂ := fun t ↦ halfCharacteristicAnalytic 1 t / 2
  have hN : AnalyticAt ℂ N 0 := (analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)).fun_div
    analyticAt_const (by norm_num)
  have hN0 : N 0 = 1 := by
    rw [← complexTaylor_eval_zero N, show complexTaylor N = _ from complexTaylor_halfNull]
    simp
  have hI (ζ : ℂ) (hζ : ‖ζ‖ = 1) : integralCharacteristicAnalytic ζ 0 = 1 := by
    rw [← complexTaylor_eval_zero (integralCharacteristicAnalytic ζ),
      complexTaylor_integralCharacteristicSeries hζ]
    simp
  have h₁ := analyticAt_halfCharacteristicAnalytic hζ
  have h₂ := analyticAt_integralCharacteristicAnalytic hζ
  have h₃ := analyticAt_integralCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  have hplus := analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp)
  have hminus := analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp)
  have hN' : N 0 ≠ 0 := hN0.trans_ne one_ne_zero
  have hplus' : integralCharacteristicAnalytic 1 0 ≠ 0 := (hI _ (by simp)).trans_ne one_ne_zero
  have hminus' : integralCharacteristicAnalytic (-1) 0 ≠ 0 := (hI _ (by simp)).trans_ne one_ne_zero
  have hca := (h₁.fun_div hN hN').fun_pow 2
  have hcb := (h₂.fun_div hplus hplus').fun_pow 2
  have hcc := (h₃.fun_div hminus hminus').fun_pow 2
  have hform : jacobiGeneratorBCusp ζ = fun t ↦ ζ * (halfCharacteristicAnalytic ζ t / N t)^2 +
      4 * ((integralCharacteristicAnalytic ζ t / integralCharacteristicAnalytic 1 t)^2 +
        (integralCharacteristicAnalytic (-ζ) t / integralCharacteristicAnalytic (-1) t)^2) := by
    funext t
    dsimp [jacobiGeneratorBCusp, N]
    rw [div_div_eq_mul_div, mul_div_assoc, mul_pow]
    ring
  rw [hform, complexTaylor_add (analyticAt_const.fun_mul hca)
    (analyticAt_const.fun_mul (hcb.fun_add hcc)), complexTaylor_mul analyticAt_const hca,
    complexTaylor_mul analyticAt_const (hcb.fun_add hcc), complexTaylor_add hcb hcc,
    complexTaylor_pow (h₁.fun_div hN hN'), complexTaylor_pow (h₂.fun_div hplus hplus'),
    complexTaylor_pow (h₃.fun_div hminus hminus'), complexTaylor_quotient h₁ hN hN0,
    complexTaylor_quotient h₂ hplus (hI _ (by simp)),
    complexTaylor_quotient h₃ hminus (hI _ (by simp)),
    show complexTaylor N = _ from complexTaylor_halfNull, complexTaylor_const, complexTaylor_const,
    complexTaylor_halfCharacteristicSeries hζ, complexTaylor_integralCharacteristicSeries hζ,
    complexTaylor_integralCharacteristicSeries (ζ := -ζ) (by simpa using hζ),
    complexTaylor_integralCharacteristicSeries (ζ := 1) (by simp),
    complexTaylor_integralCharacteristicSeries (ζ := -1) (by simp)]
  simp only [jacobiGeneratorBTaylor, inv_neg, inv_one, map_ofNat]

/-- Zagier's ratio formula as a formal series in `t`. The last parameter
represents the scalar denominator `1/12^5`. -/
@[expose] noncomputable def zagierJacobiSixTaylor {R : Type*} [CommRing R] (z zi u : R) : PowerSeries R :=
  zagierJacobiSixNumerator (jacobiGeneratorATaylor z zi) (jacobiGeneratorBTaylor z zi)
    ((E4SeriesInt.map (Int.castRingHom R)).expand 2 (by decide))
    ((E6SeriesInt.map (Int.castRingHom R)).expand 2 (by decide)) * PowerSeries.C u

/-- The degree-parametric Taylor ledger is the actual Jacobi cusp expansion. -/
theorem complexTaylor_zagierJacobiSixCuspT {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (zagierJacobiSixCuspT ζ) = zagierJacobiSixTaylor ζ ζ⁻¹ (12⁻¹ ^ 5) := by
  let a : analyticAtZeroSubring := ⟨_, analyticAt_jacobiGeneratorACusp hζ⟩
  let b : analyticAtZeroSubring := ⟨_, analyticAt_jacobiGeneratorBCusp hζ⟩
  have squareAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      AnalyticAt ℂ (fun t : ℂ ↦ f (t ^ 2)) 0 :=
    AnalyticAt.comp (f := fun t : ℂ ↦ t ^ 2) (by simpa using hf)
      (show AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 by fun_prop)
  have he := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hf := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  let E : analyticAtZeroSubring := ⟨_, squareAt he⟩
  let F : analyticAtZeroSubring := ⟨_, squareAt hf⟩
  let N := zagierJacobiSixNumerator a b E F
  let n := N * analyticConst ((12 : ℂ)⁻¹ ^ 5)
  have hval : n.val = zagierJacobiSixCuspT ζ := by
    funext t
    let ev : analyticAtZeroSubring →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp
      analyticAtZeroSubring.subtype
    have hc (c : ℂ) : ev (analyticConst c) = c := rfl
    have ha : ev a = jacobiGeneratorACusp ζ t := rfl
    have hb : ev b = jacobiGeneratorBCusp ζ t := rfl
    have hE : ev E = cuspFunction 1 E₄ (t ^ 2) := rfl
    have hF : ev F = cuspFunction 1 E₆ (t ^ 2) := rfl
    change ev n = _
    simp only [n, N, map_zagierJacobiSixNumerator, map_mul, hc, ha, hb, hE, hF,
      zagierJacobiSixCuspT, div_eq_mul_inv, inv_pow]
  have hE : complexTaylorRing E =
      (E4SeriesInt.map (Int.castRingHom ℂ)).expand 2 (by decide) := by
    change complexTaylor (fun t ↦ cuspFunction 1 E₄ (t ^ 2)) = _
    rw [complexTaylor_sq he, complexTaylor_cuspFunction, map_E4SeriesInt_complex]
  have hF : complexTaylorRing F =
      (E6SeriesInt.map (Int.castRingHom ℂ)).expand 2 (by decide) := by
    change complexTaylor (fun t ↦ cuspFunction 1 E₆ (t ^ 2)) = _
    rw [complexTaylor_sq hf, complexTaylor_cuspFunction, map_E6SeriesInt_complex]
  rw [← hval]
  change complexTaylorRing n = _
  simp only [n, N, map_zagierJacobiSixNumerator, map_mul, complexTaylorRing_const,
    hE, hF, show complexTaylorRing a = _ from complexTaylor_jacobiGeneratorACusp hζ,
    show complexTaylorRing b = _ from complexTaylor_jacobiGeneratorBCusp hζ, zagierJacobiSixTaylor]

end NewmanParity
