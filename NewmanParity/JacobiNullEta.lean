module

public import NewmanParity.LZJacobiTaylorLedger
import NewmanParity.EtaMultiplier
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The eta product and the three even theta nulls

For the classical identity `θ₂(τ) θ₃(τ) θ₄(τ) = 2 η(τ)^3`, we first
compare fourth powers. This makes the quotient a weight-zero modular
form on the full modular group, avoiding a square-root-branch comparison.
Then the power-series identity is determined by its unit constant term.
Reduction modulo two kills the positive terms of both integer theta nulls.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup Filter
open scoped Real Topology MatrixGroups CongruenceSubgroup ModularForm Manifold

namespace NewmanParity

private noncomputable def evenNullProduct (τ : ℂ) : ℂ :=
  jacobiCharacteristic (1 / 2) 0 τ 0 * jacobiCharacteristic 0 0 τ 0 *
    jacobiCharacteristic 0 (1 / 2) τ 0 / 2

private noncomputable def evenNullQuotient (τ : ℍ) : ℂ :=
  evenNullProduct τ ^ 4 / η τ ^ 12

private theorem evenNullProduct_add_one (τ : ℂ) :
    evenNullProduct (τ + 1) = exp (π * I / 4) * evenNullProduct τ := by
  unfold evenNullProduct
  simp only [jacobiCharacteristic_add_one, zero_add, zero_pow (by decide : 2 ≠ 0),
    mul_zero, exp_zero, one_mul]
  rw [show (1 / 2 + 1 / 2 : ℂ) = 0 + (1 : ℤ) by norm_num,
    jacobiCharacteristic_shift_b,
    show (1 / 2 + 0 + 1 / 2 : ℂ) = 0 + (1 : ℤ) by norm_num,
    jacobiCharacteristic_shift_b]
  push_cast
  have hexp : exp (π * I / 4) =
      exp (-π * I * ((1 / 2 : ℂ)^2 + 1 / 2)) * exp (2 * π * I * (1 / 2) * 1) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  simp only [mul_zero, zero_mul, exp_zero, mul_one]
  ring

private theorem evenNullProduct_inversion (τ : ℍ) :
    evenNullProduct (-1 / (τ : ℂ)) =
      ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 3 * evenNullProduct τ := by
  have hzero (a b : ℂ) (hab : a * b = 0) :
      jacobiCharacteristic a b (-1 / (τ : ℂ)) 0 =
        (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiCharacteristic b (-a) τ 0 := by
    simpa [mul_assoc, hab] using jacobiCharacteristic_inversion τ a b 0
  unfold evenNullProduct
  rw [hzero _ _ (by simp), hzero _ _ (by simp), hzero _ _ (by simp)]
  simp only [neg_zero]
  rw [show (-(1 / 2) : ℂ) = 1 / 2 + (-1 : ℤ) by norm_num, jacobiCharacteristic_shift_b]
  simp only [zero_mul, mul_zero, exp_zero, one_mul]
  ring

private theorem evenNullQuotient_S (τ : ℍ) : evenNullQuotient ((S : SL(2, ℤ)) • τ) = evenNullQuotient τ := by
  rw [modular_S_smul]
  change evenNullProduct ((-(τ : ℂ))⁻¹) ^ 4 / η ((-(τ : ℂ))⁻¹) ^ 12 = _
  have heta := eta_comp_eq_csqrt_I_inv τ.coe_im_pos
  change η (-1 / (τ : ℂ)) = (sqrt I)⁻¹ * (sqrt (τ : ℂ) * η τ) at heta
  rw [inv_neg, show -(τ : ℂ)⁻¹ = -1 / (τ : ℂ) by rw [neg_div, one_div],
    evenNullProduct_inversion, heta,
    mul_pow, ← pow_mul, mul_pow, mul_pow, inv_pow]
  have hs (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 12 = z ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, ← cpow_mul_nat,
      show (1 / 2 : ℂ) * (2 : ℕ) = 1 by norm_num, cpow_one]
  rw [show (3 * 4 : ℕ) = 12 by decide, hs, sqrt, sqrt,
    show (2 : ℂ)⁻¹ = 1 / 2 by norm_num, hs, hs, evenNullQuotient]
  have hi : I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, I_sq]; norm_num
  have hi' : (-I) ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, neg_sq, I_sq]
    norm_num
  rw [mul_pow, hi', hi, inv_neg, inv_one]
  field_simp [τ.ne_zero, eta_ne_zero τ.coe_im_pos]

private theorem evenNullQuotient_T (τ : ℍ) :
    evenNullQuotient ((T : SL(2, ℤ)) • τ) = evenNullQuotient τ := by
  have hco : (((T : SL(2, ℤ)) • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [modular_T_smul]
    simp [add_comm]
  unfold evenNullQuotient
  rw [hco, evenNullProduct_add_one, eta_translate_one, mul_pow, mul_pow,
    ← exp_natCast_mul, ← exp_natCast_mul]
  push_cast
  rw [show (4 : ℂ) * (π * I / 4) = π * I by ring,
    show (12 : ℂ) * (2 * π * I / 24) = π * I by ring, exp_pi_mul_I]
  simp

private theorem evenNullQuotient_mdiff : MDiff evenNullQuotient := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  let f : ℂ → ℂ := fun z ↦ evenNullProduct z ^ 4 / η z ^ 12
  apply DifferentiableOn.congr (f := f)
  · intro z hz
    have hc (a b : ℂ) : DifferentiableAt ℂ (fun w ↦ jacobiCharacteristic a b w 0) z := by
      have h : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
          (0 + a * z + b, z) := (hasFDerivAt_jacobiTheta₂ (0 + a * z + b) hz).differentiableAt
      have hm : DifferentiableAt ℂ (fun w : ℂ ↦ ((0 + a * w + b, w) : ℂ × ℂ)) z := by fun_prop
      have hcomp : DifferentiableAt ℂ (fun w ↦ jacobiTheta₂ (0 + a * w + b) w) z :=
        DifferentiableAt.comp (g := fun p : ℂ × ℂ ↦ jacobiTheta₂ p.1 p.2)
          (f := fun w : ℂ ↦ (0 + a * w + b, w)) z h hm
      unfold jacobiCharacteristic
      exact (by fun_prop : DifferentiableAt ℂ (fun w ↦
        exp (π * I * (a ^ 2 * w + 2 * a * (0 + b)))) z).mul hcomp
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold f evenNullProduct
    exact ((((hc _ _).mul (hc _ _)).mul (hc _ _)).div_const 2 |>.pow 4).div
      ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 12)
      (pow_ne_zero _ (eta_ne_zero hz))
  · intro z hz
    simp [f, evenNullQuotient, ofComplex_apply_of_im_pos hz]

private noncomputable def evenNullCusp (t : ℂ) : ℂ :=
  (halfCharacteristicAnalytic 1 t / 2) * integralCharacteristicAnalytic 1 t *
    integralCharacteristicAnalytic (-1) t

private theorem evenNullCusp_at_zero : evenNullCusp 0 = 1 := by
  have h₁ : (halfCharacteristicAnalytic 1 0 / 2) = 1 := by
    have h := congrArg PowerSeries.constantCoeff complexTaylor_halfNull
    rw [constantCoeff_jacobiHalfNullSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_complexTaylor] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero] using h
  have h₂ (z : ℂ) (hz : ‖z‖ = 1) : integralCharacteristicAnalytic z 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff (complexTaylor_integralCharacteristicSeries hz)
    rw [constantCoeff_jacobiIntegralSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_complexTaylor] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero] using h
  simp [evenNullCusp, h₁, h₂ 1 (by simp), h₂ (-1) (by simp)]

private theorem evenNullCusp_analytic : AnalyticAt ℂ evenNullCusp 0 :=
  (((analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)).fun_div analyticAt_const
    (by norm_num : (2 : ℂ) ≠ 0)).fun_mul
      (analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp))).fun_mul
        (analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp))

private theorem evenNullQuotient_eq_cusp (τ : ℍ) :
    evenNullQuotient τ = evenNullCusp (Function.Periodic.qParam 2 (τ : ℂ)) ^ 4 /
      etaProductAnalytic (Function.Periodic.qParam 2 (τ : ℂ) ^ 2) ^ 12 := by
  have ht : Function.Periodic.qParam 2 (τ : ℂ) = exp (π * I * (τ : ℂ)) := by
    unfold Function.Periodic.qParam
    push_cast
    congr 1
    ring
  have he : Function.Periodic.qParam 24 (τ : ℂ) ^ 12 =
      exp (π * I * (τ : ℂ)) := by
    rw [Function.Periodic.qParam, ← exp_natCast_mul]
    push_cast
    congr 1
    ring
  have he' : exp (π * I * (τ : ℂ) / 4) ^ 4 = exp (π * I * (τ : ℂ)) := by
    rw [← exp_natCast_mul]; push_cast; congr 1; ring
  have hq : Function.Periodic.qParam 1 (τ : ℂ) = exp (π * I * (τ : ℂ)) ^ 2 := by
    rw [Function.Periodic.qParam, ← exp_natCast_mul]; push_cast; congr 1; ring
  rw [evenNullQuotient, evenNullProduct, jacobiCharacteristic_half_eq,
    jacobiCharacteristic_zero_eq, jacobiCharacteristic_zero_eq, ModularForm.eta, ht]
  unfold eta_q
  rw [hq]
  simp only [zero_add, add_zero, mul_zero, exp_zero, evenNullCusp]
  rw [show π * I * ((τ : ℂ) / 4) = π * I * (τ : ℂ) / 4 by ring,
    show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, exp_pi_mul_I]
  rw [show exp (π * I * (τ : ℂ) / 4) *
      halfCharacteristicAnalytic 1 (exp (π * I * (τ : ℂ))) *
      integralCharacteristicAnalytic 1 (exp (π * I * (τ : ℂ))) *
      integralCharacteristicAnalytic (-1) (exp (π * I * (τ : ℂ))) / 2 =
      exp (π * I * (τ : ℂ) / 4) *
      (halfCharacteristicAnalytic 1 (exp (π * I * (τ : ℂ))) / 2 *
      integralCharacteristicAnalytic 1 (exp (π * I * (τ : ℂ))) *
      integralCharacteristicAnalytic (-1) (exp (π * I * (τ : ℂ)))) by ring]
  rw [mul_pow, he']
  change _ / (Function.Periodic.qParam 24 (τ : ℂ) * etaProductAnalytic _) ^ 12 = _
  rw [mul_pow (Function.Periodic.qParam 24 (τ : ℂ)), he,
    mul_div_mul_left _ _ (exp_ne_zero _)]

private theorem evenNullQuotient_tendsto : Tendsto evenNullQuotient atImInfty (𝓝 1) := by
  have h := qParam_tendsto_atImInfty (h := 2) (by norm_num)
  have hc := evenNullCusp_analytic.continuousAt.tendsto.comp h
  have hη : AnalyticAt ℂ etaProductAnalytic 0 :=
    differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have he : Tendsto (fun τ : ℍ ↦ etaProductAnalytic (Function.Periodic.qParam 2 (τ : ℂ) ^ 2))
      atImInfty (𝓝 1) := by
    simpa [Function.comp_def, etaProductAnalytic, zero_pow] using
      hη.continuousAt.tendsto.comp (by simpa using h.pow 2 :
        Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 2 (τ : ℂ) ^ 2) atImInfty (𝓝 0))
  have H := (hc.pow 4).div (he.pow 12) (pow_ne_zero _ one_ne_zero)
  simp only [Function.comp_def, evenNullCusp_at_zero, one_pow, div_one] at H
  exact H.congr fun τ ↦ (evenNullQuotient_eq_cusp τ).symm

private theorem evenNullQuotient_is_one (τ : ℍ) : evenNullQuotient τ = 1 := by
  have H (g : SL(2, ℤ)) : evenNullQuotient ∣[(0 : ℤ)] g = evenNullQuotient := by
    apply SlashInvariantForm.slash_action_generators_SL2Z <;> funext z
    · simpa [SL_slash_apply] using evenNullQuotient_S z
    · simpa [SL_slash_apply] using evenNullQuotient_T z
  let f : ModularForm 𝒮ℒ 0 := {
    toFun := evenNullQuotient
    slash_action_eq' := by
      rintro g ⟨γ, rfl⟩
      change evenNullQuotient ∣[(0 : ℤ)] (γ : GL (Fin 2) ℝ) = evenNullQuotient
      rw [← SL_slash, H γ]
    holo' := evenNullQuotient_mdiff
    bdd_at_cusps' := by
      intro c hc
      rw [isCusp_SL2Z_iff'] at hc
      obtain ⟨g, rfl⟩ := hc
      rw [OnePoint.IsBoundedAt.smul_iff, OnePoint.isBoundedAt_infty_iff]
      change IsBoundedAtImInfty (evenNullQuotient ∣[(0 : ℤ)] (g : GL (Fin 2) ℝ))
      rw [← SL_slash, H g]
      rw [isBoundedAtImInfty_iff]
      have h : {z : ℍ | ‖evenNullQuotient z‖ < 2} ∈ atImInfty :=
        evenNullQuotient_tendsto.norm.eventually (Iio_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))
      obtain ⟨A, hA⟩ := (atImInfty_mem _).mp h
      exact ⟨2, A, fun z hz ↦ (hA z hz : ‖evenNullQuotient z‖ < 2).le⟩ }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
  change evenNullQuotient = _ at hc
  have hc' : c = 1 := by
    apply tendsto_nhds_unique _ evenNullQuotient_tendsto
    exact tendsto_const_nhds.congr (fun z ↦ (congrFun hc z).symm)
  simp [hc, hc']

private theorem evenNullCusp_pow_four_eventuallyEq :
    (fun t ↦ evenNullCusp t ^ 4) =ᶠ[𝓝 (0 : ℂ)] (fun t ↦ etaProductAnalytic (t ^ 2) ^ 12) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
  rcases eq_or_ne t 0 with rfl | ht₀
  · simp [evenNullCusp_at_zero, etaProductAnalytic]
  have ht₁ : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
  let τ : ℍ := ⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one
    (by norm_num : (0 : ℝ) < 2) ht₁ ht₀⟩
  have hτ : Function.Periodic.qParam 2 (τ : ℂ) = t :=
    Function.Periodic.qParam_right_inv (by norm_num) ht₀
  have h := evenNullQuotient_is_one τ
  rw [evenNullQuotient_eq_cusp, hτ] at h
  have hs : Function.Periodic.qParam 1 (τ : ℂ) = t^2 := by
    rw [← hτ, Function.Periodic.qParam, Function.Periodic.qParam, ← exp_natCast_mul]
    push_cast; congr 1; ring
  have he : etaProductAnalytic (t ^ 2) ≠ 0 := by
    simpa [eta_q, etaProductAnalytic, hs] using eta_tprod_ne_zero τ.coe_im_pos
  simpa only [one_mul] using (div_eq_iff (pow_ne_zero 12 he)).mp h

private theorem evenNullSeries_complex :
    jacobiHalfNullSeries ℂ * jacobiIntegralSeries (1 : ℂ) 1 * jacobiIntegralSeries (-1) (-1) =
      ((etaProduct ℂ).expand 2 (by decide)) ^ 3 := by
  let P := jacobiHalfNullSeries ℂ * jacobiIntegralSeries (1 : ℂ) 1 *
    jacobiIntegralSeries (-1) (-1)
  let E := ((etaProduct ℂ).expand 2 (by decide)) ^ 3
  have h₁ := analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)
  have h₂ := analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp)
  have h₃ := analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp)
  have hD := h₁.fun_div (analyticAt_const (v := (2 : ℂ))) (by norm_num)
  have hP : complexTaylor evenNullCusp = P := by
    unfold evenNullCusp
    rw [complexTaylor_mul (hD.fun_mul h₂) h₃, complexTaylor_mul hD h₂,
      complexTaylor_halfNull, complexTaylor_integralCharacteristicSeries (ζ := 1) (by simp),
      complexTaylor_integralCharacteristicSeries (ζ := -1) (by simp)]
    simp [P]
  have he : AnalyticAt ℂ etaProductAnalytic 0 :=
    differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hE' : AnalyticAt ℂ (fun t : ℂ ↦ etaProductAnalytic (t ^ 2)) 0 :=
    AnalyticAt.comp (g := etaProductAnalytic) (f := fun t : ℂ ↦ t ^ 2) (by simpa using he)
      (show AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 by fun_prop)
  have hPow := complexTaylor_eq_of_eventuallyEq evenNullCusp_pow_four_eventuallyEq
  rw [complexTaylor_pow evenNullCusp_analytic, hP, complexTaylor_pow hE',
    complexTaylor_sq he, complexTaylor_etaProductAnalytic, show (12 : ℕ) = 3 * 4 by decide,
    pow_mul] at hPow
  change P ^ 4 = E ^ 4 at hPow
  have hP0 : P.constantCoeff = 1 := by simp [P]
  have hE0 : E.constantCoeff = 1 := by simp [E]
  have hpE : P + E ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    rw [map_add, hP0, hE0, map_zero] at hh
    norm_num at hh
  have hpE' : P ^ 2 + E ^ 2 ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    rw [map_add, map_pow, map_pow, hP0, hE0, map_zero] at hh
    norm_num at hh
  have hmul : (P - E) * (P + E) * (P ^ 2 + E ^ 2) = 0 := by
    calc
      _ = P ^ 4 - E ^ 4 := by ring
      _ = 0 := sub_eq_zero.mpr hPow
  have hmul' := (mul_eq_zero.mp hmul).resolve_right hpE'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul').resolve_right hpE)

/-- The Jacobi product identity for the three normalized even theta nulls,
proved over the integers in the variable `t = exp(πiτ)`. -/
theorem jacobiEvenNullSeries_int :
    jacobiHalfNullSeries ℤ * jacobiIntegralSeries (1 : ℤ) 1 * jacobiIntegralSeries (-1) (-1) =
      ((etaProduct ℤ).expand 2 (by decide)) ^ 3 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective)
  simp only [map_mul, map_pow, PowerSeries.map_expand, map_etaProduct, map_jacobiIntegralSeries,
    map_one, map_neg, map_jacobiHalfNullSeries]
  exact evenNullSeries_complex

/-- In characteristic two, the half theta-null (normalized by its constant)
is the cube of the eta product with `q = t²`. -/
theorem jacobiHalfNullSeries_modTwo :
    jacobiHalfNullSeries (ZMod 2) = ((etaProduct (ZMod 2)).expand 2 (by decide)) ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) jacobiEvenNullSeries_int
  have h₂ : (1 : ZMod 2) + 1 = 0 := by decide
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have h₁ : jacobiIntegralSeries (1 : ZMod 2) 1 = 1 := by
    ext n
    rw [jacobiIntegralSeries, map_add, add_eq_left]
    simp [jacobiSparseSeries, h₂]
  simpa only [map_mul, map_pow, PowerSeries.map_expand, map_etaProduct, map_jacobiIntegralSeries,
    map_one, map_neg, hneg, map_jacobiHalfNullSeries, h₁, mul_one] using h

end NewmanParity
