module

public import NewmanParity.LZJacobiCharacteristicsJet
public import NewmanParity.JacobiGenerators
public import NewmanParity.LZJacobiJetAlgebra
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theta-ratio generators in the cusp coordinate

This uses the actual Jacobi characteristics and Dedekind eta. Removing the
exponential factors before Taylor expansion makes all denominators nonzero
at the cusp.
-/

public section

open Complex UpperHalfPlane ModularForm Filter
open scoped Topology
open scoped Real

namespace NewmanParity

/-- The normalized odd-theta generator in the variable `t = exp(πiτ)`. -/
@[expose] noncomputable def jacobiGeneratorACusp (ζ t : ℂ) : ℂ :=
  ζ * halfCharacteristicAnalytic (-ζ) t ^ 2 / etaProductAnalytic (t^2) ^ 6

/-- The three even-theta ratios in the variable `t = exp(πiτ)`. -/
@[expose] noncomputable def jacobiGeneratorBCusp (ζ t : ℂ) : ℂ :=
  4 * (ζ * (halfCharacteristicAnalytic ζ t / halfCharacteristicAnalytic 1 t) ^ 2 +
      (integralCharacteristicAnalytic ζ t / integralCharacteristicAnalytic 1 t) ^ 2 +
      (integralCharacteristicAnalytic (-ζ) t / integralCharacteristicAnalytic (-1) t) ^ 2)

private theorem elliptic_exp_shift_half (u : ℂ) :
    exp (2 * π * I * (u + 1 / 2)) = -exp (2 * π * I * u) := by
  rw [show 2 * (π : ℂ) * I * (u + 1 / 2) = 2 * π * I * u + π * I by ring,
    exp_add, exp_pi_mul_I, mul_neg_one]

private theorem qParam_eq_sq_exp (τ : ℂ) :
    Function.Periodic.qParam 1 τ = exp (π * I * τ) ^ 2 := by
  rw [← exp_natCast_mul, Function.Periodic.qParam]
  congr 1
  push_cast
  ring

/-- The actual odd-theta/eta ratio agrees exactly with its cusp expression. -/
theorem jacobiGeneratorA_eq_cusp (τ : ℍ) (u : ℂ) :
    jacobiGeneratorA τ u =
      jacobiGeneratorACusp (exp (2 * π * I * u)) (exp (π * I * (τ : ℂ))) := by
  rw [jacobiGeneratorA, jacobiCharacteristic_half_eq, elliptic_exp_shift_half,
    ModularForm.eta]
  unfold ModularForm.eta_q
  rw [qParam_eq_sq_exp]
  change -(_ * halfCharacteristicAnalytic _ _) ^ 2 / (_ * etaProductAnalytic _) ^ 6 = _
  rw [jacobiGeneratorACusp, mul_pow, mul_pow, ← exp_natCast_mul, ← exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * (π * I * ((τ : ℂ) / 4 + (u + 1 / 2))) =
    6 * (2 * π * I * (τ : ℂ) / 24) + (2 * π * I * u + π * I) by ring,
    exp_add, exp_add, exp_pi_mul_I]
  rw [show (-(exp (6 * (2 * π * I * (τ : ℂ) / 24)) * (exp (2 * π * I * u) * -1) *
        halfCharacteristicAnalytic (-exp (2 * π * I * u)) (exp (π * I * (τ : ℂ))) ^ 2)) =
      exp (6 * (2 * π * I * (τ : ℂ) / 24)) *
        (exp (2 * π * I * u) *
          halfCharacteristicAnalytic (-exp (2 * π * I * u)) (exp (π * I * (τ : ℂ))) ^ 2)
      by ring]
  have h24 : Function.Periodic.qParam 24 (τ : ℂ) ^ 6 =
      exp (6 * (2 * π * I * (τ : ℂ) / 24)) := by
    rw [Function.Periodic.qParam, ← exp_natCast_mul]
    rfl
  rw [h24, mul_div_mul_left _ _ (exp_ne_zero _)]

/-- The actual even-theta ratios agree exactly with their cusp expression. -/
theorem jacobiGeneratorB_eq_cusp (τ : ℍ) (u : ℂ) :
    jacobiGeneratorB τ u =
      jacobiGeneratorBCusp (exp (2 * π * I * u)) (exp (π * I * (τ : ℂ))) := by
  rw [jacobiGeneratorB_eq, jacobiGeneratorBCusp, jacobiCharacteristic_half_eq,
    jacobiCharacteristic_half_eq, jacobiCharacteristic_zero_eq,
    jacobiCharacteristic_zero_eq, jacobiCharacteristic_zero_eq, jacobiCharacteristic_zero_eq]
  simp only [elliptic_exp_shift_half, add_zero, mul_zero, exp_zero, zero_add]
  rw [show π * I * ((τ : ℂ) / 4 + u) = π * I * ((τ : ℂ) / 4) + π * I * u by ring,
    exp_add, mul_assoc, mul_div_mul_left _ _ (exp_ne_zero _), mul_div_assoc, mul_pow,
    ← exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * π * I * (1 / 2) = π * I by ring, exp_pi_mul_I,
    show (2 : ℂ) * (π * I * u) = 2 * π * I * u by ring]

section Jets

/-- The `t`-jet through degree eight. -/
noncomputable def jacobiJet9 : PowerSeries ℂ →+*
    PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ 9} :=
  Ideal.Quotient.mk _

/-- Equality of `t`-jets means equality of all coefficients below nine. -/
theorem jacobiJet9_eq_iff (f g : PowerSeries ℂ) :
    jacobiJet9 f = jacobiJet9 g ↔ ∀ n < 9, f.coeff n = g.coeff n := by
  rw [jacobiJet9, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

@[simp] private theorem jacobiJet9_X_pow_nine :
    jacobiJet9 PowerSeries.X ^ 9 = 0 := by
  rw [← map_pow, jacobiJet9, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem jacobiJet9_X_sq_pow_five : (jacobiJet9 PowerSeries.X ^ 2) ^ 5 = 0 := by
  rw [← pow_mul, show (2 : ℕ)*5 = 9+1 by decide, pow_add, jacobiJet9_X_pow_nine, zero_mul]

/-- Substitution `q = t²` descends from the `q^5` quotient to the `t^9` quotient. -/
noncomputable def jacobiJetExpand :
    (PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ)^5}) →+*
      PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ)^9} :=
  Ideal.Quotient.lift _ (jacobiJet9.comp (PowerSeries.expand 2 (by decide)).toRingHom) <| by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    simp [RingHom.comp_apply, map_mul, map_pow, jacobiJet9_X_sq_pow_five]

@[simp] theorem jacobiJetExpand_apply (f : PowerSeries ℂ) :
    jacobiJetExpand (jacobiJet5 ℂ f) = jacobiJet9 (PowerSeries.expand 2 (by decide) f) := by
  rw [jacobiJetExpand, jacobiJet5, Ideal.Quotient.lift_mk]
  rfl

private theorem complexTaylor_constant (c : ℂ) :
    complexTaylor (fun _ ↦ c) = PowerSeries.C c := by
  simpa using complexTaylor_eval (Polynomial.C c)

private theorem complexTaylor_at_zero (f : ℂ → ℂ) :
    (complexTaylor f).constantCoeff = f 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem jet9_unit {f : ℂ → ℂ} (h : f 0 ≠ 0) :
    IsUnit (jacobiJet9 (complexTaylor f)) :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr <| isUnit_iff_ne_zero.mpr <|
    (complexTaylor_at_zero f).symm ▸ h).map jacobiJet9

/-- Multiplying the Taylor series of an analytic quotient by its denominator
recovers the numerator whenever the denominator is nonzero at the origin. -/
theorem complexTaylor_div_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
    complexTaylor (fun x ↦ f x / g x) * complexTaylor g = complexTaylor f := by
  rw [← complexTaylor_mul (hf.fun_div hg h0) hg]
  apply complexTaylor_eq_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually_ne h0] with t ht
  exact div_mul_cancel₀ _ ht

private theorem integralCharacteristic_jet9 {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let t := jacobiJet9 PowerSeries.X
    let z := jacobiJet9 (PowerSeries.C ζ)
    let zi := jacobiJet9 (PowerSeries.C ζ⁻¹)
    jacobiJet9 (complexTaylor (integralCharacteristicAnalytic ζ)) = jacobiIntegral8 t (z + zi) := by
  let X : PowerSeries ℂ := PowerSeries.X
  let C := PowerSeries.C (R := ℂ)
  dsimp only
  have h := (jacobiJet9_eq_iff _ _).mpr (fun n hn ↦ coeff_integralCharacteristicAnalytic hζ hn)
  rw [h]
  have hζ' : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (by intro h; simp [h] at hζ)
  rw [show ζ ^ 2 + ζ⁻¹ ^ 2 = (ζ + ζ⁻¹)^2 - 2 by linear_combination -2*hζ']
  simp only [map_add, map_mul, map_pow, map_one, pow_one, jacobiIntegral8, map_sub, map_ofNat]

private theorem halfCharacteristic_jet9 {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let t := jacobiJet9 PowerSeries.X
    let z := jacobiJet9 (PowerSeries.C ζ)
    let zi := jacobiJet9 (PowerSeries.C ζ⁻¹)
    jacobiJet9 (complexTaylor (halfCharacteristicAnalytic ζ)) =
      (1 + zi) * jacobiHalf4 (t ^ 2) (z + zi) := by
  dsimp only
  have h := (jacobiJet9_eq_iff _ _).mpr (fun n hn ↦ coeff_halfCharacteristicAnalytic hζ hn)
  rw [h]
  have hζ' : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (by intro h; simp [h] at hζ)
  have hz := congrArg (jacobiJet9.comp PowerSeries.C) hζ'
  simp only [map_mul, map_one, RingHom.comp_apply] at hz
  simp only [map_add, map_one, map_mul, map_pow, pow_zero, mul_one]
  simpa only [pow_mul, show (6 : ℕ) = 2 * 3 by decide] using jacobiHalf4_factor
    (jacobiJet9 PowerSeries.X ^ 2) (jacobiJet9 (PowerSeries.C ζ))
    (jacobiJet9 (PowerSeries.C ζ⁻¹)) hz

private theorem etaProduct_sq_analytic : AnalyticAt ℂ (fun t ↦ etaProductAnalytic (t ^ 2)) 0 := by
  have h : AnalyticAt ℂ etaProductAnalytic ((0 : ℂ) ^ 2) := by
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  exact AnalyticAt.comp (f := fun t : ℂ ↦ t ^ 2) h
    (show AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 by fun_prop)

private theorem etaProduct_sq_jet9 :
    jacobiJet9 (complexTaylor (fun t ↦ etaProductAnalytic (t ^ 2))) =
      jacobiEta4 (jacobiJet9 PowerSeries.X ^ 2) := by
  have hη : jacobiEulerAnalytic 1 = etaProductAnalytic := by
    funext q
    simp [jacobiEulerAnalytic, etaProductAnalytic]
  have h := congrArg jacobiJetExpand (jacobiEulerAnalytic_jet5 1)
  rw [hη] at h
  simp only [jacobiJetExpand_apply, map_prod, map_sub, map_one, map_pow, one_mul,
    PowerSeries.expand_X, complexTaylor_etaProductAnalytic] at h
  rw [complexTaylor_etaProductAnalytic_pow 2 (by decide), h,
    jacobiEta4_eq_prod jacobiJet9_X_sq_pow_five]

private theorem etaProduct_sq_zero : etaProductAnalytic 0 = 1 := by
  simp [etaProductAnalytic]

private theorem halfCharacteristic_one_zero : halfCharacteristicAnalytic 1 0 = 2 := by
  have h := coeff_halfCharacteristicAnalytic (show ‖(1 : ℂ)‖ = 1 by simp) (n := 0) (by decide)
  simpa [coeff_complexTaylor, PowerSeries.coeff_X_pow, one_add_one_eq_two] using h

private theorem integralCharacteristic_zero (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    integralCharacteristicAnalytic ζ 0 = 1 := by
  have h := coeff_integralCharacteristicAnalytic hζ (n := 0) (by decide)
  simpa [coeff_complexTaylor, PowerSeries.coeff_X_pow] using h

/-- The cusp expression for the odd-theta generator is analytic at `t = 0`. -/
theorem analyticAt_jacobiGeneratorACusp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    AnalyticAt ℂ (jacobiGeneratorACusp ζ) 0 := by
  unfold jacobiGeneratorACusp
  have h := analyticAt_halfCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  exact (analyticAt_const.fun_mul (h.fun_pow 2)).fun_div (etaProduct_sq_analytic.fun_pow 6)
    (by simp [etaProduct_sq_zero])

/-- The cusp expression for the theta-null ratios is analytic at `t = 0`. -/
theorem analyticAt_jacobiGeneratorBCusp {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    AnalyticAt ℂ (jacobiGeneratorBCusp ζ) 0 := by
  unfold jacobiGeneratorBCusp
  have hh := analyticAt_halfCharacteristicAnalytic hζ
  have hh1 := analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)
  have hi := analyticAt_integralCharacteristicAnalytic hζ
  have hni := analyticAt_integralCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  have hi1 := analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp)
  have hni1 := analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp)
  exact analyticAt_const.fun_mul <| ((analyticAt_const.fun_mul
    ((hh.fun_div hh1 (by rw [halfCharacteristic_one_zero]; norm_num)).fun_pow 2)).fun_add
    ((hi.fun_div hi1 (by simp [integralCharacteristic_zero])).fun_pow 2)).fun_add
    ((hni.fun_div hni1 (by simp [integralCharacteristic_zero])).fun_pow 2)

/-- The fourth-order `q = t²` jet of the actual odd-theta generator. -/
theorem jacobiGeneratorA_jet9 {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let q := jacobiJet9 PowerSeries.X ^ 2
    let z := jacobiJet9 (PowerSeries.C ζ)
    let zi := jacobiJet9 (PowerSeries.C ζ⁻¹)
    jacobiJet9 (complexTaylor (jacobiGeneratorACusp ζ)) = (z + zi - 2) * jacobiProduct4 q z zi := by
  dsimp only
  let C := jacobiJet9.comp (PowerSeries.C (R := ℂ))
  let q := jacobiJet9 PowerSeries.X ^ 2
  let E := complexTaylor (fun t ↦ etaProductAnalytic (t ^ 2))
  have hu := jet9_unit (f := fun t ↦ etaProductAnalytic (t ^ 2)) (by simp [etaProduct_sq_zero])
  have hE : jacobiJet9 E = jacobiEta4 q := etaProduct_sq_jet9
  have hz' : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (by intro h; simp [h] at hζ)
  have hz : C ζ * C ζ⁻¹ = 1 := by rw [← map_mul, hz', map_one]
  apply (hu.pow 6).mul_right_cancel
  have hah := analyticAt_halfCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  have ht := complexTaylor_div_mul (f := fun t ↦ ζ * halfCharacteristicAnalytic (-ζ) t ^ 2)
      (analyticAt_const.fun_mul (hah.fun_pow 2))
      (etaProduct_sq_analytic.fun_pow 6) (by simp [etaProduct_sq_zero])
  rw [complexTaylor_mul analyticAt_const (hah.fun_pow 2), complexTaylor_constant,
    complexTaylor_pow hah, complexTaylor_pow etaProduct_sq_analytic] at ht
  have htJ := congrArg jacobiJet9 ht
  simp only [map_mul, map_pow] at htJ
  change jacobiJet9 (complexTaylor (jacobiGeneratorACusp ζ)) * jacobiJet9 E ^ 6 = _ at htJ
  rw [htJ, halfCharacteristic_jet9 (by simpa using hζ : ‖-ζ‖ = 1), hE]
  change C ζ * ((1+C (-ζ)⁻¹) * jacobiHalf4 q (C (-ζ)+C (-ζ)⁻¹)) ^ 2 =
    (C ζ + C ζ⁻¹ - 2) * jacobiProduct4 q (C ζ) (C ζ⁻¹) * jacobiEta4 q ^ 6
  rw [inv_neg, map_neg, map_neg, ← neg_add, jacobiHalf4_eta_mul jacobiJet9_X_sq_pow_five,
    jacobiProduct4_eq_ratio_sq jacobiJet9_X_sq_pow_five hz (hE ▸ hu)]
  simp only [mul_pow, ← pow_mul]
  linear_combination (C ζ⁻¹-2) * jacobiRatio4 q (C ζ+C ζ⁻¹) ^ 2 * jacobiEta4 q ^ 6 * hz

/-- The fourth-order `q = t²` jet of the actual even-theta ratios. -/
theorem jacobiGeneratorB_jet9 {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let q := jacobiJet9 PowerSeries.X ^ 2
    let z := jacobiJet9 (PowerSeries.C ζ)
    let zi := jacobiJet9 (PowerSeries.C ζ⁻¹)
    let p := jacobiProduct4 q z zi
    let a := (z + zi - 2) * p
    jacobiJet9 (complexTaylor (jacobiGeneratorBCusp ζ)) =
      a + 12 * (p + a * jacobiWeierstrassTail4 q z zi) := by
  dsimp only
  let J := jacobiJet9
  let C := J.comp (PowerSeries.C (R := ℂ))
  let t := J PowerSeries.X
  let q := t ^ 2
  let s := C ζ + C ζ⁻¹
  let h := jacobiHalf4 q
  let i := jacobiIntegral8 t
  let R (f g : ℂ → ℂ) := J (complexTaylor (fun t ↦ f t / g t)) ^ 2
  let H := halfCharacteristicAnalytic
  let I := integralCharacteristicAnalytic
  let HJ := J (complexTaylor (H 1))
  let IJ := J (complexTaylor (I 1))
  let KJ := J (complexTaylor (I (-1)))
  have huH : IsUnit HJ := jet9_unit (by
    change halfCharacteristicAnalytic 1 0 ≠ 0
    rw [halfCharacteristic_one_zero]
    norm_num)
  have huI : IsUnit IJ := jet9_unit (by simp [I, integralCharacteristic_zero])
  have huK : IsUnit KJ := jet9_unit (by simp [I, integralCharacteristic_zero])
  have huE := jet9_unit (f := fun t ↦ etaProductAnalytic (t ^ 2)) (by simp [etaProduct_sq_zero])
  have hz' : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ (by intro h; simp [h] at hζ)
  have hz : C ζ * C ζ⁻¹ = 1 := by rw [← map_mul, hz', map_one]
  have hH := analyticAt_halfCharacteristicAnalytic hζ
  have hH1 := analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp)
  have hI := analyticAt_integralCharacteristicAnalytic hζ
  have hK := analyticAt_integralCharacteristicAnalytic (ζ := -ζ) (by simpa using hζ)
  have hI1 := analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp)
  have hK1 := analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp)
  have h0H : halfCharacteristicAnalytic 1 0 ≠ 0 := by rw [halfCharacteristic_one_zero]; norm_num
  have h0I : I 1 0 ≠ 0 := by simp [I, integralCharacteristic_zero]
  have h0K : I (-1) 0 ≠ 0 := by simp [I, integralCharacteristic_zero]
  have hR {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) :
      R f g * J (complexTaylor g) ^ 2 = J (complexTaylor f) ^ 2 := by
    unfold R
    rw [← mul_pow, ← map_mul, complexTaylor_div_mul hf hg h0]
  have hval : J (complexTaylor (jacobiGeneratorBCusp ζ)) =
      4 * (C ζ * R (H ζ) (H 1) + R (I ζ) (I 1) + R (I (-ζ)) (I (-1))) := by
    unfold jacobiGeneratorBCusp
    let f := fun t ↦ ζ * (H ζ t / H 1 t) ^ 2
    let g := fun t ↦ (I ζ t / I 1 t) ^ 2
    let k := fun t ↦ (I (-ζ) t / I (-1) t) ^ 2
    have hf : AnalyticAt ℂ f 0 := analyticAt_const.fun_mul ((hH.fun_div hH1 h0H).fun_pow 2)
    have hg : AnalyticAt ℂ g 0 := (hI.fun_div hI1 h0I).fun_pow 2
    have hk : AnalyticAt ℂ k 0 := (hK.fun_div hK1 h0K).fun_pow 2
    change J (complexTaylor (fun t ↦ 4 * (f t + g t + k t))) = _
    rw [complexTaylor_mul (analyticAt_const (v := (4 : ℂ))) ((hf.fun_add hg).fun_add hk),
      complexTaylor_constant, complexTaylor_add (hf.fun_add hg) hk, complexTaylor_add hf hg,
      complexTaylor_pow (hI.fun_div hI1 h0I), complexTaylor_pow (hK.fun_div hK1 h0K)]
    erw [complexTaylor_mul (analyticAt_const (v := ζ)) ((hH.fun_div hH1 h0H).fun_pow 2),
      complexTaylor_pow (hH.fun_div hH1 h0H), complexTaylor_constant]
    simp only [J, C, R, H, I, RingHom.comp_apply, map_mul, map_add, map_pow, map_ofNat]
  have hdenH : HJ = 2 * h 2 := by
    change J (complexTaylor (H 1)) = _
    rw [halfCharacteristic_jet9 (by simp : ‖(1 : ℂ)‖ = 1)]
    simp only [inv_one, map_one, one_add_one_eq_two, h, q, t, J]
  have hdenI : IJ = i 2 := by
    change J (complexTaylor (I 1)) = _
    rw [integralCharacteristic_jet9 (by simp : ‖(1 : ℂ)‖ = 1)]
    simp only [inv_one, map_one, one_add_one_eq_two, i, t, J]
  have hdenK : KJ = i (-2) := by
    change J (complexTaylor (I (-1))) = _
    rw [integralCharacteristic_jet9 (by simp : ‖(-1 : ℂ)‖ = 1)]
    simp only [inv_neg, inv_one, map_neg, map_one, ← neg_add, one_add_one_eq_two, i, t, J]
  have hnumH : J (complexTaylor (H ζ)) = (1 + C ζ⁻¹) * h s := halfCharacteristic_jet9 hζ
  have hnumI : J (complexTaylor (I ζ)) = i s := integralCharacteristic_jet9 hζ
  have hnumK : J (complexTaylor (I (-ζ))) = i (-s) := by
    rw [integralCharacteristic_jet9 (by simpa using hζ : ‖-ζ‖ = 1)]
    change i (C (-ζ) + C (-ζ)⁻¹) = _
    rw [inv_neg, map_neg, map_neg, ← neg_add]
  have hBH : R (H ζ) (H 1) * HJ ^ 2 = ((1 + C ζ⁻¹) * h s) ^ 2 :=
    (hR hH hH1 h0H).trans (congrArg (· ^ 2) hnumH)
  have hBI : R (I ζ) (I 1) * IJ ^ 2 = i s ^ 2 :=
    (hR hI hI1 h0I).trans (congrArg (· ^ 2) hnumI)
  have hBK : R (I (-ζ)) (I (-1)) * KJ ^ 2 = i (-s) ^ 2 :=
    (hR hK hK1 h0K).trans (congrArg (· ^ 2) hnumK)
  change J (complexTaylor (jacobiGeneratorBCusp ζ)) =
    (s - 2) * jacobiProduct4 q (C ζ) (C ζ⁻¹) +
      12 * (jacobiProduct4 q (C ζ) (C ζ⁻¹) +
        (s - 2) * jacobiProduct4 q (C ζ) (C ζ⁻¹) * jacobiWeierstrassTail4 q (C ζ) (C ζ⁻¹))
  rw [hval, jacobiTailSym4_eq _ _ _ hz,
    jacobiProduct4_eq_ratio_sq jacobiJet9_X_sq_pow_five hz (etaProduct_sq_jet9 ▸ huE)]
  have hr : (s - 2) * jacobiRatio4 q s ^ 2 +
      12 * (jacobiRatio4 q s ^ 2 + (s - 2) * jacobiRatio4 q s ^ 2 * jacobiTailSym4 q s) =
    jacobiRatio4 q s ^ 2 * (s + 10 + 12 * (s - 2) * jacobiTailSym4 q s) := by ring
  rw [hr]
  apply (((huH.pow 2).mul ((huI.pow 2).mul (huK.pow 2)))).mul_right_cancel
  calc
    _ = 4 * (C ζ * (R (H ζ) (H 1) * HJ ^ 2) * (IJ ^ 2 * KJ ^ 2) +
          (R (I ζ) (I 1) * IJ ^ 2 * KJ ^ 2 + R (I (-ζ)) (I (-1)) * KJ ^ 2 * IJ ^ 2) * HJ ^ 2) := by
      ring
    _ = 4 * ((s + 2) * h s ^ 2 * (i 2 ^ 2 * i (-2) ^ 2) +
        4 * (i s ^ 2 * i (-2) ^ 2 + i (-s) ^ 2 * i 2 ^ 2) * h 2 ^ 2) := by
      rw [hBH, hBI, hBK, hdenH, hdenI, hdenK]
      dsimp only [s]
      linear_combination 4 * (2 + C ζ⁻¹) * h s ^ 2 * (i 2 ^ 2 * i (-2) ^ 2) * hz
    _ = _ := by
      rw [hdenH, hdenI, hdenK]
      have hB := jacobiGeneratorB_den_mul jacobiJet9_X_pow_nine s
      change (s + 2)*h s^2*(i 2^2*i (-2)^2) +
        4*(i s^2*i (-2)^2 + i (-s)^2*i 2^2)*h 2^2 =
        jacobiRatio4 q s^2 * (s+10+12*(s-2)*jacobiTailSym4 q s) *
          (h 2^2 * (i 2^2*i (-2)^2)) at hB
      linear_combination 4 * hB

end Jets

end NewmanParity
