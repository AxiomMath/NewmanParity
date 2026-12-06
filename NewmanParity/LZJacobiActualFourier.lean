module

public import NewmanParity.LZJacobiGeneratorJet
public import NewmanParity.ZagierJacobiSix
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Tactic.Ring

/-!
# Fourier coefficients of the actual index-six Jacobi form

The width-one cusp expansion in `τ` is computed from the actual theta
ratios, with an auxiliary coordinate `t` whose square is `q`. On the circle
of real elliptic arguments we identify its first five Taylor coefficients
with the explicit expression used in the finite parity calculation.
-/

public section

open Complex UpperHalfPlane ModularForm Filter MeasureTheory
open scoped Topology Real CongruenceSubgroup MatrixGroups

namespace NewmanParity

set_option maxHeartbeats 800000 in
-- The coefficient-wise change of index elaborates several formal power series coercions.
theorem complexTaylor_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    complexTaylor (fun t ↦ f (t ^ 2)) = PowerSeries.expand 2 (by decide) (complexTaylor f) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    ((PowerSeries.expand 2 (by decide) (complexTaylor f)).coeff ·)
  have ht := (hasFPowerSeriesAt_iff.mp hf.hasFPowerSeriesAt)
  have hpow : Tendsto (fun t : ℂ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := by fun_prop
    simpa using h.tendsto
  have hmul : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro m n h
    change 2 * m = 2 * n at h
    omega
  have h : HasFPowerSeriesAt (fun t ↦ f (t ^ 2)) p 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [hpow.eventually ht] with t ht'
    let c (n : ℕ) := (t ^ 2) ^ n * (complexTaylor f).coeff n
    have hs : HasSum c (f (t ^ 2)) := by
      simpa only [c, coeff_complexTaylor, FormalMultilinearSeries.coeff_ofScalars,
        zero_add, smul_eq_mul] using ht'
    have hsum := (hasSum_extend_zero (f := c) hmul).mpr hs
    simp only [zero_add]
    refine hsum.congr_fun (fun n ↦ ?_)
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [Function.Injective.extend_apply hmul,
        FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_expand_mul]
      simp only [c, ← pow_mul, smul_eq_mul]
    · have hr : n ∉ Set.range (fun m : ℕ ↦ 2*m) := by
        rintro ⟨m, rfl⟩
        exact hn (dvd_mul_right 2 m)
      rw [Function.extend_apply' _ _ _ hr, FormalMultilinearSeries.coeff_ofScalars,
        PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, smul_zero]
      rfl
  ext n
  have he := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  simpa only [p, coeff_complexTaylor, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) he

/-- The actual index-six Jacobi form in the cusp coordinate `t = exp(πiτ)`.
The fixed elliptic variable is `ζ = exp(2πiu)`. -/
@[expose] noncomputable def zagierJacobiSixCuspT (ζ t : ℂ) : ℂ :=
  zagierJacobiSixNumerator (jacobiGeneratorACusp ζ t) (jacobiGeneratorBCusp ζ t)
    (cuspFunction 1 E₄ (t ^ 2)) (cuspFunction 1 E₆ (t ^ 2)) / 12^5

private theorem analyticAt_cuspSq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun t ↦ f (t ^ 2)) 0 := by
  have hf' : AnalyticAt ℂ f ((0 : ℂ) ^ 2) := by simpa using hf
  exact AnalyticAt.comp (f := fun t : ℂ ↦ t ^ 2) hf'
    (show AnalyticAt ℂ (fun t : ℂ ↦ t ^ 2) 0 by fun_prop)

private theorem analyticAt_zagierJacobiSixCuspT {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    AnalyticAt ℂ (zagierJacobiSixCuspT ζ) 0 := by
  have ha := analyticAt_jacobiGeneratorACusp hζ
  have hb := analyticAt_jacobiGeneratorBCusp hζ
  have hE := analyticAt_cuspSq
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
  have hF := analyticAt_cuspSq
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL)
  unfold zagierJacobiSixCuspT zagierJacobiSixNumerator
  exact AnalyticAt.fun_div (by fun_prop) analyticAt_const (by norm_num)

private theorem zagierJacobiSix_eq_cuspT (τ : ℍ) (u : ℂ) :
    zagierJacobiSix τ u = zagierJacobiSixCuspT (exp (2 * π * I * u))
      (Function.Periodic.qParam 2 (τ : ℂ)) := by
  have hq : Function.Periodic.qParam 2 (τ : ℂ) ^ 2 = Function.Periodic.qParam 1 (τ : ℂ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hq' : Function.Periodic.qParam 2 (τ : ℂ) = exp (π * I * (τ : ℂ)) := by
    rw [Function.Periodic.qParam]
    congr 1
    push_cast
    ring
  rw [zagierJacobiSix, zagierJacobiSixCuspT, hq,
    SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero,
    SlashInvariantFormClass.eq_cuspFunction E₆ τ one_mem_strictPeriods_SL one_ne_zero,
    hq', jacobiGeneratorA_eq_cusp, jacobiGeneratorB_eq_cusp]

private noncomputable def jacobiSqrt (q : ℂ) :=
  if q = 0 then 0 else Function.Periodic.qParam 2 (Function.Periodic.invQParam 1 q)

private theorem jacobiSqrt_sq (q : ℂ) : jacobiSqrt q ^ 2 = q := by
  by_cases hq : q = 0
  · simp [jacobiSqrt, hq]
  · rw [jacobiSqrt, ite_eq_right hq]
    conv_rhs => rw [← Function.Periodic.qParam_right_inv one_ne_zero hq]
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← exp_natCast_mul]
    congr 1
    push_cast
    ring

private theorem jacobiSqrt_tendsto : Tendsto jacobiSqrt (𝓝 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hn (q : ℂ) : ‖jacobiSqrt q‖ = Real.sqrt ‖q‖ := by
    calc
      ‖jacobiSqrt q‖ = Real.sqrt (‖jacobiSqrt q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [← norm_pow, jacobiSqrt_sq q]
  simp_rw [hn]
  have h : ContinuousAt (fun x : ℂ ↦ Real.sqrt ‖x‖) 0 :=
    Real.continuous_sqrt.continuousAt.comp continuous_norm.continuousAt
  simpa using h.tendsto

/-- The natural cusp coordinate `q` is the square of the theta coordinate `t`. -/
theorem zagierJacobiSixCusp_eq_sq {u : ℂ} (hu : ‖exp (2 * π * I * u)‖ = 1) :
    (fun t ↦ cuspFunction 1 (fun τ ↦ zagierJacobiSix τ u) (t ^ 2)) =ᶠ[𝓝 (0 : ℂ)]
      zagierJacobiSixCuspT (exp (2 * π * I * u)) := by
  let f := fun τ : ℍ ↦ zagierJacobiSix τ u
  let g := zagierJacobiSixCuspT (exp (2 * π * I * u))
  have hper : Function.Periodic (f ∘ ofComplex) 1 := by
    apply UpperHalfPlane.periodic_comp_ofComplex
    intro τ
    simpa only [f, modular_T_smul] using zagierJacobiSix_translate τ u
  have ht (t : ℂ) (ht : ‖t‖ < 1) (ht' : t ≠ 0) : cuspFunction 1 f (t ^ 2) = g t := by
    let τ : ℍ := ⟨_, Function.Periodic.im_invQParam_pos_of_norm_lt_one
      (by norm_num : (0 : ℝ) < 2) ht ht'⟩
    have h : Function.Periodic.qParam 2 (τ : ℂ) = t :=
      Function.Periodic.qParam_right_inv (by norm_num) ht'
    have hs : Function.Periodic.qParam 1 (τ : ℂ) = t ^ 2 := by
      rw [← h, Function.Periodic.qParam, Function.Periodic.qParam, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [← hs, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper]
    simpa only [f, g, h] using zagierJacobiSix_eq_cuspT τ u
  have h0 : cuspFunction 1 f 0 = g 0 := by
    change Function.Periodic.cuspFunction 1 (f ∘ ofComplex) 0 = _
    rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    apply Tendsto.limUnder_eq
    apply (((analyticAt_zagierJacobiSixCuspT hu).continuousAt.tendsto.comp
      jacobiSqrt_tendsto).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq
    have hn : q ≠ 0 := hq.1
    have hn1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq.2
    have ht0 : jacobiSqrt q ≠ 0 := by
      intro h
      exact hn ((jacobiSqrt_sq q).symm.trans (by simp [h]))
    have ht1 : ‖jacobiSqrt q‖ < 1 := by
      rw [jacobiSqrt, ite_eq_right hn]
      exact Function.Periodic.norm_qParam_lt_one (by norm_num)
        (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hn1 hn)
    change g (jacobiSqrt q) = cuspFunction 1 f q
    conv_rhs => rw [← jacobiSqrt_sq q]
    rw [ht (jacobiSqrt q) ht1 ht0]
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t h
  rcases eq_or_ne t 0 with rfl | hne
  · simpa using h0
  exact ht t (by simpa [Metric.mem_ball, dist_zero_right] using h) hne

private theorem analyticAt_of_comp_sq {f g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (heq : (fun t ↦ f (t ^ 2)) =ᶠ[𝓝 (0 : ℂ)] g) : AnalyticAt ℂ f 0 := by
  let c (n : ℕ) := (complexTaylor g).coeff n
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ c (2 * n))
  refine ⟨p, hasFPowerSeriesAt_iff.mpr ?_⟩
  have hsum : ∀ᶠ t in 𝓝 (0 : ℂ), HasSum (fun n ↦ t ^ n * c n) (g t) := by
    have h := hasFPowerSeriesAt_iff.mp hg.hasFPowerSeriesAt
    simpa only [c, smul_eq_mul, coeff_complexTaylor, FormalMultilinearSeries.coeff_ofScalars,
      zero_add] using h
  have hneg : Tendsto (fun q ↦ -jacobiSqrt q) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using jacobiSqrt_tendsto.neg
  filter_upwards [jacobiSqrt_tendsto.eventually hsum, hneg.eventually hsum,
    jacobiSqrt_tendsto.eventually heq, hneg.eventually heq] with q hs hs' he he'
  have h2 : (-jacobiSqrt q) ^ 2 = q := by rw [neg_sq, jacobiSqrt_sq]
  change f (jacobiSqrt q ^ 2) = g (jacobiSqrt q) at he
  change f ((-jacobiSqrt q) ^ 2) = g (-jacobiSqrt q) at he'
  rw [jacobiSqrt_sq] at he
  rw [h2] at he'
  rw [← he] at hs
  rw [← he'] at hs'
  have havg := (hs.add hs').div_const 2
  rw [← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at havg
  have hm : Function.Injective (fun n : ℕ ↦ 2 * n) := by
    intro m n h
    change 2 * m = 2 * n at h
    omega
  simp only [zero_add, p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
  apply (hasSum_extend_zero hm).mp
  refine havg.congr_fun (fun n ↦ ?_)
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [Function.Injective.extend_apply hm, pow_mul, pow_mul, jacobiSqrt_sq, h2]
    ring
  · have hr : n ∉ Set.range (fun m : ℕ ↦ 2 * m) := by
      rintro ⟨m, rfl⟩
      exact hn (dvd_mul_right 2 m)
    have ho : Odd n := Nat.not_even_iff_odd.mp (fun h ↦ hn (even_iff_two_dvd.mp h))
    rw [Function.extend_apply' _ _ _ hr, Odd.neg_pow ho, neg_mul, add_neg_cancel, zero_div]
    rfl

/-- At a real elliptic argument, the actual Jacobi form is holomorphic in the
ordinary cusp coordinate `q = exp(2πiτ)`. -/
theorem analyticAt_zagierJacobiSixCusp {u : ℂ} (hu : ‖exp (2 * π * I * u)‖ = 1) :
    AnalyticAt ℂ (cuspFunction 1 (fun τ ↦ zagierJacobiSix τ u)) 0 :=
  analyticAt_of_comp_sq (analyticAt_zagierJacobiSixCuspT hu) (zagierJacobiSixCusp_eq_sq hu)

private theorem zagierJacobiSixCuspT_jet9 {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let q := jacobiJet9 PowerSeries.X ^ 2
    let z := jacobiJet9 (PowerSeries.C ζ)
    let zi := jacobiJet9 (PowerSeries.C ζ⁻¹)
    jacobiJet9 (complexTaylor (fun t ↦ 3 * zagierJacobiSixCuspT ζ t)) =
      zagierJacobiSixIntegral4 q z zi := by
  dsimp only
  let J := jacobiJet9
  let T := J.comp complexTaylorRing
  let a : analyticAtZeroSubring := ⟨_, analyticAt_jacobiGeneratorACusp hζ⟩
  let b : analyticAtZeroSubring := ⟨_, analyticAt_jacobiGeneratorBCusp hζ⟩
  have he := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hf := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  let E : analyticAtZeroSubring := ⟨_, analyticAt_cuspSq he⟩
  let F : analyticAtZeroSubring := ⟨_, analyticAt_cuspSq hf⟩
  let N := zagierJacobiSixNumerator a b E F
  let n := 3 * N * analyticConst (((12 : ℂ)^5)⁻¹)
  have hval : n.val = fun t ↦ 3 * zagierJacobiSixCuspT ζ t := by
    funext t
    let ev : analyticAtZeroSubring →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp
      analyticAtZeroSubring.subtype
    have hc (c : ℂ) : ev (analyticConst c) = c := rfl
    have ha : ev a = jacobiGeneratorACusp ζ t := rfl
    have hb : ev b = jacobiGeneratorBCusp ζ t := rfl
    have hE : ev E = cuspFunction 1 E₄ (t ^ 2) := rfl
    have hF : ev F = cuspFunction 1 E₆ (t ^ 2) := rfl
    change ev n = _
    simp only [n, N, map_zagierJacobiSixNumerator, map_mul, map_ofNat,
      hc, ha, hb, hE, hF, zagierJacobiSixCuspT, div_eq_mul_inv, mul_assoc]
  rw [← hval]
  change T n = _
  have hunit : IsUnit (12^5 : PowerSeries ℂ ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℂ)^9}) := by
    have hu : IsUnit ((12 : ℂ)^5) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_pow, map_ofNat] using hu.map (J.comp PowerSeries.C)
  apply hunit.mul_right_cancel
  have hconst (c : ℂ) : T (analyticConst c) = J (PowerSeries.C c) :=
    congrArg J (complexTaylorRing_const c)
  have h12 : J (PowerSeries.C ((12 : ℂ)^5)) = 12^5 := by simp only [map_pow, map_ofNat]
  have hinv : J (PowerSeries.C (((12 : ℂ)^5)⁻¹)) * 12^5 = 1 := by
    rw [← h12, ← map_mul, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, map_one]
  rw [show T n = 3 * T N * (J (PowerSeries.C (((12 : ℂ)^5)⁻¹))) by
    simp only [n, map_mul, map_ofNat, hconst], mul_assoc, hinv, mul_one]
  let q := J PowerSeries.X ^ 2
  let z := J (PowerSeries.C ζ)
  let zi := J (PowerSeries.C ζ⁻¹)
  let P := jacobiProduct4 q z zi
  have ha : T a = (z + zi - 2) * P := jacobiGeneratorA_jet9 hζ
  have hb : T b = (z + zi - 2) * P +
      12 * (P + (z + zi - 2) * P * jacobiWeierstrassTail4 q z zi) := jacobiGeneratorB_jet9 hζ
  have hE : T E = 1 + 240 * (q + 9*q^2 + 28*q^3 + 73*q^4) := by
    change J (complexTaylor (fun t ↦ cuspFunction 1 E₄ (t ^ 2))) = _
    rw [complexTaylor_sq he, ← jacobiJetExpand_apply, jacobiE4_jet5]
    simp only [q, J, map_add, map_mul, map_pow, map_one, map_ofNat,
      jacobiJetExpand_apply, PowerSeries.expand_X]
  have hF : T F = 1 - 504 * (q + 33*q^2 + 244*q^3 + 1057*q^4) := by
    change J (complexTaylor (fun t ↦ cuspFunction 1 E₆ (t ^ 2))) = _
    rw [complexTaylor_sq hf, ← jacobiJetExpand_apply, jacobiE6_jet5]
    simp only [q, J, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      jacobiJetExpand_apply, PowerSeries.expand_X]
  rw [show T N = zagierJacobiSixNumerator (T a) (T b) (T E) (T F) from
    map_zagierJacobiSixNumerator _ _ _ _ _, ha, hb, hE, hF,
    mul_comm (zagierJacobiSixIntegral4 _ _ _) (12^5)]
  exact three_mul_zagierJacobiSixNumerator4 q z zi

private theorem jacobiJetExpand_injective : Function.Injective jacobiJetExpand := by
  intro x y h
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  change jacobiJetExpand (jacobiJet5 ℂ f) = jacobiJetExpand (jacobiJet5 ℂ g) at h
  change jacobiJet5 ℂ f = jacobiJet5 ℂ g
  simp only [jacobiJetExpand_apply] at h
  exact (jacobiJet5_eq_iff _ _).mpr fun n hn ↦ by
    have hh := (jacobiJet9_eq_iff _ _).mp h (2 * n) (by omega)
    simpa only [PowerSeries.coeff_expand_mul] using hh

/-- The fifth `q`-jet of the actual index-six Jacobi form, with its
odd denominator cleared. -/
theorem zagierJacobiSix_cusp_jet5 {u : ℂ} (hu : ‖exp (2 * π * I * u)‖ = 1) :
    let ζ := exp (2 * π * I * u)
    jacobiJet5 ℂ (complexTaylor (fun q ↦ 3 * cuspFunction 1 (fun τ ↦ zagierJacobiSix τ u) q)) =
      zagierJacobiSixIntegral4 (jacobiJet5 ℂ PowerSeries.X)
        (jacobiJet5 ℂ (PowerSeries.C ζ)) (jacobiJet5 ℂ (PowerSeries.C ζ⁻¹)) := by
  dsimp only
  apply jacobiJetExpand_injective
  rw [jacobiJetExpand_apply, ← complexTaylor_sq
      ((analyticAt_const (v := (3 : ℂ))).fun_mul (analyticAt_zagierJacobiSixCusp hu)),
    complexTaylor_eq_of_eventuallyEq ((zagierJacobiSixCusp_eq_sq hu).mono
      fun _ ht ↦ congrArg (fun y : ℂ ↦ 3 * y) ht),
    zagierJacobiSixCuspT_jet9 hu, map_zagierJacobiSixIntegral4]
  simp only [jacobiJetExpand_apply, PowerSeries.expand_X, PowerSeries.expand_C, map_pow]

private noncomputable def jacobiFourierMonoid (x : AddCircle (1 : ℝ)) :
    Multiplicative (ℕ × ℤ) →* PowerSeries ℂ where
  toFun i := PowerSeries.X ^ i.toAdd.1 * PowerSeries.C (AddCircle.fourier i.toAdd.2 x)
  map_one' := by change _ ^ (0 : ℕ) * _ = _; simp
  map_mul' i j := by
    change PowerSeries.X ^ (i.toAdd.1 + j.toAdd.1) *
      PowerSeries.C (AddCircle.fourier (i.toAdd.2 + j.toAdd.2) x) = _
    rw [pow_add, AddCircle.fourier_add, map_mul]
    ac_rfl

private noncomputable def jacobiFourierLift (x : AddCircle (1 : ℝ)) :
    JacobiPolynomial ℂ →ₐ[ℂ] PowerSeries ℂ :=
  AddMonoidAlgebra.lift ℂ (PowerSeries ℂ) (ℕ × ℤ) (jacobiFourierMonoid x)

private theorem jacobiFourierLift_monomial (x : AddCircle (1 : ℝ)) (n : ℕ) (r : ℤ) :
    jacobiFourierLift x (jacobiMonomial n r) =
      PowerSeries.X ^ n * PowerSeries.C (AddCircle.fourier r x) := by
  simp only [jacobiFourierLift, jacobiMonomial, AddMonoidAlgebra.lift_single, one_smul]
  rfl

private theorem coeff_jacobiFourierLift (P : JacobiPolynomial ℂ) (n : ℕ) (x : AddCircle (1 : ℝ)) :
    (jacobiFourierLift x P).coeff n =
      ∑ i ∈ P.coeff.support, (if n = i.1 then P.coeff i else 0) * AddCircle.fourier i.2 x := by
  rw [jacobiFourierLift, AddMonoidAlgebra.lift_apply', Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (PowerSeries.C (P.coeff i) *
    (PowerSeries.X ^ i.1 * PowerSeries.C (AddCircle.fourier i.2 x))).coeff n = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow]
  split <;> simp

local instance : Fact (0 < (1 : ℝ)) := ⟨Real.zero_lt_one⟩

private theorem fourierCoeff_jacobiFourierLift (P : JacobiPolynomial ℂ) (n : ℕ) (r : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ (jacobiFourierLift x P).coeff n) r = P.coeff (n, r) := by
  classical
  let f (i : ℕ × ℤ) (x : AddCircle (1 : ℝ)) :=
    (if n = i.1 then P.coeff i else 0) * AddCircle.fourier i.2 x
  have hsum : (fun x ↦ (jacobiFourierLift x P).coeff n) = ∑ i ∈ P.coeff.support, f i := by
    ext x
    simp only [Finset.sum_apply, f, coeff_jacobiFourierLift]
  have hf (i : ℕ × ℤ) : Integrable (f i) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (map_continuous (AddCircle.fourier i.2))) (.of_compactSpace _)
  rw [hsum, AddCircle.fourierCoeff_sum _ _ (fun i _ ↦ hf i), Finset.sum_apply]
  simp only [f, AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier]
  rw [Finset.sum_eq_single (n, r)]
  · simp
  · intro i _ hi
    rcases i with ⟨k, j⟩
    by_cases hk : n = k
    · have hj : j ≠ r := by intro h; exact hi (by simp [← hk, h])
      simp [Ne.symm hj]
    · simp [hk]
  · intro hi
    rw [Finsupp.notMem_support_iff.mp hi]
    simp

/-- The negative first Fourier character is the inverse of the first one. -/
theorem fourier_neg_one (x : AddCircle (1 : ℝ)) :
    AddCircle.fourier (-1) x = (AddCircle.fourier 1 x)⁻¹ := by
  have h := AddCircle.fourier_add (m := (1 : ℤ)) (n := -1) (x := x)
  norm_num only [Int.reduceAdd, AddCircle.fourier_zero] at h
  exact eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h.symm)

/-- The coefficient of `q^n ζ^r` in the actual index-six Jacobi form. The
elliptic variable uses normalized Haar measure on `ℝ/ℤ`; the modular
variable uses the genuine width-one cusp expansion. -/
@[expose] noncomputable def zagierJacobiSixActualCoeff (n : ℕ) (r : ℤ) : ℂ :=
  AddCircle.fourierCoeff (AddCircle.liftIoc (1 : ℝ) 0 (fun x : ℝ ↦
    (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff n)) r

/-- The first five `q`-coefficients of the actual Jacobi function, with
odd denominator cleared, are the exact coefficients of the integral
Laurent polynomial. -/
theorem three_mul_zagierJacobiSixActualCoeff {n : ℕ} (hn : n < 5) (r : ℤ) :
    3 * zagierJacobiSixActualCoeff n r =
      ((zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial ℤ)
        (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, r) : ℂ) := by
  let q : JacobiPolynomial ℤ := jacobiMonomial 1 0
  let z : JacobiPolynomial ℤ := jacobiMonomial 0 1
  let zi : JacobiPolynomial ℤ := jacobiMonomial 0 (-1)
  let P := zagierJacobiSixIntegral4 q z zi
  let ι := Int.castRingHom ℂ
  let G := AddMonoidAlgebra.mapRingHom (ℕ × ℤ) ι
  have hG (k : ℕ) (j : ℤ) : G (jacobiMonomial k j) = jacobiMonomial k j := by
    simp only [G, jacobiMonomial, AddMonoidAlgebra.mapRingHom_single, map_one]
  have hP (x : ℝ) :
      jacobiJet5 ℂ (jacobiFourierLift x (G P)) = jacobiJet5 ℂ (complexTaylor
        (fun q ↦ 3 * cuspFunction 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ)) q)) := by
    let F := (jacobiJet5 ℂ).comp ((jacobiFourierLift (x : AddCircle (1 : ℝ))).toRingHom.comp G)
    change F P = _
    have hm (k : ℕ) (j : ℤ) : F (jacobiMonomial k j) =
        jacobiJet5 ℂ (PowerSeries.X ^ k *
          PowerSeries.C (AddCircle.fourier j (x : AddCircle (1 : ℝ)))) := by
      change jacobiJet5 ℂ (jacobiFourierLift x (G (jacobiMonomial k j))) = _
      rw [hG, jacobiFourierLift_monomial]
    have hζ : AddCircle.fourier 1 (x : AddCircle (1 : ℝ)) = exp (2 * π * I * (x : ℂ)) := by
      rw [AddCircle.fourier_coe_apply]
      simp
    have hu : ‖exp (2 * π * I * (x : ℂ))‖ = 1 := by
      rw [← hζ, AddCircle.fourier_apply, Circle.norm_coe]
    rw [zagierJacobiSix_cusp_jet5 hu, show F P = _ from map_zagierJacobiSixIntegral4 F q z zi]
    simp only [q, z, zi, hm, pow_one, pow_zero, AddCircle.fourier_zero, map_one, mul_one, one_mul,
      fourier_neg_one, hζ]
  change 3 * zagierJacobiSixActualCoeff n r = ι (P.coeff (n, r))
  rw [← AddMonoidAlgebra.coeff_mapRingHom ι, ← fourierCoeff_jacobiFourierLift]
  unfold zagierJacobiSixActualCoeff
  rw [← AddCircle.fourierCoeff_const_mul]
  congr 1
  funext y
  let x := AddCircle.equivIoc (1 : ℝ) 0 y
  have hxy : ((x : ℝ) : AddCircle (1 : ℝ)) = y := AddCircle.coe_equivIoc (a := (0 : ℝ))
  rw [← hxy, AddCircle.liftIoc_coe_apply x.property, (jacobiJet5_eq_iff _ _).mp (hP x) n hn]
  have hu : ‖exp (2 * π * I * (x : ℂ))‖ = 1 := by
    rw [show exp (2 * π * I * (x : ℂ)) = AddCircle.fourier 1 ((x : ℝ) : AddCircle (1 : ℝ)) by
      rw [AddCircle.fourier_coe_apply]; simp, AddCircle.fourier_apply, Circle.norm_coe]
  rw [complexTaylor_mul (analyticAt_const (v := (3 : ℂ))) (analyticAt_zagierJacobiSixCusp hu),
    show complexTaylor (fun _ ↦ (3 : ℂ)) = PowerSeries.C 3 by
      simpa using complexTaylor_eval (Polynomial.C (3 : ℂ)), PowerSeries.coeff_C_mul]
  congr 1
  rw [coeff_complexTaylor, qExpansion_coeff, div_eq_mul_inv, mul_comm]

/-- In the positive trace window of the weight `11/2` Sturm comparison, the
actual index-six Jacobi coefficient has the required parity after clearing
an odd denominator. This theorem does not identify it with a CM trace. -/
theorem zagierJacobiSixActualCoeff_window {d n r : ℕ}
    (hd : 0 < d) (hd65 : d ≤ 65) (hr : r ≤ 6) (hdisc : 24 * n = d + r ^ 2) :
    ∃ a : ℤ, 3 * zagierJacobiSixActualCoeff n r = (a : ℂ) ∧
      a ≡ (if d = 23 then 1 else 0) [ZMOD 2] := by
  have hr2 : r ^ 2 ≤ 36 := Nat.pow_le_pow_left hr 2
  have hn : n < 5 := by omega
  exact ⟨_, three_mul_zagierJacobiSixActualCoeff hn r,
    zagierJacobiSixIntegral4_int_coeff_modTwo hd hd65 hr hdisc⟩

end NewmanParity
