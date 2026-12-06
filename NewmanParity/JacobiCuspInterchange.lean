module

public import NewmanParity.JacobiCoefficientHolomorphy
public import NewmanParity.LZJacobiActualFourier
import all NewmanParity.JacobiEllipticCoefficients
import all NewmanParity.LZJacobiActualFourier
import all NewmanParity.LZJacobiGeneratorJet
import all NewmanParity.LZJacobiCharacteristicsJet
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp

/-!
# Interchanging the two Jacobi coefficient integrals

A common cusp disk works for all real elliptic arguments: the theta series
converge uniformly there and their denominators depend only on the cusp
coordinate. Fubini then identifies the coefficient of the actual elliptic
period integral with the Taylor–Fourier coefficient of the Jacobi form.
-/

public section

open Complex UpperHalfPlane ModularForm Filter MeasureTheory Set Metric
open scoped Real Topology Manifold MatrixGroups

namespace NewmanParity

private theorem continuousOn_sparseSum (e : ℕ → ℕ) (c : ℂ → ℕ → ℂ)
    (hc : ∀ n, ContinuousOn (fun ζ ↦ c ζ n) (sphere 0 1))
    (he : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ k, ‖c ζ k‖ ≤ 2) :
    ContinuousOn (fun p : ℂ × ℂ ↦
      FormalMultilinearSeries.ofScalarsSum (sparseTaylor e (c p.1)) p.2)
      (sphere 0 1 ×ˢ closedBall 0 (1 / 2)) := by
  simp_rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
  have hs := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_left 2
  refine continuousOn_tsum (u := fun n ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) (fun n ↦ ?_) hs fun n p hp ↦ ?_
  · have h : ContinuousOn (fun p : ℂ × ℂ ↦ sparseTaylor e (c p.1) n)
        (sphere 0 1 ×ˢ closedBall 0 (1 / 2)) := by
      by_cases hn : n ∈ range e
      · rw [show (fun p : ℂ × ℂ ↦ sparseTaylor e (c p.1) n) =
            (fun p ↦ c p.1 (Classical.choose hn)) by
            funext p
            simp [sparseTaylor, Function.extend, dite_eq_left (show ∃ k, e k = n from hn)]]
        exact (hc _).comp continuous_fst.continuousOn (fun _ h ↦ h.1)
      · simpa [sparseTaylor, Function.extend_apply' _ _ _ hn] using
          (continuousOn_const : ContinuousOn (fun _ : ℂ × ℂ ↦ (0 : ℂ)) _)
    exact h.mul (continuous_snd.continuousOn.pow n)
  · rw [norm_mul, norm_pow]
    have hn : ‖p.2‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_zero_right] using hp.2
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity) (by norm_num)
    by_cases ht : n ∈ range e
    · simpa [sparseTaylor, Function.extend, dite_eq_left (show ∃ k, e k = n from ht)] using
        he _ hp.1 (Classical.choose ht)
    · simp [sparseTaylor, Function.extend_apply' _ _ _ ht]

private theorem continuousOn_integralCharacteristic :
    ContinuousOn (fun p : ℂ × ℂ ↦ integralCharacteristicAnalytic p.1 p.2)
      (sphere 0 1 ×ˢ closedBall 0 (1 / 2)) := by
  have hi : ContinuousOn (fun ζ : ℂ ↦ ζ⁻¹) (sphere 0 1) :=
    continuousOn_id.inv₀ (fun ζ hζ ↦ by
      intro h
      change ζ = 0 at h
      subst ζ
      simp at hζ)
  have h (n : ℕ) : ContinuousOn (fun ζ : ℂ ↦ integralCharacteristicCoeff ζ n) (sphere 0 1) :=
    (continuousOn_id.pow _).add (hi.pow _)
  exact continuousOn_const.add (continuousOn_sparseSum _ _ h (fun ζ hζ ↦
    norm_integralCharacteristicCoeff_le (by simpa [mem_sphere, dist_zero_right] using hζ)))

private theorem continuousOn_halfCharacteristic :
    ContinuousOn (fun p : ℂ × ℂ ↦ halfCharacteristicAnalytic p.1 p.2)
      (sphere 0 1 ×ˢ closedBall 0 (1 / 2)) := by
  have hi : ContinuousOn (fun ζ : ℂ ↦ ζ⁻¹) (sphere 0 1) :=
    continuousOn_id.inv₀ (fun ζ hζ ↦ by
      intro h
      change ζ = 0 at h
      subst ζ
      simp at hζ)
  exact continuousOn_sparseSum _ _ (fun n ↦ (continuousOn_id.pow n).add (hi.pow (n + 1)))
    (fun ζ hζ ↦ norm_halfCharacteristicCoeff_le (by simpa [mem_sphere, dist_zero_right] using hζ))

private theorem eventually_analytic_nonzero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 ≠ 0) : ∀ᶠ z : ℂ in 𝓝 0, AnalyticAt ℂ f z ∧ f z ≠ 0 :=
  hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne h0)

private theorem exists_common_cusp_disk : ∃ ε : ℝ, 0 < ε ∧
    ContinuousOn (fun p : ℂ × ℂ ↦ zagierJacobiSixCuspT p.1 p.2)
      (sphere 0 1 ×ˢ closedBall 0 ε) := by
  have hs₁ := eventually_analytic_nonzero etaProduct_sq_analytic
    (show etaProductAnalytic ((0 : ℂ)^2) ≠ 0 by simp [etaProduct_sq_zero])
  have hs₂ := eventually_analytic_nonzero (analyticAt_halfCharacteristicAnalytic (ζ := 1) (by simp))
    (by norm_num [halfCharacteristic_one_zero])
  have hs₃ := eventually_analytic_nonzero
    (analyticAt_integralCharacteristicAnalytic (ζ := 1) (by simp))
    (by simp [integralCharacteristic_zero])
  have hs₄ := eventually_analytic_nonzero
    (analyticAt_integralCharacteristicAnalytic (ζ := -1) (by simp))
    (by simp [integralCharacteristic_zero])
  have he := (analyticAt_cuspSq (ModularFormClass.analyticAt_cuspFunction_zero E₄
    one_pos one_mem_strictPeriods_SL)).eventually_analyticAt
  have hf := (analyticAt_cuspSq (ModularFormClass.analyticAt_cuspFunction_zero E₆
    one_pos one_mem_strictPeriods_SL)).eventually_analyticAt
  have H := (hs₁.and (hs₂.and (hs₃.and (hs₄.and (he.and hf))))).and
    (closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2))
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.mp H
  refine ⟨ε, hε, ?_⟩
  let D : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 ε
  have hD : D ⊆ sphere 0 1 ×ˢ closedBall 0 (1 / 2) := fun x hx ↦ ⟨hx.1, (h hx.2).2⟩
  have hn : MapsTo (fun x : ℂ × ℂ ↦ (-x.1, x.2)) D
      (sphere 0 1 ×ˢ closedBall 0 (1 / 2)) := by
    intro x hx
    refine ⟨?_, (hD hx).2⟩
    simpa [mem_sphere, dist_zero_right] using hx.1
  have hi := continuousOn_integralCharacteristic.mono hD
  have hh := continuousOn_halfCharacteristic.mono hD
  have hi' := continuousOn_integralCharacteristic.comp (by fun_prop :
    ContinuousOn (fun x : ℂ × ℂ ↦ (-x.1, x.2)) D) hn
  have hh' := continuousOn_halfCharacteristic.comp (by fun_prop :
    ContinuousOn (fun x : ℂ × ℂ ↦ (-x.1, x.2)) D) hn
  have hcomp (g : ℂ → ℂ) (hg : ∀ z ∈ closedBall (0 : ℂ) ε, AnalyticAt ℂ g z) :
      ContinuousOn (fun p : ℂ × ℂ ↦ g p.2) D :=
    fun p hp ↦ ((hg p.2 hp.2).continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  have ha : ContinuousOn (fun p : ℂ × ℂ ↦ jacobiGeneratorACusp p.1 p.2) D := by
    unfold jacobiGeneratorACusp
    exact (continuous_fst.continuousOn.mul (hh'.pow 2)).div
      ((hcomp _ (fun _ hz ↦ (h hz).1.1.1)).pow 6)
      (fun _ hp ↦ pow_ne_zero _ (h hp.2).1.1.2)
  have hb : ContinuousOn (fun p : ℂ × ℂ ↦ jacobiGeneratorBCusp p.1 p.2) D := by
    unfold jacobiGeneratorBCusp
    have h2 := hh.div (hcomp _ (fun _ hz ↦ (h hz).1.2.1.1)) (fun _ hp ↦ (h hp.2).1.2.1.2)
    have h3 := hi.div (hcomp _ (fun _ hz ↦ (h hz).1.2.2.1.1)) (fun _ hp ↦ (h hp.2).1.2.2.1.2)
    have h4 := hi'.div (hcomp _ (fun _ hz ↦ (h hz).1.2.2.2.1.1)) (fun _ hp ↦ (h hp.2).1.2.2.2.1.2)
    exact continuousOn_const.mul (((continuous_fst.continuousOn.mul (h2.pow 2)).add
      (h3.pow 2)).add (h4.pow 2))
  have hE : ContinuousOn (fun p : ℂ × ℂ ↦ cuspFunction 1 E₄ (p.2 ^ 2)) D :=
    hcomp _ (fun _ hz ↦ (h hz).1.2.2.2.2.1)
  have hF : ContinuousOn (fun p : ℂ × ℂ ↦ cuspFunction 1 E₆ (p.2 ^ 2)) D :=
    hcomp _ (fun _ hz ↦ (h hz).1.2.2.2.2.2)
  change ContinuousOn _ D
  unfold zagierJacobiSixCuspT zagierJacobiSixNumerator
  fun_prop

private theorem norm_zeta (x : ℝ) : ‖exp (2 * π * I * (x : ℂ))‖ = 1 := by
  rw [norm_exp]
  simp [mul_re, mul_im]

private theorem uniform_zagierJacobiSix_bound : ∃ M A : ℝ, ∀ τ : ℍ, A ≤ τ.im →
    ∀ x : ℝ, ‖zagierJacobiSix τ (x : ℂ)‖ ≤ M := by
  obtain ⟨ε, hε, hc⟩ := exists_common_cusp_disk
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) 1 |>.prod (isCompact_closedBall 0 ε))
    |>.bddAbove_image (continuous_norm.comp_continuousOn hc))
  have ht := (qParam_tendsto_atImInfty (show (0 : ℝ) < 2 by norm_num)).eventually
    (closedBall_mem_nhds (0 : ℂ) hε)
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp ht
  refine ⟨M, A, fun τ hτ x ↦ ?_⟩
  rw [zagierJacobiSix_eq_cuspT]
  have hp : (exp (2 * π * I * (x : ℂ)), Function.Periodic.qParam 2 (τ : ℂ)) ∈
      sphere 0 1 ×ˢ closedBall 0 ε := ⟨by simpa [mem_sphere, dist_zero_right] using norm_zeta x,
        hA τ hτ⟩
  exact hM (mem_image_of_mem (fun p : ℂ × ℂ ↦ ‖zagierJacobiSixCuspT p.1 p.2‖) hp)

private theorem bdd_zagierJacobiSix (x : ℝ) :
    IsBoundedAtImInfty (fun τ ↦ zagierJacobiSix τ (x : ℂ)) := by
  obtain ⟨M, A, h⟩ := uniform_zagierJacobiSix_bound
  exact isBoundedAtImInfty_iff.mpr ⟨M, A, fun τ hτ ↦ h τ hτ x⟩

/-- The actual elliptic coefficient is bounded at the width-one cusp. -/
theorem bdd_zagierJacobiSixEllipticCoeff (r : ℤ) :
    IsBoundedAtImInfty (fun τ ↦ zagierJacobiSixEllipticCoeff τ r) := by
  obtain ⟨M, A, h⟩ := uniform_zagierJacobiSix_bound
  refine isBoundedAtImInfty_iff.mpr ⟨M, A, fun τ hτ ↦ ?_⟩
  unfold zagierJacobiSixEllipticCoeff
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
    fun x _ ↦ ?_).trans_eq (by simp)
  unfold ellipticCoeffIntegrand
  rw [norm_mul, norm_exp, show (-(2 : ℂ) * π * I * (r : ℂ) * (x : ℂ)).re = 0 by
    simp [mul_re, mul_im], Real.exp_zero, one_mul]
  exact h τ hτ x

private theorem mdifferentiable_zagierJacobiSix_modular (u : ℂ) :
    MDiff (fun τ : ℍ ↦ zagierJacobiSix τ u) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h := (contDiffAt_zagierJacobiSix (p := (z, u)) hz).differentiableAt one_ne_zero
  exact (h.comp z (by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ (y, u)) z)).differentiableWithinAt

private theorem periodic_zagierJacobiSix_modular (u : ℂ) :
    Function.Periodic ((fun τ : ℍ ↦ zagierJacobiSix τ u) ∘ ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    simpa only [modular_T_smul] using zagierJacobiSix_translate τ u

/-- The actual elliptic coefficient has modular period one. -/
theorem periodic_zagierJacobiSixEllipticCoeff (r : ℤ) :
    Function.Periodic ((fun τ : ℍ ↦ zagierJacobiSixEllipticCoeff τ r) ∘ ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  have h (x : ℝ) := zagierJacobiSix_translate τ (x : ℂ)
  simp_rw [zagierJacobiSixEllipticCoeff, ellipticCoeffIntegrand, ← modular_T_smul, h]

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem actualCoeff_eq_intervalIntegral (n : ℕ) (r : ℤ) :
    zagierJacobiSixActualCoeff n r = ∫ x : ℝ in 0..1,
      exp (-(2 : ℂ) * π * I * (r : ℂ) * (x : ℂ)) *
        (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff n := by
  rw [zagierJacobiSixActualCoeff, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [div_one, one_smul, zero_add]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx' : x ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hx
  dsimp only
  rw [AddCircle.liftIoc_coe_apply hx', AddCircle.fourier_coe_apply]
  simp only [ofReal_one, div_one, Int.cast_neg, smul_eq_mul]
  congr 2
  ring

/-- Taking the width-one cusp coefficient commutes with the actual elliptic
period integral. Both sides use the same signs for the Fourier modes. -/
theorem qExpansion_zagierJacobiSixEllipticCoeff (n : ℕ) (r : ℤ) :
    (qExpansion 1 (fun τ ↦ zagierJacobiSixEllipticCoeff τ r)).coeff n =
      zagierJacobiSixActualCoeff n r := by
  let z (y : ℝ) : ℂ := (y : ℂ) + I
  have hz (y : ℝ) : 0 < (z y).im := by simp [z]
  let τ (y : ℝ) : ℍ := ⟨z y, hz y⟩
  let F (y x : ℝ) : ℂ := 1 / Function.Periodic.qParam 1 (z y) ^ n *
    (exp (-(2 : ℂ) * π * I * (r : ℂ) * (x : ℂ)) * zagierJacobiSix (τ y) (x : ℂ))
  have hF : Continuous (Function.uncurry F) := by
    have hg : Continuous (fun p : ℝ × ℝ ↦ (z p.1, (p.2 : ℂ))) := by dsimp [z]; fun_prop
    have hh : Continuous (fun p : ℝ × ℝ ↦ zagierJacobiSix (τ p.1) (p.2 : ℂ)) := by
      rw [continuous_iff_continuousAt]
      intro p
      have hc := (contDiffAt_zagierJacobiSix (p := (z p.1, (p.2 : ℂ))) (hz p.1)).continuousAt
      have hcomp : ContinuousAt (fun q : ℝ × ℝ ↦
          zagierJacobiSix (ofComplex (z q.1)) (q.2 : ℂ)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (z q.1, (q.2 : ℂ))) hc hg.continuousAt
      simpa only [show ∀ y : ℝ, ofComplex (z y) = τ y from
        fun y ↦ ofComplex_apply_of_im_pos (hz y)] using hcomp
    have hq : Continuous (fun p : ℝ × ℝ ↦ 1 / Function.Periodic.qParam 1 (z p.1) ^ n) := by
      unfold Function.Periodic.qParam
      apply continuous_const.div _ (fun _ ↦ pow_ne_zero _ (exp_ne_zero _))
      dsimp [z]
      fun_prop
    change Continuous (fun p : ℝ × ℝ ↦ _ * (_ * zagierJacobiSix (τ p.1) (p.2 : ℂ)))
    exact hq.mul ((by fun_prop : Continuous (fun p : ℝ × ℝ ↦
      exp (-(2 : ℂ) * π * I * (r : ℂ) * (p.2 : ℂ)))).mul hh)
  have hswap := intervalIntegral_intervalIntegral_swap
    (F := F) (a := 0) (b := 1) (c := 0) (d := 1)
    ((hF.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  rw [qExpansion_coeff_eq_intervalIntegral one_pos (periodic_zagierJacobiSixEllipticCoeff r)
    (mdifferentiable_zagierJacobiSixEllipticCoeff r) (bdd_zagierJacobiSixEllipticCoeff r)
    n (t := 1) one_pos, actualCoeff_eq_intervalIntegral]
  simp only [one_div_one, one_mul, ofReal_one]
  have hc (x : ℝ) := qExpansion_coeff_eq_intervalIntegral one_pos
    (periodic_zagierJacobiSix_modular (x : ℂ)) (mdifferentiable_zagierJacobiSix_modular (x : ℂ))
    (bdd_zagierJacobiSix x) n (t := 1) one_pos
  calc
    _ = ∫ y : ℝ in 0..1, ∫ x : ℝ in 0..1, F y x := by
      congr 1
      funext y
      rw [zagierJacobiSixEllipticCoeff, ← intervalIntegral.integral_const_mul]
      rfl
    _ = ∫ x : ℝ in 0..1, ∫ y : ℝ in 0..1, F y x := hswap
    _ = _ := by
      congr 1
      funext x
      rw [hc x]
      simp only [one_div_one, one_mul, ofReal_one]
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext y
      simp [F, z, τ, mul_left_comm]

end NewmanParity
