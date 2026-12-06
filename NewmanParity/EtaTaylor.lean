module

public import NewmanParity.EtaAnalytic
public import NewmanParity.LevelSixFaber
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp

/-!
# Taylor coefficients of the analytic eta product

Holomorphic convergence of finite products permits taking every derivative at the
origin. Formal coefficient stabilization then identifies those derivatives with
the Euler product in the formal cusp coordinate.
-/

public section

open Filter Topology
open scoped BigOperators

namespace NewmanParity

/-- The Taylor series at the origin, with coefficients divided by factorials. -/
noncomputable def complexTaylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

@[simp] theorem coeff_complexTaylor (f : ℂ → ℂ) (n : ℕ) :
    (complexTaylor f).coeff n = iteratedDeriv n f 0 / n.factorial := by
  simp [complexTaylor]

private theorem iteratedDeriv_eval (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) = fun x ↦ ((Polynomial.derivative :
      Polynomial ℂ → Polynomial ℂ)^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ']
    funext x
    exact (Polynomial.hasDerivAt _ _).deriv

@[simp] theorem complexTaylor_eval (p : Polynomial ℂ) :
    complexTaylor (fun x ↦ p.eval x) = (p : PowerSeries ℂ) := by
  ext n
  rw [coeff_complexTaylor, iteratedDeriv_eval]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, Polynomial.coeff_coe, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)

private theorem locallyUniform_iteratedDeriv {ι : Type*} {l : Filter ι}
    {p : ι → Polynomial ℂ} {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn (fun i x ↦ (p i).eval x) f l V) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv n (fun x ↦ (p i).eval x))
      (iteratedDeriv n f) l V := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun i ↦ by
      rw [iteratedDeriv_eval]
      exact (Polynomial.differentiable _).differentiableOn) hV

private theorem etaProductAnalytic_locallyUniform :
    TendstoLocallyUniformlyOn (fun s : Finset ℕ ↦ fun q : ℂ ↦ ∏ n ∈ s, (1 - q ^ (n + 1)))
      etaProductAnalytic atTop (Metric.ball 0 1) :=
  hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn

/-- The power substitution in the analytic Euler product has the same effect on
Taylor coefficients as formal expansion. -/
theorem complexTaylor_etaProductAnalytic_pow (k : ℕ) (hk : k ≠ 0) :
    complexTaylor (fun q ↦ etaProductAnalytic (q ^ k)) = (etaProduct ℂ).expand k hk := by
  let p (s : Finset ℕ) : Polynomial ℂ := ∏ j ∈ s, (1 - Polynomial.X ^ (j + 1))
  let V := Metric.ball (0 : ℂ) 1
  have hpow : Set.MapsTo (fun q : ℂ ↦ q ^ k) V V := by
    intro q hq
    simp only [V, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  let P (s : Finset ℕ) : Polynomial ℂ := Polynomial.expand ℂ k (p s)
  have heval (s : Finset ℕ) (q : ℂ) : (P s).eval q = ∏ n ∈ s, (1 - (q ^ k) ^ (n + 1)) := by
    change (Polynomial.evalRingHom q) ((Polynomial.expand ℂ k) (p s)) = _
    simp [p, map_prod, Polynomial.expand_X]
  have hlim : TendstoLocallyUniformlyOn (fun s q ↦ (P s).eval q)
      (fun q ↦ etaProductAnalytic (q ^ k)) atTop V := by
    simp only [heval]
    exact etaProductAnalytic_locallyUniform.comp (fun q ↦ q ^ k) hpow (by fun_prop)
  have hcoe (s : Finset ℕ) : (P s : PowerSeries ℂ) =
      PowerSeries.expand k hk (∏ j ∈ s, (1 - PowerSeries.X ^ (j + 1))) := by
    change Polynomial.coeToPowerSeries.ringHom ((Polynomial.expand ℂ k) (p s)) = _
    simp [p, map_prod, Polynomial.expand_X, PowerSeries.expand_X]
  ext n
  let f : ℂ → ℂ := fun q ↦ etaProductAnalytic (q ^ k)
  have h₀ : (0 : ℂ) ∈ V := by simp [V]
  have hd := ((locallyUniform_iteratedDeriv Metric.isOpen_ball hlim n).tendsto_at h₀).div_const
    (n.factorial : ℂ)
  have hd' : Tendsto (fun s ↦ (P s : PowerSeries ℂ).coeff n) atTop
      (𝓝 ((complexTaylor f).coeff n)) := by
    rw [coeff_complexTaylor]
    have hevalTaylor (s : Finset ℕ) : (P s : PowerSeries ℂ).coeff n =
        iteratedDeriv n (fun x ↦ (P s).eval x) 0 / n.factorial := by
      rw [← complexTaylor_eval, coeff_complexTaylor]
    simp only [hevalTaylor]
    exact hd
  have he : ∀ᶠ s in atTop, (P s : PowerSeries ℂ).coeff n =
      ((etaProduct ℂ).expand k hk).coeff n := by
    filter_upwards [coeff_etaProduct_eventually_eq ℂ (n / k)] with s hs
    simp only [hcoe, PowerSeries.coeff_expand, hs]
  exact tendsto_nhds_unique hd' (tendsto_const_nhds.congr' (by
    filter_upwards [he] with s hs
    exact hs.symm))

/-- The Taylor expansion of the product in Dedekind's eta function is the
formal series given by Euler's pentagonal identity. -/
theorem complexTaylor_etaProductAnalytic : complexTaylor etaProductAnalytic = etaProduct ℂ := by
  simpa using complexTaylor_etaProductAnalytic_pow 1 one_ne_zero


theorem complexTaylor_eq_of_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    complexTaylor f = complexTaylor g := by
  ext n
  rw [coeff_complexTaylor, coeff_complexTaylor, h.iteratedDeriv_eq n]

theorem complexTaylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q * g q) = complexTaylor f * complexTaylor g := by
  ext n
  change (complexTaylor (f * g)).coeff n = _
  rw [coeff_complexTaylor, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hn (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp only [coeff_complexTaylor]
  field_simp [hn]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * h

theorem complexTaylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q + g q) = complexTaylor f + complexTaylor g := by
  ext n
  change (complexTaylor (f + g)).coeff n = _
  rw [coeff_complexTaylor, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div, map_add,
    coeff_complexTaylor, coeff_complexTaylor]

theorem complexTaylor_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    complexTaylor (fun q ↦ f q ^ n) = complexTaylor f ^ n := by
  induction n with
  | zero => simpa using complexTaylor_eval (1 : Polynomial ℂ)
  | succ n ih =>
    simp only [pow_succ, complexTaylor_mul (hf.fun_pow n) hf, ih]

/-- The reciprocal of a unit-normalized analytic germ has the corresponding
formal reciprocal as its Taylor series. -/
theorem complexTaylor_inv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1) :
    complexTaylor (fun q ↦ (f q)⁻¹) = (complexTaylor f).invOfUnit 1 := by
  have hn : f 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hloc : ∀ᶠ q in 𝓝 (0 : ℂ), f q ≠ 0 :=
    hf.continuousAt.eventually_ne hn
  have heq : (fun q ↦ f q * (f q)⁻¹) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 1) :=
    hloc.mono fun _ hq ↦ mul_inv_cancel₀ hq
  have h1 : complexTaylor f * complexTaylor (fun q ↦ (f q)⁻¹) = 1 := by
    rw [← complexTaylor_mul hf (hf.fun_inv hn), complexTaylor_eq_of_eventuallyEq heq]
    simpa using complexTaylor_eval (1 : Polynomial ℂ)
  have hconst : (complexTaylor f).constantCoeff = 1 := by
    rw [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, coeff_complexTaylor]
    simpa using h0
  apply mul_left_cancel₀ (a := complexTaylor f)
  · intro hz
    rw [hz, map_zero] at hconst
    exact zero_ne_one hconst
  · rw [h1, PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst)]

private theorem etaProductAnalytic_zero : etaProductAnalytic 0 = 1 := by
  simp [etaProductAnalytic]

/-- The analytic product is holomorphic throughout the open unit disc. -/
theorem differentiableOn_etaProductAnalytic :
    DifferentiableOn ℂ etaProductAnalytic (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow

private theorem analyticAt_etaProductAnalytic_pow (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun q ↦ etaProductAnalytic (q ^ k)) 0 := by
  have ha : AnalyticAt ℂ etaProductAnalytic 0 :=
    differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have h₀ : (0 : ℂ) ^ k = 0 := zero_pow hk
  have ha' : AnalyticAt ℂ etaProductAnalytic ((0 : ℂ) ^ k) := by rwa [h₀]
  have hpow : AnalyticAt ℂ (fun q : ℂ ↦ q ^ k) 0 := analyticAt_id.fun_pow k
  exact AnalyticAt.comp (f := fun q : ℂ ↦ q ^ k) (x := 0) ha' hpow

theorem analyticAt_etaRatioAnalytic (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (etaRatioAnalytic k) 0 := by
  have hk' : 3 * k ≠ 0 := mul_ne_zero (by decide) hk
  exact (analyticAt_etaProductAnalytic_pow k hk).fun_div
    (analyticAt_etaProductAnalytic_pow _ hk') (by simp [hk', etaProductAnalytic_zero])

theorem complexTaylor_etaRatioAnalytic (k : ℕ) (hk : k ≠ 0) :
    complexTaylor (etaRatioAnalytic k) = (etaRatio ℂ).expand k hk := by
  have hk' : 3 * k ≠ 0 := mul_ne_zero (by decide) hk
  have h0 : etaProductAnalytic ((0 : ℂ) ^ (3 * k)) = 1 := by
    simp [hk', etaProductAnalytic_zero]
  unfold etaRatioAnalytic etaRatio
  simp only [div_eq_mul_inv]
  rw [complexTaylor_mul (analyticAt_etaProductAnalytic_pow k hk)
    ((analyticAt_etaProductAnalytic_pow _ hk').fun_inv (by simp [h0])),
    complexTaylor_inv (analyticAt_etaProductAnalytic_pow _ hk') h0,
    complexTaylor_etaProductAnalytic_pow k hk, complexTaylor_etaProductAnalytic_pow _ hk',
    map_mul]
  have heq : (etaProduct ℂ).expand (3 * k) hk' =
      PowerSeries.expand k hk ((etaProduct ℂ).expand 3 (by decide)) := by
    simp only [Nat.mul_comm 3 k, PowerSeries.expand_mul k hk 3 (by decide)]
  rw [heq]
  congr 1
  let a := (etaProduct ℂ).expand 3 (by decide)
  let e := PowerSeries.expand (R := ℂ) k hk
  have ha : a.constantCoeff = 1 := by simp [a]
  have hea : (e a).constantCoeff = 1 := by simp [e, a]
  apply mul_left_cancel₀ (a := e a)
  · intro hz
    rw [hz, map_zero] at hea
    exact zero_ne_one hea
  · rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hea), ← map_mul,
      PowerSeries.mul_invOfUnit _ 1 (by simpa using ha), map_one]

private theorem levelSixRegularAnalyticU_eq : levelSixRegularAnalyticU = fun q ↦
    etaRatioAnalytic 1 q ^ 4 * etaRatioAnalytic 2 q ^ 4 := by
  funext q
  simp only [levelSixRegularAnalyticU, etaRatioAnalytic, pow_one, Nat.mul_one]
  rw [← div_mul_div_comm, mul_pow]

theorem analyticAt_levelSixRegularAnalyticU :
    AnalyticAt ℂ levelSixRegularAnalyticU 0 := by
  rw [levelSixRegularAnalyticU_eq]
  exact ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4).fun_mul
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4)

private theorem levelSixRegularAnalyticU_zero : levelSixRegularAnalyticU 0 = 1 := by
  simp [levelSixRegularAnalyticU, etaProductAnalytic_zero]

/-- Taylor coefficients of the level-six eta quotient after removal of its pole. -/
theorem complexTaylor_levelSixRegularAnalyticU :
    complexTaylor levelSixRegularAnalyticU =
      etaRatio ℂ ^ 4 * ((etaRatio ℂ).expand 2 (by decide)) ^ 4 := by
  rw [levelSixRegularAnalyticU_eq, complexTaylor_mul
    ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4)
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 2 (by decide)),
    complexTaylor_etaRatioAnalytic 1 one_ne_zero, complexTaylor_etaRatioAnalytic 2 (by decide),
    PowerSeries.expand_one_apply]

/-- The analytic continuation at zero of `q J` in the cusp variable. -/
noncomputable def levelSixRegularAnalyticJ (q : ℂ) : ℂ :=
  levelSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / levelSixRegularAnalyticU q

@[simp] theorem levelSixRegularAnalyticJ_zero : levelSixRegularAnalyticJ 0 = 1 := by
  simp [levelSixRegularAnalyticJ, levelSixRegularAnalyticU_zero]

/-- Away from the cusp, the regular analytic germ is the actual Hauptmodul
multiplied by its cusp coordinate. -/
theorem levelSixRegularAnalyticJ_qParam (z : UpperHalfPlane) :
    levelSixRegularAnalyticJ (Function.Periodic.qParam 1 (z : ℂ)) =
      Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z :=
  (qParam_mul_levelSixAnalyticJ z).symm

theorem analyticAt_levelSixRegularAnalyticJ : AnalyticAt ℂ levelSixRegularAnalyticJ 0 := by
  unfold levelSixRegularAnalyticJ
  have hA := analyticAt_levelSixRegularAnalyticU
  exact (hA.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
    ((analyticAt_const.fun_mul (analyticAt_id.fun_pow 2)).fun_div hA
      (by rw [levelSixRegularAnalyticU_zero]; exact one_ne_zero))

private theorem invOfUnit_levelSixRegularU :
    (etaRatio ℂ ^ 4 * ((etaRatio ℂ).expand 2 (by decide)) ^ 4).invOfUnit 1 =
      etaRatioInv ℂ ^ 4 * ((etaRatioInv ℂ).expand 2 (by decide)) ^ 4 := by
  let A := etaRatio ℂ
  let B := etaRatioInv ℂ
  let e := PowerSeries.expand (R := ℂ) 2 (by decide)
  have hAB : A * B = 1 := etaRatio_mul_etaRatioInv ℂ
  have heAB : e A * e B = 1 := by rw [← map_mul, hAB, map_one]
  have hp : (A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hAB, heAB, one_pow, one_mul]
  have hconst : (A ^ 4 * (e A) ^ 4).constantCoeff = 1 := by simp [A, e]
  apply mul_left_cancel₀ (a := A ^ 4 * (e A) ^ 4)
  · intro hz
    rw [hz, map_zero] at hconst
    exact zero_ne_one hconst
  · rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst), hp]

/-- The formal regular series used in the Faber polynomials is the Taylor
series of the actual pole-removed level-six eta expression. -/
theorem complexTaylor_levelSixRegularAnalyticJ :
    complexTaylor levelSixRegularAnalyticJ = levelSixRegular ℂ := by
  have hA := analyticAt_levelSixRegularAnalyticU
  have hA0 : levelSixRegularAnalyticU 0 ≠ 0 := by
    rw [levelSixRegularAnalyticU_zero]; exact one_ne_zero
  have hmonomial (a n : ℕ) : complexTaylor (fun q : ℂ ↦ (a : ℂ) * q ^ n) =
      (a : PowerSeries ℂ) * PowerSeries.X ^ n := by
    have h := complexTaylor_eval ((a : Polynomial ℂ) * Polynomial.X ^ n)
    change complexTaylor (fun q ↦ Polynomial.evalRingHom q ((a : Polynomial ℂ) *
      Polynomial.X ^ n)) = Polynomial.coeToPowerSeries.ringHom
        ((a : Polynomial ℂ) * Polynomial.X ^ n) at h
    simpa only [map_mul, map_pow, map_natCast, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using h
  have h4 : complexTaylor (fun q : ℂ ↦ 4 * q) = 4 * PowerSeries.X := by
    simpa only [pow_one, Nat.cast_ofNat] using hmonomial 4 1
  have h81 : complexTaylor (fun q : ℂ ↦ 81 * q ^ 2) = 81 * PowerSeries.X ^ 2 :=
    by simpa only [Nat.cast_ofNat] using hmonomial 81 2
  have h4a : AnalyticAt ℂ (fun q : ℂ ↦ 4 * q) 0 :=
    analyticAt_const.fun_mul analyticAt_id
  have h81a : AnalyticAt ℂ (fun q : ℂ ↦ 81 * q ^ 2) 0 :=
    analyticAt_const.fun_mul (analyticAt_id.fun_pow 2)
  unfold levelSixRegularAnalyticJ levelSixRegular
  simp only [div_eq_mul_inv]
  rw [complexTaylor_add (hA.fun_add h4a) (h81a.fun_mul (hA.fun_inv hA0)),
    complexTaylor_add hA h4a, complexTaylor_mul h81a (hA.fun_inv hA0), h4, h81,
    complexTaylor_inv hA levelSixRegularAnalyticU_zero,
    complexTaylor_levelSixRegularAnalyticU, invOfUnit_levelSixRegularU]


/-- In the unit disc the cusp function of `q J` agrees with the analytic
eta product expression, including at the removable singularity. -/
theorem cuspFunction_qParam_mul_levelSixAnalyticJ {q : ℂ} (hq : ‖q‖ < 1) :
    UpperHalfPlane.cuspFunction 1
      (fun z ↦ Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z) q =
        levelSixRegularAnalyticJ q := by
  let F : UpperHalfPlane → ℂ := fun z ↦
    Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hpunctured (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
      UpperHalfPlane.cuspFunction 1 F r = levelSixRegularAnalyticJ r := by
    let z : UpperHalfPlane := ⟨Function.Periodic.invQParam 1 r,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hr hr0⟩
    have hz : Function.Periodic.qParam 1 (z : ℂ) = r :=
      Function.Periodic.qParam_right_inv one_ne_zero hr0
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hr0]
    have him := z.coe_im_pos
    change F (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 r)) = _
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
    change F z = _
    have he := qParam_mul_levelSixAnalyticJ z
    change F z = levelSixRegularAnalyticJ (Function.Periodic.qParam 1 (z : ℂ)) at he
    rwa [hz] at he
  by_cases hq0 : q = 0
  · subst q
    rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    refine (Tendsto.congr' ?_ (analyticAt_levelSixRegularAnalyticJ.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)).limUnder_eq
    have hb : ∀ᶠ r : ℂ in 𝓝[≠] (0 : ℂ), r ∈ Metric.ball (0 : ℂ) 1 :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (by simp))
    filter_upwards [hb, self_mem_nhdsWithin] with r hr hr0
    exact (hpunctured r (by simpa using hr) (by simpa using hr0)).symm
  · exact hpunctured q hq hq0

/-- The width-one expansion of the actual level-six Hauptmodul, after removing
its simple pole, is the regular series defining the Faber polynomials. -/
theorem qExpansion_qParam_mul_levelSixAnalyticJ :
    UpperHalfPlane.qExpansion 1
      (fun z ↦ Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z) =
        levelSixRegular ℂ := by
  rw [← complexTaylor_levelSixRegularAnalyticJ]
  have he : UpperHalfPlane.cuspFunction 1
      (fun z ↦ Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z) =ᶠ[𝓝 0]
      levelSixRegularAnalyticJ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)]
      with q hq
    exact cuspFunction_qParam_mul_levelSixAnalyticJ (by simpa using hq)
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, coeff_complexTaylor, he.iteratedDeriv_eq, div_eq_inv_mul]

end NewmanParity
