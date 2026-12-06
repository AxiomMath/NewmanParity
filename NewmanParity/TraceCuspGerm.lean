module

public import NewmanParity.AnalyticTraceSlash
public import NewmanParity.EtaTaylor
import all NewmanParity.EtaCusps
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The unit-normalized cusp germ of a polynomial in the Hauptmodul

For a monic polynomial of degree `h`, the analytic germ of `q^h P(J)`
has value one at the cusp. Its Taylor expansion and logarithmic
derivative are obtained by the same operations on formal power series.
-/

public section

open Complex Filter Function UpperHalfPlane ModularGroup
open scoped Topology Real PowerSeries MatrixGroups ModularForm LaurentSeries

namespace NewmanParity

/-- The regular power series `q^h P(J)` at the cusp, with `h = P.natDegree`. -/
@[expose] noncomputable def normalizedTraceSeries {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries R :=
  ∑ i ∈ Finset.range (P.natDegree + 1), PowerSeries.C (P.coeff i) * levelSixRegular R ^ i *
    PowerSeries.X ^ (P.natDegree - i)

/-- The regular trace argument is the Laurent evaluation with its pole removed. -/
theorem coe_normalizedTraceSeries_eq {R : Type*} [CommRing R]
    (P : Polynomial R) :
    (normalizedTraceSeries P : LaurentSeries R) =
      ((PowerSeries.X : PowerSeries R) : LaurentSeries R) ^ P.natDegree *
        P.eval₂ HahnSeries.C (levelSixJ R) := by
  let q := ((PowerSeries.X : PowerSeries R) : LaurentSeries R)
  let J := levelSixJ R
  have hqJ : q * J = (levelSixRegular R : LaurentSeries R) := by
    have hq : q * (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) = 1 := by
      rw [show q = (HahnSeries.single 1 1 : LaurentSeries R) from HahnSeries.ofPowerSeries_X,
        HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]
    rw [show J = levelSixJ R by rfl, levelSixJ_eq_single_mul_regular, ← mul_assoc, hq, one_mul]
  unfold normalizedTraceSeries
  change HahnSeries.ofPowerSeries ℤ R (∑ i ∈ _, _) = q ^ P.natDegree * P.eval₂ _ J
  rw [map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hni : i + (P.natDegree - i) = P.natDegree := by
    have hi' := Finset.mem_range.mp hi
    omega
  simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_C]
  change HahnSeries.C (P.coeff i) * (↑(levelSixRegular R) : LaurentSeries R) ^ i *
    q ^ (P.natDegree - i) = q ^ P.natDegree * (HahnSeries.C (P.coeff i) * J ^ i)
  have he : q ^ P.natDegree = q ^ i * q ^ (P.natDegree - i) := by
    rw [← pow_add, hni]
  rw [← hqJ, mul_pow, he]
  ring

/-- The regular analytic expression in the cusp coordinate. -/
noncomputable def normalizedTraceGerm (P : Polynomial ℂ) (q : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * levelSixRegularAnalyticJ q ^ i *
    q ^ (P.natDegree - i)

@[simp] theorem constantCoeff_normalizedTraceSeries {R : Type*} [CommRing R]
    {P : Polynomial R} (hP : P.Monic) : (normalizedTraceSeries P).constantCoeff = 1 := by
  simp only [normalizedTraceSeries, map_sum, map_mul, map_pow, PowerSeries.constantCoeff_C,
    constantCoeff_levelSixRegular, one_pow, mul_one, PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_single P.natDegree]
  · simp [hP.coeff_natDegree]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [zero_pow (by omega : P.natDegree - i ≠ 0), mul_zero]
  · simp

@[simp] theorem normalizedTraceGerm_zero {P : Polynomial ℂ} (hP : P.Monic) :
    normalizedTraceGerm P 0 = 1 := by
  simp only [normalizedTraceGerm, levelSixRegularAnalyticJ_zero, one_pow, mul_one]
  rw [Finset.sum_eq_single P.natDegree]
  · simp [hP.coeff_natDegree]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [zero_pow (by omega : P.natDegree - i ≠ 0), mul_zero]
  · simp

private theorem analyticAt_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun x ↦ ∑ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (0 : ℂ)) (x := (0 : ℂ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- Removing the pole yields an analytic germ, without any condition on
branch cuts for logarithms or reciprocals. -/
theorem analyticAt_normalizedTraceGerm (P : Polynomial ℂ) :
    AnalyticAt ℂ (normalizedTraceGerm P) 0 := by
  unfold normalizedTraceGerm
  apply analyticAt_fun_sum
  intro i hi
  exact (analyticAt_const.fun_mul (analyticAt_levelSixRegularAnalyticJ.fun_pow i)).fun_mul
    (analyticAt_id.fun_pow (P.natDegree - i))

/-- The regular analytic expression agrees with the actual trace argument
multiplied by the entire polar monomial. -/
theorem normalizedTraceGerm_qParam (P : Polynomial ℂ) (z : ℍ) :
    normalizedTraceGerm P (Periodic.qParam 1 (z : ℂ)) =
      Periodic.qParam 1 (z : ℂ) ^ P.natDegree * levelSixTraceArgument P z := by
  simp only [normalizedTraceGerm, levelSixRegularAnalyticJ_qParam,
    levelSixTraceArgument, ofComplex_apply]
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  have hn : i + (P.natDegree - i) = P.natDegree := by omega
  have hq : Periodic.qParam 1 (z : ℂ) ^ P.natDegree =
      Periodic.qParam 1 (z : ℂ) ^ i * Periodic.qParam 1 (z : ℂ) ^ (P.natDegree - i) := by
    rw [← pow_add, hn]
  rw [hq, mul_pow]
  ring

/-- Normalized cusp coefficients commute with coefficient maps on monic polynomials. -/
theorem map_normalizedTraceSeries {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) {P : Polynomial R} (hP : P.Monic) :
    PowerSeries.map f (normalizedTraceSeries P) = normalizedTraceSeries (P.map f) := by
  simp only [normalizedTraceSeries, hP.natDegree_map f, map_sum, map_mul, map_pow,
    PowerSeries.map_C, map_levelSixRegular, PowerSeries.map_X, Polynomial.coeff_map]

private theorem complexTaylor_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    complexTaylor (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, complexTaylor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complexTaylor_eval (0 : Polynomial ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, AnalyticAt ℂ (f j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [complexTaylor_add (hf i (Finset.mem_insert_self i s)) (analyticAt_fun_sum s f hs), ih hs]

private theorem complexTaylor_const (c : ℂ) :
    complexTaylor (fun _ : ℂ ↦ c) = PowerSeries.C c := by
  simpa using complexTaylor_eval (Polynomial.C c)

private theorem complexTaylor_X : complexTaylor (fun q : ℂ ↦ q) = PowerSeries.X := by
  simpa using complexTaylor_eval (Polynomial.X : Polynomial ℂ)

private theorem analyticAt_X : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id

/-- Every Taylor coefficient of the actual regular germ agrees with the
corresponding formal power series coefficient. -/
theorem complexTaylor_normalizedTraceGerm (P : Polynomial ℂ) :
    complexTaylor (normalizedTraceGerm P) = normalizedTraceSeries P := by
  unfold normalizedTraceGerm normalizedTraceSeries
  rw [complexTaylor_fun_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [complexTaylor_mul
      (analyticAt_const.fun_mul (analyticAt_levelSixRegularAnalyticJ.fun_pow i))
      (analyticAt_X.fun_pow (P.natDegree - i)),
      complexTaylor_mul analyticAt_const (analyticAt_levelSixRegularAnalyticJ.fun_pow i),
      complexTaylor_const, complexTaylor_pow analyticAt_levelSixRegularAnalyticJ,
      complexTaylor_levelSixRegularAnalyticJ, complexTaylor_pow analyticAt_X, complexTaylor_X]
  · exact fun i hi ↦ (analyticAt_const.fun_mul
      (analyticAt_levelSixRegularAnalyticJ.fun_pow i)).fun_mul
      (analyticAt_id.fun_pow (P.natDegree - i))

private theorem complexTaylor_deriv (f : ℂ → ℂ) :
    complexTaylor (deriv f) = d⁄dX (complexTaylor f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_complexTaylor, coeff_complexTaylor, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have h (m : ℕ) : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [h, hn]
  push_cast
  ring

/-- The regular part of the negative logarithmic derivative; its cusp
value is the full degree term. -/
noncomputable def traceLogGerm (P : Polynomial ℂ) (q : ℂ) : ℂ :=
  (P.natDegree : ℂ) - q * deriv (normalizedTraceGerm P) q * (normalizedTraceGerm P q)⁻¹

/-- Normalizing by the known polar monomial yields a regular log derivative
at the cusp. -/
theorem analyticAt_traceLogGerm {P : Polynomial ℂ} (hP : P.Monic) :
    AnalyticAt ℂ (traceLogGerm P) 0 := by
  have hA := analyticAt_normalizedTraceGerm P
  have h0 : normalizedTraceGerm P 0 ≠ 0 := by simp [normalizedTraceGerm_zero hP]
  exact analyticAt_const.fun_sub ((analyticAt_id.fun_mul hA.deriv).fun_mul (hA.fun_inv h0))

/-- The analytic cusp germ has the predicted regular logarithmic-derivative
series, including its degree contribution. -/
theorem complexTaylor_traceLogGerm {P : Polynomial ℂ} (hP : P.Monic) :
    complexTaylor (traceLogGerm P) =
      (P.natDegree : PowerSeries ℂ) - regularLogDerivative (normalizedTraceSeries P) := by
  let f := normalizedTraceGerm P
  have hf : AnalyticAt ℂ f 0 := analyticAt_normalizedTraceGerm P
  have h0 : f 0 = 1 := normalizedTraceGerm_zero hP
  have hinv := hf.fun_inv (h0.trans_ne one_ne_zero)
  have hconst : AnalyticAt ℂ (fun _ : ℂ ↦ (P.natDegree : ℂ)) 0 := analyticAt_const
  have hneg : AnalyticAt ℂ (fun _ : ℂ ↦ (-1 : ℂ)) 0 := analyticAt_const
  unfold traceLogGerm
  change complexTaylor (fun q ↦ (P.natDegree : ℂ) - q * deriv f q * (f q)⁻¹) = _
  rw [show (fun q ↦ (P.natDegree : ℂ) - q * deriv f q * (f q)⁻¹) =
        fun q ↦ (P.natDegree : ℂ) + (-1 : ℂ) * (q * deriv f q * (f q)⁻¹) by funext q; ring,
    complexTaylor_add hconst (hneg.fun_mul ((analyticAt_X.fun_mul hf.deriv).fun_mul hinv)),
    complexTaylor_mul hneg ((analyticAt_X.fun_mul hf.deriv).fun_mul hinv),
    complexTaylor_mul (analyticAt_X.fun_mul hf.deriv) hinv,
    complexTaylor_mul analyticAt_X hf.deriv, complexTaylor_X,
    complexTaylor_deriv, complexTaylor_inv hf h0]
  simp only [complexTaylor_const, map_natCast, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
  change _ - regularLogDerivative (complexTaylor (normalizedTraceGerm P)) = _
  rw [complexTaylor_normalizedTraceGerm]

/-- An honest integer lift of the regular logarithmic-derivative germ of
an integer polynomial in the analytic level-six Hauptmodul. -/
theorem complexTaylor_traceLogGerm_integer {P : Polynomial ℤ} (hP : P.Monic) :
    complexTaylor (traceLogGerm (P.map (Int.castRingHom ℂ))) =
      PowerSeries.map (Int.castRingHom ℂ)
        ((P.natDegree : PowerSeries ℤ) - regularLogDerivative (normalizedTraceSeries P)) := by
  rw [complexTaylor_traceLogGerm (hP.map _), map_sub, map_natCast,
    map_regularLogDerivative _ _ (constantCoeff_normalizedTraceSeries hP),
    map_normalizedTraceSeries _ hP, hP.natDegree_map]

private theorem hasDerivAt_qParam_translate (w : ℕ) (j : ℤ) (z : ℂ) :
    HasDerivAt (fun u : ℂ ↦ Periodic.qParam w (u + (j : ℂ)))
      ((2 * π * I / (w : ℂ)) * Periodic.qParam w (z + (j : ℂ))) z := by
  have h := ((((hasDerivAt_id z).add_const (j : ℂ)).const_mul
    (2 * π * I)).div_const (w : ℂ)).cexp
  simpa only [Periodic.qParam, ofReal_natCast, id_eq, mul_one, one_mul, mul_comm] using h

private theorem traceLogGerm_eq_slash {P : Polynomial ℂ} {z : ℍ} {γ : SL(2, ℤ)}
    {w : ℕ} (hw : 0 < w) (j : ℤ)
    (he : ∀ u : ℍ, normalizedTraceGerm P (Periodic.qParam w ((u : ℂ) + (j : ℂ))) =
      Periodic.qParam w ((u : ℂ) + (j : ℂ)) ^ P.natDegree *
        levelSixTraceArgument P (integralMoebius γ u))
    (hn : normalizedTraceGerm P (Periodic.qParam w ((z : ℂ) + (j : ℂ))) ≠ 0)
    (hd : DifferentiableAt ℂ (normalizedTraceGerm P)
      (Periodic.qParam w ((z : ℂ) + (j : ℂ)))) :
    (w : ℂ) * (negativeThetaLogDerivative (levelSixTraceArgument P) ∣[(2 : ℤ)] γ) z =
      traceLogGerm P (Periodic.qParam w ((z : ℂ) + (j : ℂ))) := by
  let q (u : ℂ) := Periodic.qParam w (u + (j : ℂ))
  let f := levelSixTraceArgument P ∘ integralMoebius γ
  let B := normalizedTraceGerm P
  have hq := hasDerivAt_qParam_translate w j (z : ℂ)
  have hq' : HasDerivAt q ((2 * π * I / (w : ℂ)) * q z) z := hq
  have hz : q z ≠ 0 := Periodic.qParam_ne_zero _
  have hf : f z ≠ 0 := by
    intro h
    exact hn ((he z).trans (by change q z ^ P.natDegree * f z = 0; rw [h, mul_zero]))
  have hdf : DifferentiableAt ℂ f z := by
    apply DifferentiableAt.comp (x := (z : ℂ))
    · rw [integralMoebius_coe]
      exact (analyticOnNhd_levelSixTraceArgument P _ (γ • z).coe_im_pos).differentiableAt
    · exact (hasDerivAt_integralMoebius γ z).differentiableAt
  have hloc : B ∘ q =ᶠ[𝓝 (z : ℂ)] (fun u : ℂ ↦ q u ^ P.natDegree * f u) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with u hu
    exact he ⟨u, hu⟩
  have hlog := (logDeriv_congr_nhds hloc).eq_of_nhds
  have hd' : DifferentiableAt ℂ B (q (z : ℂ)) := hd
  rw [logDeriv_comp (g := q) hd' hq'.differentiableAt, hq'.deriv,
    logDeriv_fun_mul (f := fun u : ℂ ↦ q u ^ P.natDegree) (g := f)
      (z : ℂ) (pow_ne_zero _ hz) hf (hq'.differentiableAt.pow _) hdf] at hlog
  change _ = logDeriv ((fun u : ℂ ↦ u ^ P.natDegree) ∘ q) (z : ℂ) + logDeriv f z at hlog
  rw [logDeriv_comp (f := fun u : ℂ ↦ u ^ P.natDegree) (g := q)
    (differentiableAt_id.pow _) hq'.differentiableAt, logDeriv_pow, hq'.deriv] at hlog
  rw [negativeThetaLogDerivative_slash (analyticOnNhd_levelSixTraceArgument P)]
  change (w : ℂ) * (-(2 * π * I)⁻¹ * logDeriv f z) =
    (P.natDegree : ℂ) - q z * deriv B (q z) * (B (q z))⁻¹
  have hc : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hl : logDeriv f z =
      logDeriv B (q z) * ((2 * π * I / (w : ℂ)) * q z) -
        (P.natDegree : ℂ) * (2 * π * I / (w : ℂ)) := by
    apply eq_sub_iff_add_eq.mpr
    calc
      _ = ((P.natDegree : ℂ) / q z) * ((2 * π * I / (w : ℂ)) * q z) +
          logDeriv f z := by field_simp [hz, hw']; ring
      _ = _ := hlog.symm
  rw [hl, logDeriv_apply]
  field_simp [hc, hw', hn]
  ring

/-- An integer translation does not change the cusp limit of the parameter. -/
theorem tendsto_qParam_translate_atImInfty {w : ℕ} (hw : 0 < w) (j : ℤ) :
    Tendsto (fun z : ℍ ↦ Periodic.qParam w ((z : ℂ) + (j : ℂ))) atImInfty (𝓝 0) := by
  have h := (qParam_tendsto_atImInfty (h := (w : ℝ)) (by exact_mod_cast hw)).comp
    (tendsto_T_zpow_atImInfty j)
  simpa only [Function.comp_def, coe_T_zpow_smul_eq, add_comm] using h

/-- At each ordinary cusp the actual negative logarithmic derivative has the
same regular germ, rescaled by the cusp width and evaluated at the shifted
cusp coordinate. The argument is nonzero sufficiently high in that cusp. -/
theorem exists_eventually_traceLogGerm_slash {P : Polynomial ℂ} (hP : P.Monic)
    (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ᶠ z : ℍ in atImInfty,
      levelSixTraceArgument P (γ • z : ℍ) ≠ 0 ∧
      (w : ℂ) * (negativeThetaLogDerivative (levelSixTraceArgument P) ∣[(2 : ℤ)] γ) z =
        traceLogGerm P (Periodic.qParam w ((z : ℂ) + (j : ℂ))) := by
  obtain ⟨w, hw, h6, j, hcoord⟩ := exists_levelSixAnalyticJ_cusp_scale γ
  refine ⟨w, hw, h6, j, ?_⟩
  let q (u : ℂ) := Periodic.qParam w (u + (j : ℂ))
  have he (u : ℍ) : normalizedTraceGerm P (q u) = q u ^ P.natDegree *
      levelSixTraceArgument P (integralMoebius γ u) := by
    obtain ⟨v, hv, hq⟩ := hcoord u
    rw [← show Periodic.qParam 1 (v : ℂ) = q u from hq,
      normalizedTraceGerm_qParam, integralMoebius_coe]
    simp only [levelSixTraceArgument, ofComplex_apply, hv]
  have hq : Tendsto (fun u : ℍ ↦ q u) atImInfty (𝓝 0) :=
    tendsto_qParam_translate_atImInfty hw j
  have hB := analyticAt_normalizedTraceGerm P
  have hn := hq.eventually (hB.continuousAt.eventually_ne
    ((normalizedTraceGerm_zero hP).trans_ne one_ne_zero))
  filter_upwards [hn, hq.eventually hB.eventually_analyticAt] with z hz ha
  refine ⟨?_, traceLogGerm_eq_slash hw j he hz ha.differentiableAt⟩
  intro h
  exact hz ((he z).trans (by rw [integralMoebius_coe, h, mul_zero]))

/-- At infinity no change of cusp width or phase occurs in the identity
between the log derivative and its analytic power series germ. -/
theorem eventually_traceLogGerm {P : Polynomial ℂ} (hP : P.Monic) :
    ∀ᶠ z : ℍ in atImInfty, levelSixTraceArgument P (z : ℂ) ≠ 0 ∧
      negativeThetaLogDerivative (levelSixTraceArgument P) z =
        traceLogGerm P (Periodic.qParam 1 (z : ℂ)) := by
  have hB := analyticAt_normalizedTraceGerm P
  have hq := qParam_tendsto_atImInfty one_pos
  have hn := hq.eventually (hB.continuousAt.eventually_ne
    ((normalizedTraceGerm_zero hP).trans_ne one_ne_zero))
  filter_upwards [hn, hq.eventually hB.eventually_analyticAt] with z hz ha
  have he := normalizedTraceGerm_qParam P z
  refine ⟨fun h ↦ hz (he.trans (by rw [h, mul_zero])), ?_⟩
  have h := traceLogGerm_eq_slash (γ := (1 : SL(2, ℤ))) (w := 1) one_pos 0
    (by
      intro u
      simpa only [Nat.cast_one, Int.cast_zero, add_zero, integralMoebius_coe, one_smul]
        using normalizedTraceGerm_qParam P u)
    (by simpa only [Nat.cast_one, Int.cast_zero, add_zero] using hz)
    (by simpa only [Nat.cast_one, Int.cast_zero, add_zero] using ha.differentiableAt)
  simpa only [Nat.cast_one, Int.cast_zero, add_zero, one_mul, SlashAction.slash_one] using h

end NewmanParity
