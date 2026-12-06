
import NewmanParity.LevelThreeJ
import Definitions.Def_ModularCurve_X0
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The two `j`-invariants in rational Laurent coordinates

The analytic identities for the actual eta quotient give identities for
both classical rational Laurent `j`-expansions in the same eta coordinate.
-/

open Complex Filter ModularForm PowerSeries UpperHalfPlane
open scoped Topology ArithmeticFunction.sigma LaurentSeries PowerSeries.WithPiTopology

namespace NewmanParity

noncomputable section

private def regularJ (q : ℂ) : ℂ := cuspFunction 1 E₄ q ^ 3 / etaProductAnalytic q ^ 24
private def regularT (q : ℂ) : ℂ := etaRatioAnalytic 1 q ^ 12

private def qParam₁ (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)

private theorem qParam₁_ne_zero (z : ℍ) : qParam₁ z ≠ 0 :=
  Function.Periodic.qParam_ne_zero _

private theorem qParam₁_scaleThree (z : ℍ) :
    qParam₁ (scalePoint 3 (by decide) z) = qParam₁ z ^ 3 := by
  unfold qParam₁ Function.Periodic.qParam
  rw [coe_scalePoint, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem q_mul_j (z : ℍ) : qParam₁ z * modularJ z = regularJ (qParam₁ z) := by
  have hq : ‖qParam₁ z‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos z.coe_im_pos
  have hΔ : discriminant z = qParam₁ z * etaProductAnalytic (qParam₁ z) ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod, etaProductAnalytic,
      ← (ModularForm.multipliable_one_sub_pow hq).tprod_pow]
    rfl
  have hE : cuspFunction 1 E₄ (qParam₁ z) = E₄ z :=
    SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  rw [modularJ, regularJ, hΔ, hE, ← mul_div_assoc, mul_div_mul_left _ _ (qParam₁_ne_zero z)]

private theorem q_mul_t (z : ℍ) : qParam₁ z * levelThreeAnalyticT z = regularT (qParam₁ z) :=
  qParam_mul_levelThreeAnalyticT z

private theorem analyticAt_etaProd : AnalyticAt ℂ etaProductAnalytic 0 :=
  differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))

private theorem analyticAt_cuspE4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL

private theorem regularJ_analytic : AnalyticAt ℂ regularJ 0 :=
  (analyticAt_cuspE4.fun_pow 3).fun_div (analyticAt_etaProd.fun_pow 24)
    (by simp [etaProductAnalytic])

private theorem regularT_analytic : AnalyticAt ℂ regularT 0 :=
  (analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 12

private theorem intEtaProduct_eq : ModularCurve.etaProd = etaProduct ℤ :=
  PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ

private theorem intEisenstein4_eq : ModularCurve.eisenstein4 = E4SeriesInt := by
  ext n
  simp [ModularCurve.eisenstein4, E4SeriesInt, ArithmeticFunction.sigma_apply, Nat.cast_sum]

private theorem complexTaylor_cuspE4 :
    complexTaylor (cuspFunction 1 E₄) = PowerSeries.map (Int.castRingHom ℂ) E4SeriesInt := by
  rw [map_E4SeriesInt_complex]
  ext n
  rw [coeff_complexTaylor, qExpansion_coeff, div_eq_mul_inv, mul_comm]

private theorem map_map_eq {R S A : Type*} [Semiring R] [Semiring S] [Semiring A]
    (g : S →+* A) (f : R →+* S) (p : PowerSeries R) :
    PowerSeries.map g (PowerSeries.map f p) = PowerSeries.map (g.comp f) p := by
  ext n
  simp [PowerSeries.coeff_map]

private theorem complexTaylor_regularJ : complexTaylor regularJ =
    PowerSeries.map (algebraMap ℚ ℂ) ModularCurve.jNumQ := by
  let f : ℂ → ℂ := fun q ↦ cuspFunction 1 E₄ q ^ 3
  let g : ℂ → ℂ := fun q ↦ etaProductAnalytic q ^ 24
  have hG : g 0 = 1 := by simp [g, etaProductAnalytic]
  have hg : AnalyticAt ℂ g 0 := analyticAt_etaProd.fun_pow 24
  have hf : AnalyticAt ℂ f 0 := analyticAt_cuspE4.fun_pow 3
  have he : regularJ = (fun q ↦ f q * (g q)⁻¹) := by
    funext q
    simp [regularJ, f, g, div_eq_mul_inv]
  rw [he, complexTaylor_mul hf (hg.fun_inv (by rw [hG]; exact one_ne_zero)),
    complexTaylor_inv hg hG,
    show complexTaylor f = complexTaylor (cuspFunction 1 E₄) ^ 3 from
      complexTaylor_pow analyticAt_cuspE4 3,
    show complexTaylor g = complexTaylor etaProductAnalytic ^ 24 from
      complexTaylor_pow analyticAt_etaProd 24,
    complexTaylor_cuspE4, complexTaylor_etaProductAnalytic, ModularCurve.jNumQ,
    map_map_eq]
  have h : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [h, ModularCurve.jNum, ModularCurve.dedekindEtaUnitInv,
    map_mul, map_pow, intEisenstein4_eq,
    map_invOfUnit_one _ _ ModularCurve.constantCoeff_dedekindEtaUnit,
    ModularCurve.dedekindEtaUnit, map_pow, intEtaProduct_eq, map_etaProduct]

private theorem complexTaylor_regularT : complexTaylor regularT =
    PowerSeries.map (algebraMap ℚ ℂ) (etaRatio ℚ ^ 12) := by
  unfold regularT
  rw [complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
    complexTaylor_etaRatioAnalytic 1 one_ne_zero, expand_one_apply, map_pow, map_etaRatio]

private theorem regularJ_zero : regularJ 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) complexTaylor_regularJ
  simpa [coeff_complexTaylor, coeff_zero_eq_constantCoeff] using h

private theorem regularT_zero : regularT 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) complexTaylor_regularT
  simpa [coeff_complexTaylor, coeff_zero_eq_constantCoeff] using h

private theorem exists_qParam₁ {q : ℂ} (hb : ‖q‖ < 1) (h0 : q ≠ 0) :
    ∃ z : ℍ, qParam₁ z = q :=
  ⟨⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one zero_lt_one hb h0⟩,
    Function.Periodic.qParam_right_inv one_ne_zero h0⟩

private theorem scale_source_relation {a b : ℂ}
    (h : a * b ^ 3 = (b + 27) * (b + 243) ^ 3) (x : ℂ) :
    x * a * (x * b) ^ 3 = (x * b + 27 * x) * (x * b + 243 * x) ^ 3 := by
  calc
    _ = x ^ 4 * (a * b ^ 3) := by ring
    _ = _ := by rw [h]; ring

private theorem scale_target_relation {a b : ℂ}
    (h : a * b = (b + 27) * (b + 3) ^ 3) (x : ℂ) :
    x ^ 3 * a * (x * b) = (x * b + 27 * x) * (x * b + 3 * x) ^ 3 := by
  calc
    _ = x ^ 4 * (a * b) := by ring
    _ = _ := by rw [h]; ring

private theorem regular_source_identity : (fun q ↦ regularJ q * regularT q ^ 3) =ᶠ[𝓝 (0 : ℂ)]
    (fun q ↦ (regularT q + 27 * q) * (regularT q + 243 * q) ^ 3) := by
  have hb : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_mem_nhds _ zero_lt_one
  refine hb.mono ?_
  intro q hq
  change regularJ q * regularT q ^ 3 = (regularT q + 27 * q) * (regularT q + 243 * q) ^ 3
  by_cases h0 : q = 0
  · rw [h0, regularJ_zero, regularT_zero]; ring
  obtain ⟨z, hqz⟩ := exists_qParam₁ (by simpa only [Metric.mem_ball, dist_zero_right] using hq) h0
  rw [← hqz]
  have hz : modularJ z = (levelThreeAnalyticT z + 27) * (levelThreeAnalyticT z + 243) ^ 3 /
      levelThreeAnalyticT z ^ 3 := modularJ_eq_levelThreeSourceJ z
  simpa only [q_mul_j z, q_mul_t z] using
    scale_source_relation ((eq_div_iff (pow_ne_zero 3 (levelThreeAnalyticT_ne_zero z))).mp hz)
      (qParam₁ z)

private theorem regular_target_identity : (fun q ↦ regularJ (q ^ 3) * regularT q) =ᶠ[𝓝 (0 : ℂ)]
    (fun q ↦ (regularT q + 27 * q) * (regularT q + 3 * q) ^ 3) := by
  have hb : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_mem_nhds _ zero_lt_one
  refine hb.mono ?_
  intro q hq
  change regularJ (q ^ 3) * regularT q = (regularT q + 27 * q) * (regularT q + 3 * q) ^ 3
  by_cases h0 : q = 0
  · rw [h0, zero_pow (by decide : 3 ≠ 0), regularJ_zero, regularT_zero]; ring
  obtain ⟨z, hqz⟩ := exists_qParam₁ (by simpa only [Metric.mem_ball, dist_zero_right] using hq) h0
  rw [← hqz]
  have hz : modularJ (scalePoint 3 (by decide) z) =
      (levelThreeAnalyticT z + 27) * (levelThreeAnalyticT z + 3) ^ 3 /
        levelThreeAnalyticT z := modularJ_scaleThree_eq_levelThreeTargetJ z
  have hJ : qParam₁ z ^ 3 * modularJ (scalePoint 3 (by decide) z) =
      regularJ (qParam₁ z ^ 3) := by
    rw [← qParam₁_scaleThree z]
    exact q_mul_j _
  simpa only [hJ, q_mul_t z] using
    scale_target_relation ((eq_div_iff (levelThreeAnalyticT_ne_zero z)).mp hz) (qParam₁ z)

private theorem analyticAt_cube_comp {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun q ↦ f (q ^ 3)) 0 := by
  have hf' : AnalyticAt ℂ f ((0 : ℂ) ^ 3) := by simpa using hf
  exact hf'.comp (f := fun q : ℂ ↦ q ^ 3) (show AnalyticAt ℂ (fun q : ℂ ↦ q ^ 3) 0 by fun_prop)

private theorem complexTaylor_expand {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (d : ℕ) (hd : d ≠ 0) :
    complexTaylor (fun q ↦ f (q ^ d)) = PowerSeries.expand d hd (complexTaylor f) := by
  let p := FormalMultilinearSeries.ofScalars ℂ
    ((PowerSeries.expand d hd (complexTaylor f)).coeff ·)
  have ht := hasFPowerSeriesAt_iff.mp hf.hasFPowerSeriesAt
  have hpow : Tendsto (fun q : ℂ ↦ q ^ d) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun q : ℂ ↦ q ^ d) 0 := by fun_prop
    simpa only [zero_pow hd] using h.tendsto
  have hmul : Function.Injective (fun n : ℕ ↦ d * n) := mul_right_injective₀ hd
  have h : HasFPowerSeriesAt (fun q ↦ f (q ^ d)) p 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [hpow.eventually ht] with t ht'
    let c (n : ℕ) := (t ^ d) ^ n * (complexTaylor f).coeff n
    have hs : HasSum c (f (t ^ d)) := by
      simpa only [c, coeff_complexTaylor, FormalMultilinearSeries.coeff_ofScalars,
        zero_add, smul_eq_mul] using ht'
    have hsum := (hasSum_extend_zero (f := c) hmul).mpr hs
    simp only [zero_add]
    refine hsum.congr_fun (fun n ↦ ?_)
    by_cases hn : d ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [Function.Injective.extend_apply hmul,
        FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_expand_mul]
      simp only [c, ← pow_mul, smul_eq_mul]
    · have hr : n ∉ Set.range (fun m : ℕ ↦ d * m) := by
        rintro ⟨m, rfl⟩
        exact hn (dvd_mul_right d m)
      rw [Function.extend_apply' _ _ _ hr, FormalMultilinearSeries.coeff_ofScalars,
        PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, smul_zero]
      rfl
  ext n
  have he := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  simpa only [p, coeff_complexTaylor, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) he

private theorem complexTaylor_linear (u : ℂ) :
    complexTaylor (fun q ↦ u * q) = PowerSeries.C u * PowerSeries.X := by
  have h := complexTaylor_eval (Polynomial.C u * Polynomial.X)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X] using h

private theorem complexTaylor_regularT_add_linear (u : ℂ) :
    complexTaylor (fun q ↦ regularT q + u * q) =
      PowerSeries.map (algebraMap ℚ ℂ) (etaRatio ℚ ^ 12) + PowerSeries.C u * PowerSeries.X := by
  rw [complexTaylor_add regularT_analytic (by fun_prop), complexTaylor_regularT,
    complexTaylor_linear]

private theorem analyticAt_regularT_add_linear (u : ℂ) :
    AnalyticAt ℂ (fun q ↦ regularT q + u * q) 0 :=
  regularT_analytic.fun_add (by fun_prop)

private theorem complexTaylor_regularJ_cube : complexTaylor (fun q ↦ regularJ (q ^ 3)) =
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.expand 3 (by decide) ModularCurve.jNumQ) := by
  rw [complexTaylor_expand regularJ_analytic 3 (by decide), complexTaylor_regularJ]
  ext n
  by_cases hn : 3 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    simp only [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · simp only [PowerSeries.coeff_expand_of_not_dvd _ _ _ hn, PowerSeries.coeff_map, map_zero]

private theorem taylor_source_identity :
    ModularCurve.jNumQ * (etaRatio ℚ ^ 12) ^ 3 =
      (etaRatio ℚ ^ 12 + PowerSeries.C 27 * PowerSeries.X) *
        (etaRatio ℚ ^ 12 + PowerSeries.C 243 * PowerSeries.X) ^ 3 := by
  have h := complexTaylor_eq_of_eventuallyEq regular_source_identity
  rw [complexTaylor_mul regularJ_analytic (regularT_analytic.fun_pow 3),
    complexTaylor_pow regularT_analytic, complexTaylor_regularJ, complexTaylor_regularT,
    complexTaylor_mul (analyticAt_regularT_add_linear 27)
      ((analyticAt_regularT_add_linear 243).fun_pow 3),
    complexTaylor_pow (analyticAt_regularT_add_linear 243),
    complexTaylor_regularT_add_linear, complexTaylor_regularT_add_linear] at h
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  simpa only [map_pow, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X,
    map_ofNat] using h

private theorem taylor_target_identity :
    PowerSeries.expand 3 (by decide) ModularCurve.jNumQ * etaRatio ℚ ^ 12 =
      (etaRatio ℚ ^ 12 + PowerSeries.C 27 * PowerSeries.X) *
        (etaRatio ℚ ^ 12 + PowerSeries.C 3 * PowerSeries.X) ^ 3 := by
  have h := complexTaylor_eq_of_eventuallyEq regular_target_identity
  rw [complexTaylor_mul (analyticAt_cube_comp regularJ_analytic) regularT_analytic,
    complexTaylor_regularJ_cube, complexTaylor_regularT,
    complexTaylor_mul (analyticAt_regularT_add_linear 27)
      ((analyticAt_regularT_add_linear 3).fun_pow 3),
    complexTaylor_pow (analyticAt_regularT_add_linear 3),
    complexTaylor_regularT_add_linear, complexTaylor_regularT_add_linear] at h
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  simpa only [map_pow, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X,
    map_ofNat] using h

private theorem qExpand_three_ofPowerSeries (f : PowerSeries ℚ) :
    ModularCurve.qExpand ℚ 3 (HahnSeries.ofPowerSeries ℤ ℚ f) =
      HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.expand 3 (by decide) f) := by
  ext k
  by_cases hk : (3 : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    change (ModularCurve.qExpand ℚ 3 (HahnSeries.ofPowerSeries ℤ ℚ f)).coeff
      (((3 : ℕ) : ℤ) * m) = _
    rw [ModularCurve.qExpand_coeff_mul]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      change (HahnSeries.ofPowerSeries ℤ ℚ f).coeff (m : ℤ) =
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.expand 3 (by decide) f)).coeff
          (((3 : ℕ) : ℤ) * (m : ℤ))
      rw [← Int.natCast_mul, HahnSeries.ofPowerSeries_apply_coeff,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul]
    · rw [ModularCurve.ofPowerSeries_coeff_of_neg _ (by omega : m < 0),
        ModularCurve.ofPowerSeries_coeff_of_neg _ (by omega : (3 : ℤ) * m < 0)]
  · rw [ModularCurve.qExpand_coeff_of_not_dvd 3 _ hk]
    by_cases hm : 0 ≤ k
    · lift k to ℕ using hm
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_of_not_dvd _ _ _
        (fun h ↦ hk (Int.natCast_dvd_natCast.mpr h))]
    · rw [ModularCurve.ofPowerSeries_coeff_of_neg _ (by omega : k < 0)]

private abbrev pole : LaurentSeries ℚ := HahnSeries.single (-1) 1
private abbrev variableSeries : LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X

private theorem pole_mul_variableSeries : pole * variableSeries = 1 := by
  rw [variableSeries, HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]

private theorem pole_cube : pole ^ 3 = (HahnSeries.single (-3) 1 : LaurentSeries ℚ) := by
  rw [HahnSeries.single_pow, one_pow]
  norm_num

private theorem transverse_scaling {R : Type*} [CommRing R] {u x : R} (hux : u * x = 1)
    (b c : R) : u * (b + c * x) = u * b + c := by
  rw [mul_add, mul_left_comm u c x, hux, mul_one]

/-- The formal Laurent expansion of the source `j`-invariant of the
cyclic three-isogeny, in the eta coordinate `t`. -/
theorem jq_eq_levelThreeT : ModularCurve.jq =
    (levelThreeT ℚ + 27) * (levelThreeT ℚ + 243) ^ 3 / levelThreeT ℚ ^ 3 := by
  have ht : levelThreeT ℚ ≠ 0 := fun h ↦ by simpa [h] using coeff_neg_one_levelThreeT ℚ
  apply (eq_div_iff (pow_ne_zero 3 ht)).2
  let a := HahnSeries.ofPowerSeries ℤ ℚ ModularCurve.jNumQ
  let b := HahnSeries.ofPowerSeries ℤ ℚ (etaRatio ℚ ^ 12)
  change pole * a * (pole * b) ^ 3 = (pole * b + 27) * (pole * b + 243) ^ 3
  have h : a * b ^ 3 = (b + 27 * variableSeries) * (b + 243 * variableSeries) ^ 3 := by
    simpa only [a, b, variableSeries, map_mul, map_add, map_pow, HahnSeries.ofPowerSeries_C,
      map_ofNat] using
      congrArg (HahnSeries.ofPowerSeries ℤ ℚ) taylor_source_identity
  calc
    _ = pole ^ 4 * (a * b ^ 3) := by ring
    _ = (pole * (b + 27 * variableSeries)) * (pole * (b + 243 * variableSeries)) ^ 3 := by
      rw [h]; ring
    _ = _ := by
      rw [transverse_scaling pole_mul_variableSeries, transverse_scaling pole_mul_variableSeries]

/-- The same eta coordinate describes the formal Laurent expansion of the
quotient curve's `j`-invariant, namely `j(q³)`. -/
theorem jqN_three_eq_levelThreeT : ModularCurve.jqN 3 =
    (levelThreeT ℚ + 27) * (levelThreeT ℚ + 3) ^ 3 / levelThreeT ℚ := by
  have ht : levelThreeT ℚ ≠ 0 := fun h ↦ by simpa [h] using coeff_neg_one_levelThreeT ℚ
  apply (eq_div_iff ht).2
  rw [ModularCurve.jqN, ModularCurve.jq, map_mul, ModularCurve.qExpand_single,
    qExpand_three_ofPowerSeries]
  let a := HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.expand 3 (by decide) ModularCurve.jNumQ)
  let b := HahnSeries.ofPowerSeries ℤ ℚ (etaRatio ℚ ^ 12)
  change (HahnSeries.single (-3) 1 : LaurentSeries ℚ) * a * (pole * b) =
    (pole * b + 27) * (pole * b + 3) ^ 3
  have h : a * b = (b + 27 * variableSeries) * (b + 3 * variableSeries) ^ 3 := by
    simpa only [a, b, variableSeries, map_mul, map_add, map_pow, HahnSeries.ofPowerSeries_C,
      map_ofNat] using
      congrArg (HahnSeries.ofPowerSeries ℤ ℚ) taylor_target_identity
  rw [← pole_cube]
  calc
    _ = pole ^ 4 * (a * b) := by ring
    _ = (pole * (b + 27 * variableSeries)) * (pole * (b + 3 * variableSeries)) ^ 3 := by
      rw [h]; ring
    _ = _ := by
      rw [transverse_scaling pole_mul_variableSeries, transverse_scaling pole_mul_variableSeries]

end

end NewmanParity
