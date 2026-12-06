module

public import NewmanParity.EtaTaylor
public import NewmanParity.PowerSeriesAnalyticSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local Taylor expansions in cusp coordinates

A germ at the punctured cusp determines all coefficients of the removable
continuation, without requiring global convergence of the germ over the disc.
-/

public section

open Complex Function UpperHalfPlane Filter
open scoped Topology

namespace NewmanParity

private noncomputable def scalarSeries (P : PowerSeries ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ P.coeff n)

private theorem scalarSeries_apply (P : PowerSeries ℂ) (n : ℕ) (q : ℂ) :
    scalarSeries P n (fun _ ↦ q) = P.coeff n * q ^ n := by
  simp [scalarSeries, FormalMultilinearSeries.ofScalars, Finset.prod_const]

/-- Taylor coefficients sum to the analytic germ sufficiently near the center. -/
theorem eventually_powerSeriesHasSum_complexTaylor {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ q : ℂ in 𝓝 0, PowerSeriesHasSum (complexTaylor f) q (f q) := by
  have h : HasFPowerSeriesAt f (scalarSeries (complexTaylor f)) 0 := by
    simpa [scalarSeries] using hf.hasFPowerSeriesAt
  filter_upwards [h.eventually_hasSum] with q hq
  simpa only [PowerSeriesHasSum, scalarSeries_apply, zero_add] using hq

private theorem hasFPowerSeriesAt_of_eventually_powerSeriesHasSum {f : ℂ → ℂ}
    {P : PowerSeries ℂ} (h : ∀ᶠ q : ℂ in 𝓝 0, PowerSeriesHasSum P q (f q)) :
    HasFPowerSeriesAt f (scalarSeries P) 0 := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r, hr, hrε⟩ := exists_between hε
  let ρ : NNReal := ⟨r, hr.le⟩
  have hr₀ : (0 : ENNReal) < ρ := by exact_mod_cast hr
  refine ⟨ρ, ?_, hr₀, ?_⟩
  · have hs : PowerSeriesHasSum P (r : ℂ) (f (r : ℂ)) := he (by
      simpa [Metric.mem_ball, Complex.norm_real, abs_of_nonneg hr.le] using hrε)
    let : FiniteDimensional ℝ ℂ := basisOneI.finiteDimensional_of_finite
    apply FormalMultilinearSeries.le_radius_of_summable
    have hs' : HasSum (fun n : ℕ ↦ P.coeff n * (r : ℂ)^n) (f (r : ℂ)) := hs
    simp only [scalarSeries, FormalMultilinearSeries.ofScalars_norm]
    change Summable (fun n : ℕ ↦ ‖P.coeff n‖ * r ^ n)
    simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg hr.le]
      using hs'.summable.norm
  · intro q hq
    have hq' : q ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.eball_coe, Metric.mem_ball] at hq
      exact Metric.mem_ball.mpr (hq.trans hrε)
    have hq'' : PowerSeriesHasSum P q (f q) := he hq'
    simpa only [PowerSeriesHasSum, scalarSeries_apply, zero_add] using hq''

/-- A local convergent scalar series is the Taylor series of its analytic sum. -/
theorem complexTaylor_eq_of_eventually_powerSeriesHasSum {f : ℂ → ℂ} {P : PowerSeries ℂ}
    (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ q : ℂ in 𝓝 0, PowerSeriesHasSum P q (f q)) :
    complexTaylor f = P := by
  have h₁ : HasFPowerSeriesAt f (scalarSeries (complexTaylor f)) 0 := by
    simpa [scalarSeries] using hf.hasFPowerSeriesAt
  have h₂ := hasFPowerSeriesAt_of_eventually_powerSeriesHasSum h
  ext n
  simpa only [scalarSeries_apply, one_pow, mul_one] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1))
      (h₁.eq_formalMultilinearSeries h₂)

/-- The actual analytic substitution `q ↦ a q^n` induces formal rescaling
followed by dilation. -/
theorem complexTaylor_rescale_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    complexTaylor (fun q ↦ f (a * q ^ n)) =
      (PowerSeries.rescale a (complexTaylor f)).expand n hn := by
  let g : ℂ → ℂ := fun q ↦ a * q ^ n
  have hg : AnalyticAt ℂ g 0 := analyticAt_const.fun_mul (analyticAt_id.fun_pow n)
  have hg₀ : g 0 = 0 := by simp [g, hn]
  have hf' : AnalyticAt ℂ f (g 0) := hg₀.symm ▸ hf
  apply complexTaylor_eq_of_eventually_powerSeriesHasSum (hf'.comp hg)
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_powerSeriesHasSum_complexTaylor hf)] with q hq
  exact hq.rescale.expand hn

/-- Near a cusp, equality with a regular germ fixes the width-`h` expansion. -/
theorem qExpansion_eq_complexTaylor_of_eventually {f : ℍ → ℂ} {g : ℂ → ℂ}
    {h : ℝ} (hh : 0 < h) (hg : ContinuousAt g 0)
    (he : ∀ᶠ z : ℍ in atImInfty, f z = g (Periodic.qParam h (z : ℂ))) :
    qExpansion h f = complexTaylor g := by
  have H : UpperHalfPlane.cuspFunction h f =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    have ht : Tendsto (fun q : ℂ ↦ ofComplex (Periodic.invQParam h q))
        (𝓝[≠] 0) atImInfty := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hh)
    filter_upwards [ht.eventually he, self_mem_nhdsWithin, nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1))] with q hq hne hb
    have hq' : q ≠ 0 := hne
    have hb' : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hb
    have him := Periodic.im_invQParam_pos_of_norm_lt_one hh hb' hq'
    have hparam : Periodic.qParam h (ofComplex (Periodic.invQParam h q) : ℂ) = q := by
      rw [ofComplex_apply_of_im_pos him]
      exact Periodic.qParam_right_inv hh.ne' hq'
    rw [UpperHalfPlane.cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hq',
      Function.comp_apply, hq, hparam]
  have hzero : UpperHalfPlane.cuspFunction h f 0 = g 0 := by
    rw [UpperHalfPlane.cuspFunction, Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' H.symm).limUnder_eq
  have hfull : UpperHalfPlane.cuspFunction h f =ᶠ[𝓝 (0 : ℂ)] g := by
    change ∀ᶠ q : ℂ in 𝓝 0, UpperHalfPlane.cuspFunction h f q = g q
    rw [← nhdsNE_sup_pure, Filter.eventually_sup]
    exact ⟨H, hzero⟩
  ext n
  rw [qExpansion_coeff, coeff_complexTaylor, hfull.iteratedDeriv_eq, div_eq_inv_mul]

end NewmanParity
