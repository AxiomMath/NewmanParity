module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Holomorphic power coordinates

Factor a nonconstant holomorphic germ as a power times a nonvanishing
analytic factor. Taking a logarithm of the factor normalized to one gives
an analytic root, hence a power coordinate with derivative one. In particular,
a locally injective holomorphic function has nonzero derivative.
-/

public section

open Complex Filter Set Topology
open scoped Real

namespace NewmanParity

/-- In a local coordinate with derivative one, a nonconstant analytic germ
is a nonzero constant multiple of a positive power plus its value. -/
theorem exists_analytic_power_coordinate {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    ∃ (n : ℕ) (C : ℂ) (u : ℂ → ℂ), 0 < n ∧ C ≠ 0 ∧ u z = 0 ∧
      AnalyticAt ℂ u z ∧ HasDerivAt u 1 z ∧
      analyticOrderAt (fun w ↦ f w - f z) z = n ∧
      ∀ᶠ w in 𝓝 z, f w - f z = C * u w ^ n := by
  let F (w : ℂ) := f w - f z
  have hF : AnalyticAt ℂ F z := hf.sub analyticAt_const
  have hFn : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := by simp [F, sub_eq_zero, hnc]
  obtain ⟨n, g, hg, hg₀, he⟩ := hF.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hFn
  have hn : 0 < n := by
    by_contra! hn
    have h := he.self_of_nhds
    simp [F, Nat.eq_zero_of_le_zero hn] at h
    exact hg₀ h.symm
  have horder : analyticOrderAt F z = n :=
    hF.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg₀, he⟩
  let C := g z
  let a (w : ℂ) := g w / C
  let r (w : ℂ) := exp (log (a w) / (n : ℂ))
  let u (w : ℂ) := (w - z) * r w
  have ha₁ : a z = 1 := div_self hg₀
  have ha : AnalyticAt ℂ a z := hg.div_const
  have hlog : AnalyticAt ℂ log (a z) := by rw [ha₁]; exact analyticAt_clog one_mem_slitPlane
  have hr : AnalyticAt ℂ r z := analyticAt_cexp.comp (hlog.comp ha).div_const
  have hr₁ : r z = 1 := by simp [r, ha₁, log_one]
  have hu : AnalyticAt ℂ u z := (analyticAt_id.sub analyticAt_const).mul hr
  have hu₀ : u z = 0 := by simp [u]
  have hD := ((hasDerivAt_id z).sub_const z).mul hr.differentiableAt.hasDerivAt
  change HasDerivAt u _ z at hD
  have hu' : HasDerivAt u 1 z := by simpa [hr₁] using hD
  refine ⟨n, C, u, hn, hg₀, hu₀, hu, hu', horder, ?_⟩
  have ha₀ : ∀ᶠ w in 𝓝 z, a w ≠ 0 := ha.continuousAt.eventually_ne (by simp [ha₁])
  filter_upwards [he, ha₀] with w hF' ha'
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrp : r w ^ n = a w := by
    change exp (log (a w) / (n : ℂ)) ^ n = a w
    rw [← exp_natCast_mul, ← mul_div_assoc, mul_div_cancel_left₀ (log (a w)) hn₀, exp_log ha']
  change F w = C * ((w - z) * r w) ^ n
  rw [hF', smul_eq_mul, mul_pow, hrp]
  change _ = C * ((w - z) ^ n * (g w / C))
  field_simp [show C ≠ 0 from hg₀]

/-- A holomorphic germ that is injective on a neighborhood is unramified. -/
theorem deriv_ne_zero_of_locally_injOn {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {V : Set ℂ} (hV : V ∈ 𝓝 z) (hinj : Set.InjOn f V) :
    deriv f z ≠ 0 := by
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
    intro h
    have hV' : ∀ᶠ w in 𝓝 z, w ∈ V := hV
    have h₀ : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
    obtain ⟨w, hwV, hwf, hwne⟩ :=
      ((hV'.filter_mono nhdsWithin_le_nhds).and ((h.filter_mono nhdsWithin_le_nhds).and h₀)).exists
    exact hwne (hinj hwV hV'.self_of_nhds hwf)
  obtain ⟨n, C, u, hn, _, hu₀, hu, hu', horder, heq⟩ := exists_analytic_power_coordinate hf hnc
  suffices n = 1 by
    intro h
    have horder' := hf.analyticOrderAt_deriv_add_one
    rw [horder, this, Nat.cast_one] at horder'
    have hzero : analyticOrderAt (deriv f) z = 0 := by simpa using horder'
    exact (hf.deriv.analyticOrderAt_eq_zero.mp hzero) h
  by_contra hn₁
  let ω := exp (2 * π * I / (n : ℂ))
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn.ne'
  have hωne : ω ≠ 1 := by
    intro h
    have hdvd := hω.dvd_of_pow_eq_one (l := 1) (by simp [h])
    exact hn₁ (Nat.dvd_one.mp hdvd)
  have huS : HasStrictDerivAt u 1 z := hu'.deriv ▸ hu.hasStrictDerivAt
  have huE := huS.hasStrictFDerivAt_equiv one_ne_zero
  let W := V ∩ {w | f w - f z = C * u w ^ n}
  have hW : W ∈ 𝓝 z := inter_mem hV heq
  have hU : u '' W ∈ 𝓝 (0 : ℂ) := by
    rw [← hu₀, ← huE.map_nhds_eq_of_equiv]
    exact image_mem_map hW
  have hW₁ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ u '' W :=
    (show ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ u '' W from hU).filter_mono nhdsWithin_le_nhds
  have hW₂ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), ω * y ∈ u '' W := by
    have ht : Tendsto (ω * · : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (ω * · : ℂ → ℂ) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hcont.tendsto (0 : ℂ)
    exact (show ∀ᶠ y in 𝓝 (0 : ℂ), ω * y ∈ u '' W from ht hU).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ≠ 0 := self_mem_nhdsWithin
  obtain ⟨y, ⟨w, hw, huw⟩, ⟨t, ht, hut⟩, hy⟩ := (hW₁.and (hW₂.and h₀)).exists
  have hp : (ω * y) ^ n = y ^ n := by rw [mul_pow, hω.pow_eq_one, one_mul]
  have hsub : f w - f z = f t - f z := by
    exact hw.2.trans ((congrArg (C * ·) (by rw [huw, hut, hp])).trans ht.2.symm)
  have hw_t := hinj hw.1 ht.1 (sub_left_inj.mp hsub)
  have he : ω * y = 1 * y := by rw [← hut, ← huw, hw_t, one_mul]
  exact hωne (mul_right_cancel₀ hy he)

end NewmanParity
