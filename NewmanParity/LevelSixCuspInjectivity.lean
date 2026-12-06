module

public import NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.EtaAnalytic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Injectivity in the width-one cusp coordinate

The reciprocal of the actual eta Hauptmodul extends analytically across
`q = 0` with derivative one. Its local injectivity therefore identifies
all sufficiently high preimages with integer translates of each other.
-/

public section

open Complex Filter ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology

namespace NewmanParity

private theorem analyticAt_local_injOn {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ Set.InjOn f U := by
  have h := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := h.toOpenPartialHomeomorph f
  exact ⟨e.source, e.open_source, h.mem_toOpenPartialHomeomorph_source, e.injOn⟩

private noncomputable def normalizedCuspJ (q : ℂ) : ℂ :=
  levelSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / levelSixRegularAnalyticU q

private noncomputable def reciprocalCuspJ (q : ℂ) : ℂ := q / normalizedCuspJ q

private theorem normalizedCuspJ_zero : normalizedCuspJ 0 = 1 := by
  simp [normalizedCuspJ, levelSixRegularAnalyticU, etaProductAnalytic]

private theorem analyticAt_normalizedCuspJ : AnalyticAt ℂ normalizedCuspJ 0 := by
  have hA := analyticAt_levelSixRegularAnalyticU
  have hA₀ : levelSixRegularAnalyticU 0 ≠ 0 := by
    simp [levelSixRegularAnalyticU, etaProductAnalytic]
  exact (hA.add (analyticAt_const.mul analyticAt_id)).add
    ((analyticAt_const.mul (analyticAt_id.pow 2)).div hA hA₀)

private theorem analyticAt_reciprocalCuspJ : AnalyticAt ℂ reciprocalCuspJ 0 :=
  analyticAt_id.div analyticAt_normalizedCuspJ (by simp [normalizedCuspJ_zero])

private theorem deriv_reciprocalCuspJ_zero : deriv reciprocalCuspJ 0 = 1 := by
  have hd := (hasDerivAt_id (0 : ℂ)).div analyticAt_normalizedCuspJ.differentiableAt.hasDerivAt
    (by simp [normalizedCuspJ_zero])
  change HasDerivAt reciprocalCuspJ _ 0 at hd
  simpa [normalizedCuspJ_zero] using hd.deriv

private theorem reciprocalCuspJ_qParam (z : ℍ) :
    reciprocalCuspJ (Function.Periodic.qParam 1 (z : ℂ)) = (levelSixAnalyticJ z)⁻¹ := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  have h : q * levelSixAnalyticJ z = normalizedCuspJ q := qParam_mul_levelSixAnalyticJ z
  change q / normalizedCuspJ q = _
  rw [← h, div_mul_eq_div_div, div_self (Function.Periodic.qParam_ne_zero (h := 1) _), one_div]

private theorem exists_T_zpow_smul_of_qParam_eq {z w : ℍ}
    (h : Function.Periodic.qParam 1 (z : ℂ) = Function.Periodic.qParam 1 (w : ℂ)) :
    ∃ m : ℤ, T ^ m • z = w := by
  obtain ⟨a, ha⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero (z : ℂ)
  obtain ⟨b, hb⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero (w : ℂ)
  rw [h, hb, ofReal_one, mul_one, mul_one] at ha
  refine ⟨a - b, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_T_zpow_smul_eq, Int.cast_sub]
  linear_combination -ha

/-- Above a sufficiently high horizontal line, equal values of the actual
Hauptmodul imply that the points differ by an integer translation. -/
theorem levelSixAnalyticJ_eq_of_high_mem_translation_orbit :
    ∃ Y : ℝ, ∀ {z w : ℍ}, Y < z.im → Y < w.im →
      levelSixAnalyticJ z = levelSixAnalyticJ w → ∃ m : ℤ, T ^ m • z = w := by
  obtain ⟨U, hU, h₀, hinj⟩ := analyticAt_local_injOn analyticAt_reciprocalCuspJ
    (by rw [deriv_reciprocalCuspJ_zero]; exact one_ne_zero)
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  have hq : ∀ᶠ z : ℍ in atImInfty, q z ∈ U :=
    qParam_tendsto_atImInfty one_pos (hU.mem_nhds h₀)
  rw [atImInfty, eventually_comap, eventually_atTop] at hq
  obtain ⟨Y, hY⟩ := hq
  refine ⟨Y, fun {z w} hz hw he ↦ exists_T_zpow_smul_of_qParam_eq ?_⟩
  apply hinj (hY z.im hz.le z rfl) (hY w.im hw.le w rfl)
  rw [reciprocalCuspJ_qParam, reciprocalCuspJ_qParam, he]

/-- Every sufficiently large Hauptmodul value has at most one extended
projective orbit of preimages. -/
theorem levelSixAnalyticJ_large_fiber_single_orbit :
    ∃ R : ℝ, ∀ {z w : ℍ}, R < ‖levelSixAnalyticJ z‖ →
      levelSixAnalyticJ z = levelSixAnalyticJ w →
        ∃ g : levelSixProjectiveGroup, g.val z = w := by
  obtain ⟨Y, hY⟩ := levelSixAnalyticJ_eq_of_high_mem_translation_orbit
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  refine ⟨R, fun {z w} hz he ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR z hz
  obtain ⟨k, hk⟩ := hR w (he ▸ hz)
  obtain ⟨m, hm⟩ := hY hg hk (by rw [levelSixAnalyticJ_invariant g.property,
    levelSixAnalyticJ_invariant k.property, he])
  let t := gammaSixProjective (gammaSixOfDvd T (by simp))
  have ht : (t ^ m).val = levelSixGammaPerm (gammaSixOfDvd T (by simp) ^ m) := by
    change (_ : Equiv.Perm ℍ) ^ m = _
    rw [map_zpow]
    rfl
  refine ⟨k⁻¹ * t ^ m * g, ?_⟩
  change (k.val⁻¹ * (t ^ m).val * g.val) z = w
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, levelSixGammaPerm_apply]
  rw [show ((↑(gammaSixOfDvd T (by simp) ^ m) : SL(2, ℤ))) = T ^ m from rfl, hm]
  exact k.val.symm_apply_apply w

end NewmanParity
