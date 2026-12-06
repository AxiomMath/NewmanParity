module

public import NewmanParity.LevelSixProperAction
public import NewmanParity.LevelSixCuspInjectivity
import all NewmanParity.LevelSixCuspInjectivity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Lindelof

/-!
# The proper open map defined by the level-six Hauptmodul

The actual function descends to the topological quotient by the projective
level-six action. Local holomorphy gives openness, and compact cusp truncations
give properness of the descended map. The set of critical values is countable.
-/

public section

open Complex Filter ModularGroup UpperHalfPlane Set Topology
open scoped MatrixGroups Manifold

namespace NewmanParity

/-- The point of the genuine analytic orbit space represented by `z`. -/
noncomputable abbrev levelSixAnalyticOrbitMk : ℍ → LevelSixAnalyticOrbit :=
  Quotient.mk (MulAction.orbitRel levelSixProjectiveGroup ℍ)

/-- The eta Hauptmodul descended to the actual orbit space. -/
noncomputable def levelSixAnalyticOrbitJ : LevelSixAnalyticOrbit → ℂ :=
  Quotient.lift levelSixAnalyticJ (by
    intro z w h
    obtain ⟨g, hg⟩ := h
    change g.val w = z at hg
    rw [← hg, levelSixAnalyticJ_invariant g.property])

@[simp] theorem levelSixAnalyticOrbitJ_mk (z : ℍ) :
    levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk z) = levelSixAnalyticJ z := by rfl

private theorem isOpenQuotientMap_levelSixAnalyticOrbitMk :
    IsOpenQuotientMap levelSixAnalyticOrbitMk :=
  MulAction.isOpenQuotientMap_quotientMk

private theorem continuous_levelSixAnalyticOrbitJ : Continuous levelSixAnalyticOrbitJ := by
  apply isOpenQuotientMap_levelSixAnalyticOrbitMk.isQuotientMap.continuous_iff.mpr
  exact mdifferentiable_levelSixAnalyticJ.continuous

private theorem analyticOnNhd_levelSixAnalyticJ :
    AnalyticOnNhd ℂ (levelSixAnalyticJ ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixAnalyticJ).analyticOnNhd
    isOpen_upperHalfPlaneSet

private theorem levelSixAnalyticJ_not_const : ¬ ∃ c : ℂ, ∀ z : ℍ, levelSixAnalyticJ z = c := by
  rintro ⟨c, hc⟩
  have h := tendsto_norm_levelSixAnalyticJ_cusp (1 : SL(2, ℤ))
  simp only [one_smul, hc] at h
  obtain ⟨z, hz⟩ := (tendsto_atTop.mp h (‖c‖ + 1)).exists
  linarith

private theorem levelSixAnalyticJ_chart_not_const :
    ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (levelSixAnalyticJ ∘ ofComplex) w = c := by
  rintro ⟨c, hc⟩
  apply levelSixAnalyticJ_not_const
  refine ⟨c, fun z ↦ ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply] using hc (z : ℂ) z.coe_im_pos

/-- The actual eta Hauptmodul is an open map on the upper half-plane. -/
theorem isOpenMap_levelSixAnalyticJ : IsOpenMap levelSixAnalyticJ := by
  have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have h := (analyticOnNhd_levelSixAnalyticJ.is_constant_or_isOpen hpre).resolve_left
    levelSixAnalyticJ_chart_not_const
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'

/-- The descended Hauptmodul is open on the genuine extended orbit space. -/
theorem isOpenMap_levelSixAnalyticOrbitJ : IsOpenMap levelSixAnalyticOrbitJ := by
  intro V hV
  have h := isOpenMap_levelSixAnalyticJ (levelSixAnalyticOrbitMk ⁻¹' V)
    (hV.preimage isOpenQuotientMap_levelSixAnalyticOrbitMk.continuous)
  have he : levelSixAnalyticJ '' (levelSixAnalyticOrbitMk ⁻¹' V) = levelSixAnalyticOrbitJ '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨levelSixAnalyticOrbitMk z, hz, levelSixAnalyticOrbitJ_mk z⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := isOpenQuotientMap_levelSixAnalyticOrbitMk.surjective x
      exact ⟨z, hx, (levelSixAnalyticOrbitJ_mk z).symm⟩
  rwa [he] at h

/-- The descended Hauptmodul is proper. This assertion uses compact
representatives for each bounded set of values, not compactness of `ℍ`. -/
theorem isProperMap_levelSixAnalyticOrbitJ : IsProperMap levelSixAnalyticOrbitJ := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_levelSixAnalyticOrbitJ, ?_⟩
  intro C hC
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  obtain ⟨K, hK, hrep⟩ := exists_isCompact_levelSix_representatives_of_norm_le R
  apply (hK.image isOpenQuotientMap_levelSixAnalyticOrbitMk.continuous).of_isClosed_subset
    (hC.isClosed.preimage continuous_levelSixAnalyticOrbitJ)
  rintro ⟨z⟩ hz
  change levelSixAnalyticJ z ∈ C at hz
  obtain ⟨g, hg⟩ := hrep z (hR _ hz)
  exact ⟨g.val z, hg, Quotient.sound (show MulAction.orbitRel levelSixProjectiveGroup ℍ
    (g.val z) z from ⟨g, rfl⟩)⟩

/-- The actual value at any upper-half-plane point whose chart derivative
vanishes is a critical value. -/
noncomputable def levelSixCriticalValues : Set ℂ :=
  levelSixAnalyticJ '' {z : ℍ | deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) = 0}

private theorem not_chart_deriv_eqOn_zero :
    ¬ EqOn (deriv (levelSixAnalyticJ ∘ ofComplex)) 0 upperHalfPlaneSet := by
  intro h
  exact levelSixAnalyticJ_chart_not_const
    (isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected analyticOnNhd_levelSixAnalyticJ.differentiableOn h)

/-- There are only countably many values of the actual Hauptmodul at which
some preimage has zero chart derivative. -/
theorem countable_levelSixCriticalValues : levelSixCriticalValues.Countable := by
  let f := deriv (levelSixAnalyticJ ∘ ofComplex)
  let A : Set ℂ := {w | w ∈ upperHalfPlaneSet ∧ f w = 0}
  let B : Set ℂ := {w | f w = 0}
  have hf : AnalyticOnNhd ℂ f upperHalfPlaneSet :=
    fun w hw ↦ (analyticOnNhd_levelSixAnalyticJ w hw).deriv
  have hB : Bᶜ ∈ codiscreteWithin upperHalfPlaneSet :=
    (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_halfSpace_im_gt 0).isPreconnected)
      |>.resolve_left not_chart_deriv_eqOn_zero
  have hA : IsDiscrete A := by
    simpa only [show A = upperHalfPlaneSet ∩ B from rfl, inter_comm] using
      isDiscrete_of_codiscreteWithin hB
  have hc : A.Countable := (HereditarilyLindelofSpace.isLindelof A).countable_of_isDiscrete hA
  have hp : (((↑) : ℍ → ℂ) ⁻¹' A).Countable := hc.preimage UpperHalfPlane.coe_injective
  have hi : {z : ℍ | f (z : ℂ) = 0}.Countable :=
    hp.mono fun z hz ↦ (show (z : ℂ) ∈ A from ⟨z.coe_im_pos, hz⟩)
  exact hi.image levelSixAnalyticJ

/-- Over a noncritical value, the descended Hauptmodul is injective on an
open neighborhood of each of its orbit preimages. -/
theorem exists_levelSixAnalyticOrbitJ_injOn_of_not_critical (x : LevelSixAnalyticOrbit)
    (hx : levelSixAnalyticOrbitJ x ∉ levelSixCriticalValues) :
    ∃ U : Set LevelSixAnalyticOrbit, IsOpen U ∧ x ∈ U ∧ Set.InjOn levelSixAnalyticOrbitJ U := by
  induction x using Quotient.inductionOn with
  | _ z =>
    have hz : deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) ≠ 0 :=
      fun h ↦ hx ⟨z, h, rfl⟩
    obtain ⟨V, hV, hzV, hinj⟩ := analyticAt_local_injOn
      (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos) hz
    let W := ((↑) : ℍ → ℂ) ⁻¹' V
    refine ⟨levelSixAnalyticOrbitMk '' W,
      isOpenQuotientMap_levelSixAnalyticOrbitMk.isOpenMap _ (hV.preimage continuous_coe),
      mem_image_of_mem levelSixAnalyticOrbitMk (show z ∈ W from hzV), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ _ ⟨t, ht, rfl⟩ he
    change levelSixAnalyticJ w = levelSixAnalyticJ t at he
    apply congrArg levelSixAnalyticOrbitMk
    apply UpperHalfPlane.coe_injective
    apply hinj hw ht
    simpa only [Function.comp_apply, ofComplex_apply] using he

end NewmanParity
