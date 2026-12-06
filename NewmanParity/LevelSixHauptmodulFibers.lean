module

public import NewmanParity.LevelSixOrbitMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Separation of actual extended level-six orbits by the eta Hauptmodul

The set of values with at least two orbit preimages is open. At a regular
value where there is at most one orbit preimage, properness and a local
inverse give the same upper bound for every nearby value. The complement
of the countable critical values is connected and meets the region of
cusp injectivity. Therefore the open set of multiple fibers is empty.
-/

public section

open Complex Filter UpperHalfPlane Set Topology
open scoped MatrixGroups

namespace NewmanParity

private def multipleOrbitValues : Set ℂ :=
  {c | ∃ x y : LevelSixAnalyticOrbit, x ≠ y ∧
    levelSixAnalyticOrbitJ x = c ∧ levelSixAnalyticOrbitJ y = c}

private theorem isOpen_multipleOrbitValues : IsOpen multipleOrbitValues := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  obtain ⟨x, y, hxy, hx, hy⟩ := hc
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
  let W := (levelSixAnalyticOrbitJ '' U) ∩ (levelSixAnalyticOrbitJ '' V)
  have hW : IsOpen W := (isOpenMap_levelSixAnalyticOrbitJ _ hU).inter
    (isOpenMap_levelSixAnalyticOrbitJ _ hV)
  have hcW : c ∈ W := ⟨⟨x, hxU, hx⟩, ⟨y, hyV, hy⟩⟩
  apply mem_of_superset (hW.mem_nhds hcW)
  rintro w ⟨⟨x', hx', hfx'⟩, ⟨y', hy', hfy'⟩⟩
  exact ⟨x', y', fun h ↦ (Set.disjoint_left.mp hdisj hx') (h ▸ hy'), hfx', hfy'⟩

private theorem mem_interior_singleOrbitValues {c : ℂ} (hc : c ∉ levelSixCriticalValues)
    (h : c ∉ multipleOrbitValues) : c ∈ interior multipleOrbitValuesᶜ := by
  have hclosed := isProperMap_levelSixAnalyticOrbitJ.isClosedMap
  suffices ∃ U : Set LevelSixAnalyticOrbit, IsOpen U ∧
      levelSixAnalyticOrbitJ ⁻¹' {c} ⊆ U ∧ Set.InjOn levelSixAnalyticOrbitJ U by
    obtain ⟨U, hU, hsub, hinj⟩ := this
    let V := (levelSixAnalyticOrbitJ '' Uᶜ)ᶜ
    have hV : IsOpen V := (hclosed _ hU.isClosed_compl).isOpen_compl
    have hcV : c ∈ V := by
      rintro ⟨x, hx, rfl⟩
      exact hx (hsub rfl)
    apply mem_interior.mpr ⟨V, ?_, hV, hcV⟩
    rintro d hd ⟨x, y, hxy, hx, hy⟩
    have hxU : x ∈ U := by
      by_contra hxU
      exact hd ⟨x, hxU, hx⟩
    have hyU : y ∈ U := by
      by_contra hyU
      exact hd ⟨y, hyU, hy⟩
    exact hxy (hinj hxU hyU (hx.trans hy.symm))
  by_cases hr : ∃ x, levelSixAnalyticOrbitJ x = c
  · obtain ⟨x, hx⟩ := hr
    have hx' : levelSixAnalyticOrbitJ x ∉ levelSixCriticalValues := hx.symm ▸ hc
    obtain ⟨U, hU, hm, hi⟩ := exists_levelSixAnalyticOrbitJ_injOn_of_not_critical x hx'
    refine ⟨U, hU, fun y hy ↦ ?_, hi⟩
    have hxy : x = y := Classical.not_not.mp (fun hxy ↦ h ⟨x, y, hxy, hx, hy⟩)
    exact hxy ▸ hm
  · exact ⟨∅, isOpen_empty, fun x hx ↦ (hr ⟨x, hx⟩).elim, Set.injOn_empty _⟩

private theorem singleOrbit_of_large_value : ∃ R : ℝ, ∀ c, R < ‖c‖ → c ∉ multipleOrbitValues := by
  obtain ⟨R, hR⟩ := levelSixAnalyticJ_large_fiber_single_orbit
  refine ⟨R, fun c hc ↦ ?_⟩
  rintro ⟨⟨z⟩, ⟨w⟩, hne, hz, hw⟩
  change levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk z) = c at hz
  change levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk w) = c at hw
  rw [levelSixAnalyticOrbitJ_mk] at hz hw
  obtain ⟨g, hg⟩ := hR (hz.symm ▸ hc) (hz.trans hw.symm)
  exact hne (Quotient.sound (show MulAction.orbitRel levelSixProjectiveGroup ℍ w z
    from ⟨g, hg⟩)).symm

private theorem one_lt_complex_rank : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

private theorem isEmpty_multipleOrbitValues : multipleOrbitValues = ∅ := by
  let D := levelSixCriticalValuesᶜ
  have hPath : IsPathConnected D :=
    countable_levelSixCriticalValues.isPathConnected_compl_of_one_lt_rank one_lt_complex_rank
  have hD : IsPreconnected D := hPath.isConnected.isPreconnected
  have hDense : Dense D := countable_levelSixCriticalValues.dense_compl ℝ
  obtain ⟨R, hR⟩ := singleOrbit_of_large_value
  let V := {c : ℂ | R < ‖c‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hVne : V.Nonempty := by
    refine ⟨(↑(max R 0 + 1) : ℂ), ?_⟩
    change R < ‖(↑(max R 0 + 1) : ℂ)‖
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact (le_max_left _ _).trans_lt (by linarith)
  obtain ⟨c, hcV, hcD⟩ := hDense.inter_open_nonempty V hV hVne
  let U := interior multipleOrbitValuesᶜ
  have hcover : D ⊆ multipleOrbitValues ∪ U := by
    intro d hd
    by_cases hm : d ∈ multipleOrbitValues
    · exact Or.inl hm
    · exact Or.inr (mem_interior_singleOrbitValues hd hm)
  have hdisj : Disjoint multipleOrbitValues U :=
    disjoint_compl_right.mono_right interior_subset
  have hsub : D ⊆ U := hD.subset_right_of_subset_union isOpen_multipleOrbitValues
    isOpen_interior hdisj hcover ⟨c, hcD, mem_interior_singleOrbitValues hcD (hR _ hcV)⟩
  rw [eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨e, he, heD⟩ := hDense.inter_open_nonempty multipleOrbitValues isOpen_multipleOrbitValues
    ⟨d, hd⟩
  exact (Set.disjoint_left.mp hdisj he) (hsub heD)

/-- The actual eta Hauptmodul is injective on the extended projective orbit space. -/
theorem injective_levelSixAnalyticOrbitJ : Function.Injective levelSixAnalyticOrbitJ := by
  intro x y h
  by_contra hne
  have hm : levelSixAnalyticOrbitJ x ∈ multipleOrbitValues := ⟨x, y, hne, rfl, h.symm⟩
  rwa [isEmpty_multipleOrbitValues] at hm

/-- Equal values of the actual level-six eta Hauptmodul characterize the
actual extended projective orbit relation. -/
theorem levelSixAnalyticJ_eq_iff_projective (z w : ℍ) :
    levelSixAnalyticJ z = levelSixAnalyticJ w ↔
      ∃ g : levelSixProjectiveGroup, g.val z = w := by
  constructor
  · intro h
    have h' : levelSixAnalyticOrbitMk w = levelSixAnalyticOrbitMk z :=
      injective_levelSixAnalyticOrbitJ (by simpa only [levelSixAnalyticOrbitJ_mk] using h.symm)
    exact Quotient.exact h'
  · rintro ⟨g, hg⟩
    rw [← hg, levelSixAnalyticJ_invariant g.property]

/-- Every complex number is a value of the actual level-six Hauptmodul. -/
theorem surjective_levelSixAnalyticOrbitJ : Function.Surjective levelSixAnalyticOrbitJ := by
  have hc : IsClopen (Set.range levelSixAnalyticOrbitJ) :=
    ⟨isProperMap_levelSixAnalyticOrbitJ.isClosedMap.isClosed_range,
      isOpenMap_levelSixAnalyticOrbitJ.isOpen_range⟩
  have hn : (Set.range levelSixAnalyticOrbitJ).Nonempty := ⟨_, levelSixAnalyticOrbitMk .I, rfl⟩
  exact Set.range_eq_univ.mp (hc.eq_univ hn)

end NewmanParity
