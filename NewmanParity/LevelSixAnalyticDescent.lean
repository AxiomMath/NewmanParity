module

public import NewmanParity.LevelSixHauptmodulFibers
import all NewmanParity.LevelSixOrbitMap
import Mathlib.Analysis.Complex.Liouville

/-!
# Holomorphic descent through the actual Hauptmodul

An invariant holomorphic function on the upper half-plane descends to an
entire function of the Hauptmodul. There is a holomorphic inverse branch
at every regular value. Continuity and the countability of critical values
remove the exceptional set by the off-countable Cauchy formula.
-/

public section

open Complex Filter UpperHalfPlane Set Topology
open scoped Manifold

namespace NewmanParity

private theorem openQuotientMap_levelSixAnalyticJ : IsOpenQuotientMap levelSixAnalyticJ where
  surjective c := by
    obtain ⟨x, hx⟩ := surjective_levelSixAnalyticOrbitJ c
    obtain ⟨z, rfl⟩ := isOpenQuotientMap_levelSixAnalyticOrbitMk.surjective x
    exact ⟨z, hx⟩
  continuous := mdifferentiable_levelSixAnalyticJ.continuous
  isOpenMap := isOpenMap_levelSixAnalyticJ

/-- Every holomorphic function invariant under the actual extended group
is the composition of an entire function with the level-six Hauptmodul. -/
theorem exists_entire_levelSixAnalyticJ {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hInv : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℍ, f (levelSixAnalyticJ z) = F z := by
  let s : ℂ → ℍ := fun c ↦ (openQuotientMap_levelSixAnalyticJ.surjective c).choose
  have hs (c : ℂ) : levelSixAnalyticJ (s c) = c :=
    (openQuotientMap_levelSixAnalyticJ.surjective c).choose_spec
  let f : ℂ → ℂ := F ∘ s
  have hf (z : ℍ) : f (levelSixAnalyticJ z) = F z := by
    obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective z (s (levelSixAnalyticJ z))).mp
      (hs (levelSixAnalyticJ z)).symm
    change F (s (levelSixAnalyticJ z)) = F z
    rw [← hg, hInv]
  have hcont : Continuous f := by
    apply openQuotientMap_levelSixAnalyticJ.isQuotientMap.continuous_iff.mpr
    convert (show Continuous F from ?_) using 1
    · exact funext hf
    · have hdiff : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet := fun w hw ↦ by
        simpa only [ofComplex_apply_of_im_pos hw] using
          (hF (ofComplex w)).differentiableAt.differentiableWithinAt
      exact (UpperHalfPlane.mdifferentiable_iff.mpr hdiff).continuous
  have hreg (c : ℂ) (hc : c ∉ levelSixCriticalValues) : DifferentiableAt ℂ f c := by
    let z := s c
    let J := levelSixAnalyticJ ∘ ofComplex
    have hJz : J (z : ℂ) = c := by simpa only [J, Function.comp_apply, ofComplex_apply] using hs c
    have hd : deriv J (z : ℂ) ≠ 0 := fun h ↦ hc ⟨z, h, hs c⟩
    have hi := (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos).hasStrictDerivAt
      |>.hasStrictFDerivAt_equiv hd
    let G := hi.localInverse J _ (z : ℂ)
    have hG : DifferentiableAt ℂ G c := hJz ▸ hi.to_localInverse.differentiableAt
    have hGz : G c = (z : ℂ) := hJz ▸ hi.localInverse_apply_image
    have hcomp : DifferentiableAt ℂ ((F ∘ ofComplex) ∘ G) c := by
      exact (hGz.symm ▸ (hF z).differentiableAt).comp c hG
    have hright : ∀ᶠ y in 𝓝 c, J (G y) = y := by
      rw [← hJz]
      exact hi.eventually_right_inverse
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hright] with y hy
    change f y = F (ofComplex (G y))
    rw [← hf, show levelSixAnalyticJ (ofComplex (G y)) = y from hy]
  refine ⟨f, fun c ↦ ?_, hf⟩
  have hpow := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := 1) (c := c) countable_levelSixCriticalValues hcont.continuousOn
    (fun w hw ↦ hreg w hw.2) (by norm_num)
  exact hpow.analyticAt.differentiableAt

/-- A descended invariant function with a polynomial bound in the actual
Hauptmodul is itself a polynomial in that Hauptmodul. -/
theorem exists_polynomial_levelSixAnalyticJ {F : ℍ → ℂ} {N : ℕ} {C R : ℝ}
    (hF : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hInv : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z)
    (hb : ∀ z : ℍ, R ≤ ‖levelSixAnalyticJ z‖ → ‖F z‖ ≤ C * ‖levelSixAnalyticJ z‖ ^ N) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧ ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = F z := by
  obtain ⟨f, hd, hf⟩ := exists_entire_levelSixAnalyticJ hF hInv
  have ho : Asymptotics.IsBigO (Bornology.cobounded ℂ) f (fun w : ℂ ↦ w ^ N) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    have hlarge : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, R ≤ ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop R
    filter_upwards [hlarge] with w hw
    obtain ⟨z, hz⟩ := openQuotientMap_levelSixAnalyticJ.surjective w
    have hfw : f w = F z := hz ▸ hf z
    simpa only [norm_pow, hfw, hz] using hb z (hz.symm ▸ hw)
  obtain ⟨P, hp, he⟩ := hd.exists_eq_polynomial_eval_of_isBigO_pow ho
  exact ⟨P, hp, fun z ↦ by simpa only [he] using hf z⟩

end NewmanParity
