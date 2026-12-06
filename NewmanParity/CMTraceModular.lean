import NewmanParity.CMTracePoleClearing
import NewmanParity.TraceCuspGerm
import NewmanParity.TaylorCuspExpansion
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp

/-!
# The holomorphic level-`6D` form obtained from the actual CM trace

The cusp calculation is made on the complement of the pole set, where
analytic continuation agrees with the product. The resulting function is
bounded at every cusp and modular of weight `12h+2`.
-/

open Filter Complex Function ModularForm ModularGroup UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology

namespace NewmanParity

private theorem cmClearingForm_slash (D : ℕ) (γ : SL(2, ℤ)) :
    ((cmClearingForm D : ℍ → ℂ) ∣[(12 * (cmClassNumber D : ℤ))] γ) = cmClearingForm D := by
  rw [SL_slash]
  exact SlashInvariantForm.slash_action_eqn (cmClearingForm D).toSlashInvariantForm _ ⟨γ, rfl⟩

private theorem cmClearedAnalyticTrace_slash_eq_mul_of_ne_zero {D : ℕ} (hd : 0 < D)
    (γ : SL(2, ℤ)) (z : ℍ) (hz : cmTraceArgument hd (γ • z : ℍ) ≠ 0) :
    (cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] γ) z =
      cmClearingForm D z * (cmAnalyticTrace hd ∣[(2 : ℤ)] γ) z := by
  have hc := congrFun (cmClearingForm_slash D γ) z
  rw [SL_slash_apply] at hc
  rw [SL_slash_apply, cmClearedAnalyticTrace_eq_mul _ _ hz, SL_slash_apply, neg_add,
    zpow_add₀ (denom_ne_zero γ z), ← hc]
  ring

/-- At every congruence cusp, scaling by the corresponding width gives the
product of the level-one clearing form with the regular trace germ. -/
theorem exists_eventually_cmClearedAnalyticTrace_slash {D : ℕ} (hd : 0 < D)
    (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ᶠ z : ℍ in atImInfty,
      (w : ℂ) * (cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] γ) z =
        cmClearingForm D z * traceLogGerm (cmLevelSixClassPolynomial hd)
          (Periodic.qParam w ((z : ℂ) + (j : ℂ))) := by
  obtain ⟨w, hw, h6, j, h⟩ := exists_eventually_traceLogGerm_slash
    (cmLevelSixClassPolynomial_monic hd) γ
  refine ⟨w, hw, h6, j, ?_⟩
  filter_upwards [h] with z hz
  rw [cmClearedAnalyticTrace_slash_eq_mul_of_ne_zero hd γ z hz.1, ← hz.2]
  change _ = cmClearingForm D z * ((w : ℂ) * (cmAnalyticTrace hd ∣[(2 : ℤ)] γ) z)
  ring

private theorem cmClearedAnalyticTrace_slash_invariant {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (γ : CongruenceSubgroup.Gamma0 6) :
    cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] (γ : SL(2, ℤ)) =
      cmClearedAnalyticTrace hd := by
  let G := cmClearedAnalyticTrace hd
  let k : ℤ := 12 * (cmClassNumber D : ℤ) + 2
  let F := G ∣[k] (γ : SL(2, ℤ))
  have hG : MDiff G := mdifferentiable_cmClearedAnalyticTrace hd hD hsq
  have hF : MDiff F := by
    change MDiff (G ∣[k] (γ : SL(2, ℤ)))
    rw [SL_slash]
    exact hG.slash k _
  have hGc := (UpperHalfPlane.mdifferentiable_iff.mp hG).analyticOnNhd isOpen_upperHalfPlaneSet
  have hFc := (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upperHalfPlaneSet
  have he := eventually_traceLogGerm (cmLevelSixClassPolynomial_monic hd)
  obtain ⟨z₀, hz₀⟩ := he.exists
  have hn : cmTraceArgument hd z₀ ≠ 0 := hz₀.1
  have hu : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have ha := (analyticOnNhd_levelSixTraceArgument (cmLevelSixClassPolynomial hd) _
    z₀.coe_im_pos).continuousAt.eventually_ne hn
  have hloc : F ∘ ofComplex =ᶠ[𝓝 (z₀ : ℂ)] G ∘ ofComplex := by
    filter_upwards [ha, isOpen_upperHalfPlaneSet.mem_nhds z₀.coe_im_pos] with u hnu hu
    let z : ℍ := ⟨u, hu⟩
    have hz : ofComplex u = z := ofComplex_apply_of_im_pos hu
    simp only [Function.comp_apply, hz]
    change cmTraceArgument hd z ≠ 0 at hnu
    have heq : cmTraceArgument hd ((γ : SL(2, ℤ)) • z : ℍ) = cmTraceArgument hd z := by
      simp only [cmTraceArgument, levelSixTraceArgument, ofComplex_apply]
      rw [levelSixAnalyticJ_smul _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property))]
    have hγz : cmTraceArgument hd ((γ : SL(2, ℤ)) • z : ℍ) ≠ 0 :=
      fun h ↦ hnu (heq.symm.trans h)
    change (cmClearedAnalyticTrace hd ∣[k] (γ : SL(2, ℤ))) z = cmClearedAnalyticTrace hd z
    calc
      _ = cmClearingForm D z * (cmAnalyticTrace hd ∣[(2 : ℤ)] (γ : SL(2, ℤ))) z :=
        cmClearedAnalyticTrace_slash_eq_mul_of_ne_zero hd (γ : SL(2, ℤ)) z hγz
      _ = cmClearingForm D z * cmAnalyticTrace hd z :=
        congrArg (fun x : ℂ ↦ cmClearingForm D z * x)
          (congrFun (levelSixTraceArgument_slash (cmLevelSixClassPolynomial hd) γ) z)
      _ = _ := (cmClearedAnalyticTrace_eq_mul hd z hnu).symm
  funext z
  have hz := (hFc.eqOn_of_preconnected_of_eventuallyEq hGc hu z₀.coe_im_pos hloc) z.coe_im_pos
  simpa only [Function.comp_apply, ofComplex_apply] using hz

private theorem cmClearedAnalyticTrace_bdd_slash {D : ℕ} (hd : 0 < D) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] γ) := by
  obtain ⟨w, hw, _, j, h⟩ := exists_eventually_cmClearedAnalyticTrace_slash hd γ
  let q (z : ℍ) := Periodic.qParam w ((z : ℂ) + (j : ℂ))
  have hq : Tendsto q atImInfty (𝓝 0) := tendsto_qParam_translate_atImInfty hw j
  have hT := (analyticAt_traceLogGerm (cmLevelSixClassPolynomial_monic hd)).continuousAt.tendsto.comp hq
  have hC := ModularFormClass.tendsto_atImInfty (cmClearingForm D) one_pos one_mem_strictPeriods_SL
  have ht := ((hC.mul hT).const_mul ((w : ℂ)⁻¹)).congr' (by
    filter_upwards [h] with z hz
    change (w : ℂ)⁻¹ * (cmClearingForm D z * traceLogGerm _ (q z)) = _
    rw [← hz, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hw.ne'), one_mul])
  exact ht.isBigO_one ℝ

/-- The actual pole-cleared negative logarithmic derivative as a holomorphic
modular form, before subtracting the class-number constant term. -/
noncomputable def cmClearedTraceForm {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) (12 * (cmClassNumber D : ℤ) + 2) where
  toFun := cmClearedAnalyticTrace hd
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    change cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] γ = cmClearedAnalyticTrace hd
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    have h6 : (6 : ℤ) ∣ γ 1 0 := (Int.natCast_dvd_natCast.mpr (dvd_mul_right 6 D)).trans hdiv
    exact cmClearedAnalyticTrace_slash_invariant hd hD hsq
      ⟨γ, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h6)⟩
  holo' := mdifferentiable_cmClearedAnalyticTrace hd hD hsq
  bdd_at_cusps' hc := by
    let : NeZero (6 * D) := ⟨(Nat.mul_pos (by decide) hd).ne'⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr (fun γ _ ↦ cmClearedAnalyticTrace_bdd_slash hd γ)

/-- Evaluation of the form is its analytic continuation. -/
theorem cmClearedTraceForm_apply {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (z : ℍ) :
    cmClearedTraceForm hd hD hsq z = cmClearedAnalyticTrace hd z := rfl

end NewmanParity
