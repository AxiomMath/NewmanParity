module

public import NewmanParity.LevelSixCMOrbits
public import NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.EtaCusps
import all NewmanParity.LevelSixHauptmodulCusps
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Compact representatives and the single cusp for the level-six action

A bounded set of values of the actual eta Hauptmodul has representatives in a
compact subset of the upper half-plane. Conversely, sufficiently large values
are represented at arbitrarily high points of the width-one cusp. Both statements
use the explicit ordinary cusp representatives and the actual extended action.
-/

public section

open Complex Filter ModularGroup UpperHalfPlane
open scoped MatrixGroups Modular Manifold Topology

namespace NewmanParity

private def cuspTranslate (p : Fin 4 × Fin 6) : SL(2, ℤ) :=
  cuspRepresentative p.1 * T ^ (p.2.val : ℤ)

private def gammaSixOfDvd (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) :
    CongruenceSubgroup.Gamma0 6 :=
  ⟨g, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg)⟩

private theorem cusp_decomposition_finite (g : SL(2, ℤ)) :
    ∃ (p : Fin 4 × Fin 6) (γ : CongruenceSubgroup.Gamma0 6),
      g = (γ : SL(2, ℤ)) * cuspTranslate p := by
  obtain ⟨i, j, h⟩ := cuspResidues (g 1 0) (g 1 1)
  let δ := cuspTranslate (i, j)
  have hγ : (6 : ℤ) ∣ (g * δ⁻¹) 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp only [δ, cuspTranslate]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact h
  refine ⟨(i, j), gammaSixOfDvd (g * δ⁻¹) hγ, ?_⟩
  change g = (g * δ⁻¹) * δ
  simp [mul_assoc]

private noncomputable def gammaSixProjective (γ : CongruenceSubgroup.Gamma0 6) :
    levelSixProjectiveGroup := ⟨levelSixGammaPerm γ, levelSixGammaPerm_mem γ⟩

private noncomputable def levelSixAtkinProjective (b : Bool) : levelSixProjectiveGroup :=
  ⟨levelSixAtkinPerm b, levelSixAtkinPerm_mem b⟩

private theorem inverse_smul_cuspTranslate (z : ℍ) :
    ∃ (τ : ℍ) (p : Fin 4 × Fin 6) (g : levelSixProjectiveGroup),
      τ ∈ 𝒟 ∧ z = g.val (cuspTranslate p • τ) := by
  obtain ⟨h, hτ⟩ := exists_smul_mem_fd z
  obtain ⟨p, γ, hγ⟩ := cusp_decomposition_finite h⁻¹
  refine ⟨h • z, p, gammaSixProjective γ, hτ, ?_⟩
  change z = levelSixGammaPerm γ (cuspTranslate p • (h • z))
  rw [levelSixGammaPerm_apply, ← mul_smul, ← hγ, inv_smul_smul]

private noncomputable def levelSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) : Set ℍ :=
  ⋃ p, (fun τ : ℍ ↦ cuspTranslate p • τ) '' truncatedFundamentalDomain (H p)

private theorem isCompact_levelSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) :
    IsCompact (levelSixTruncatedReps H) := by
  apply isCompact_iUnion
  intro p
  apply (isCompact_truncatedFundamentalDomain (H p)).image
  change Continuous (fun τ : ℍ ↦ (cuspTranslate p : SL(2, ℝ)) • τ)
  exact continuous_const_smul _

/-- For bounded values of the level-six eta Hauptmodul, every projective orbit
has a representative in one fixed compact set. -/
theorem exists_isCompact_levelSix_representatives_of_norm_le (R : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ‖levelSixAnalyticJ z‖ ≤ R →
      ∃ g : levelSixProjectiveGroup, g.val z ∈ K := by
  classical
  have h (p : Fin 4 × Fin 6) : ∃ H : ℝ, ∀ τ : ℍ, H ≤ τ.im →
      R < ‖levelSixAnalyticJ (cuspTranslate p • τ)‖ := by
    have ht : ∀ᶠ τ : ℍ in atImInfty, R + 1 ≤ ‖levelSixAnalyticJ (cuspTranslate p • τ)‖ :=
      tendsto_atTop.mp (tendsto_norm_levelSixAnalyticJ_cusp (cuspTranslate p)) (R + 1)
    rw [atImInfty, eventually_comap, eventually_atTop] at ht
    obtain ⟨H, hH⟩ := ht
    exact ⟨H, fun τ hτ ↦ (by linarith : R < R + 1).trans_le (hH τ.im hτ τ rfl)⟩
  choose H hH using h
  refine ⟨levelSixTruncatedReps H, isCompact_levelSixTruncatedReps H, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  refine ⟨g⁻¹, ?_⟩
  have he : (g⁻¹).val z = cuspTranslate p • τ := by
    rw [hzg]
    exact g.val.symm_apply_apply _
  have hbound : τ.im ≤ H p := by
    by_contra! hlarge
    rw [hzg, levelSixAnalyticJ_invariant g.property] at hz
    exact (hH p τ hlarge.le).not_ge hz
  rw [he]
  exact Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hbound⟩, rfl⟩

private theorem cuspRepresentative_extended (i : Fin 4) :
    ∃ (w : ℕ) (hw : 0 < w) (g : levelSixProjectiveGroup), w ≤ 6 ∧ ∀ τ : ℍ,
      cuspRepresentative i • τ = g.val (inverseCuspWidth w hw • τ) := by
  fin_cases i
  · refine ⟨1, by decide, 1, by decide, fun τ ↦ ?_⟩
    change (1 : SL(2, ℤ)) • τ = inverseCuspWidth 1 (by decide) • τ
    apply UpperHalfPlane.ext
    simp [coe_pos_real_smul, inverseCuspWidth]
  · let t := gammaSixProjective (gammaSixOfDvd T (by simp))
    refine ⟨6, by decide, levelSixAtkinProjective false * levelSixAtkinProjective true * t,
      by decide, fun τ ↦ ?_⟩
    change S • τ = (levelSixAtkinPerm false * levelSixAtkinPerm true * t.val)
      (inverseCuspWidth 6 (by decide) • τ)
    simp only [Equiv.Perm.mul_apply, t, gammaSixProjective, levelSixGammaPerm_apply,
      gammaSixOfDvd, levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply]
    rw [← levelSixFricke_eq_atkinLehner_comp, cuspS_smul]
    simp [inverseCuspWidth, sixthScale, one_div]
  · refine ⟨2, by decide, levelSixAtkinProjective false, by decide, fun τ ↦ ?_⟩
    change cuspTwoMatrix • τ = levelSixAtkinPerm false (inverseCuspWidth 2 (by decide) • τ)
    rw [levelSixAtkinPerm_false_apply, cuspTwoMatrix_smul]
    simp [inverseCuspWidth, halfScale, one_div]
  · refine ⟨3, by decide, levelSixAtkinProjective true, by decide, fun τ ↦ ?_⟩
    change cuspThreeMatrix • τ = levelSixAtkinPerm true (inverseCuspWidth 3 (by decide) • τ)
    rw [levelSixAtkinPerm_true_apply, cuspThreeMatrix_smul]
    simp [inverseCuspWidth, thirdScale, one_div]

/-- All sufficiently large values are represented arbitrarily high in the
width-one coordinate of the single extended cusp. -/
theorem exists_levelSix_representative_high_of_norm_gt (Y : ℝ) :
    ∃ R : ℝ, ∀ z : ℍ, R < ‖levelSixAnalyticJ z‖ →
      ∃ g : levelSixProjectiveGroup, Y < (g.val z).im := by
  let H := fun _ : Fin 4 × Fin 6 ↦ 6 * max Y 0
  obtain ⟨R, hR⟩ := (isCompact_levelSixTruncatedReps H).exists_bound_of_continuousOn
    mdifferentiable_levelSixAnalyticJ.continuous.continuousOn
  refine ⟨R, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  have him : H p < τ.im := by
    by_contra! hsmall
    have hm : cuspTranslate p • τ ∈ levelSixTruncatedReps H :=
      Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hsmall⟩, rfl⟩
    rw [hzg, levelSixAnalyticJ_invariant g.property] at hz
    exact hz.not_ge (hR _ hm)
  obtain ⟨w, hw, k, hw₆, hk⟩ := cuspRepresentative_extended p.1
  let x := T ^ (p.2.val : ℤ) • τ
  have he : z = (g * k).val (inverseCuspWidth w hw • x) := by
    rw [hzg]
    change g.val (cuspTranslate p • τ) = g.val (k.val (inverseCuspWidth w hw • x))
    rw [cuspTranslate, mul_smul, hk]
  refine ⟨(g * k)⁻¹, ?_⟩
  have hz' : ((g * k)⁻¹).val z = inverseCuspWidth w hw • x := by
    rw [he]
    exact (g * k).val.symm_apply_apply _
  rw [hz', pos_real_im]
  change Y < (w : ℝ)⁻¹ * x.im
  rw [inv_mul_eq_div, lt_div_iff₀ (by exact_mod_cast hw)]
  unfold x
  rw [im_T_zpow_smul]
  have hw₆' : (w : ℝ) ≤ 6 := by exact_mod_cast hw₆
  have hY : Y * (w : ℝ) ≤ H p := by
    change Y * (w : ℝ) ≤ 6 * max Y 0
    rw [mul_comm (6 : ℝ)]
    exact mul_le_mul (le_max_left _ _) hw₆' (by positivity) (le_max_right _ _)
  exact hY.trans_lt him

end NewmanParity
