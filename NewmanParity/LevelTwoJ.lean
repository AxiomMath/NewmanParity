module

public import NewmanParity.LevelTwoJCusp
public import NewmanParity.LevelThreeJ
import all NewmanParity.EtaCusps
import all NewmanParity.EtaMultiplier
import all NewmanParity.LevelThreeJ
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FieldSimp

/-!
# The actual level-two `j`-maps

Cancellation at the two cusps proves the two rational maps. Comparing the
maps on two consecutive degree-two quotients gives the polynomial relation
for the nondual branch; the dual branch is excluded by the cusp limit.
-/

public section

open Complex Filter ModularForm UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold Topology

namespace NewmanParity

private theorem constant_of_levelTwo_cusps (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (2 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hinfty : IsBoundedAtImInfty f) (hzero : IsBoundedAtImInfty (fun z ↦ f (S • z))) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  apply constant_of_levelSix_cusps f hf
    (fun g hg ↦ hΓ g ((by decide : (2 : ℤ) ∣ 6).trans hg))
  intro i
  fin_cases i
  · change IsBoundedAtImInfty (fun z ↦ f ((1 : SL(2, ℤ)) • z))
    simpa only [one_smul] using hinfty
  · exact hzero
  · change IsBoundedAtImInfty (fun z ↦ f (cuspTwoMatrix • z))
    have h (z : ℍ) : f (cuspTwoMatrix • z) = f (S • z) := by
      have he := hΓ (cuspTwoMatrix * S⁻¹) (by decide) (S • z)
      rwa [mul_smul, ← mul_smul S⁻¹ S z, inv_mul_cancel, one_smul] at he
    simpa only [h] using hzero
  · change IsBoundedAtImInfty (fun z ↦ f (cuspThreeMatrix • z))
    simpa only [hΓ cuspThreeMatrix (by decide)] using hinfty

private theorem discriminant_smul_pow (g : SL(2, ℤ)) (z : ℍ) :
    discriminant (g • z) = denom g z ^ (12 : ℕ) * discriminant z := by
  have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
    (Set.mem_range_self g) z
  change discriminant (g • z) = denom g z ^ (12 : ℤ) * discriminant z at h
  rw [← zpow_natCast]
  exact h

/-- The actual eta coordinate is invariant under `Γ₀(2)`. -/
theorem levelTwoAnalyticR_smul (g : SL(2, ℤ)) (hg : (2 : ℤ) ∣ g 1 0) (z : ℍ) :
    levelTwoAnalyticR (g • z) = levelTwoAnalyticR z := by
  obtain ⟨k, hk⟩ := hg
  unfold levelTwoAnalyticR
  rw [← rescaledMatrix_smul g 2 (by decide) k hk.symm, discriminant_smul_pow,
    discriminant_smul_pow, rescaledMatrix_denom]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

/-- The Fricke involution at level two, `z ↦ -1/(2z)`. -/
noncomputable def levelTwoFricke (z : ℍ) : ℍ := S • scalePoint 2 (by decide) z

/-- Multiplying the Fricke image by two gives ordinary inversion. -/
theorem scalePoint_levelTwoFricke (z : ℍ) :
    scalePoint 2 (by decide) (levelTwoFricke z) = S • z := by
  apply UpperHalfPlane.ext
  simp only [levelTwoFricke, coe_scalePoint, modular_S_smul, inv_neg, Nat.cast_ofNat]
  field_simp [z.ne_zero]

/-- Fricke sends the actual eta coordinate to `4096/r`. -/
theorem levelTwoAnalyticR_fricke (z : ℍ) :
    levelTwoAnalyticR (levelTwoFricke z) = 4096 / levelTwoAnalyticR z := by
  unfold levelTwoAnalyticR
  rw [scalePoint_levelTwoFricke]
  conv_lhs => rw [levelTwoFricke, discriminant_smul_pow, discriminant_smul_pow, denom_S, denom_S,
    coe_scalePoint, Nat.cast_ofNat, mul_pow]
  field_simp [discriminant_ne_zero, z.ne_zero]
  norm_num

private theorem S_smul_eq_levelTwoFricke (z : ℍ) :
    S • z = levelTwoFricke ((⟨1 / 2, by norm_num⟩ : {x : ℝ // 0 < x}) • z) := by
  unfold levelTwoFricke
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_scalePoint, coe_pos_real_smul, Complex.real_smul]
  norm_num
  ring

private theorem levelTwoSourceJ_fricke {t : ℂ} (ht : t ≠ 0) :
    levelTwoSourceJ ((4096 : ℂ) / t) = levelTwoTargetJ t := by
  unfold levelTwoSourceJ levelTwoTargetJ
  field_simp [ht]
  ring

private theorem levelTwoAnalyticR_holo : MDiff levelTwoAnalyticR := by
  rw [mdifferentiable_iff]
  let f (z : ℂ) := (ModularForm.eta z / ModularForm.eta (2 * z)) ^ (24 : ℕ)
  refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h₁ := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (2 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using
        eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
    have hn : ModularForm.eta (2 * z) ≠ 0 := eta_ne_zero (by
      change 0 < ((2 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hz)
    exact (h₁.div h₂ hn).pow 24
  · simp [f, levelTwoAnalyticR, discriminant, div_pow,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, coe_scalePoint]

private theorem levelTwoSourceJ_holo : MDiff (fun z ↦ levelTwoSourceJ (levelTwoAnalyticR z)) := by
  have h := levelTwoAnalyticR_holo
  rw [mdifferentiable_iff] at h ⊢
  intro z hz
  unfold levelTwoSourceJ
  exact (((h z hz).add (differentiableWithinAt_const _)).pow 3).div
    ((h z hz).pow 2) (pow_ne_zero _ (levelTwoAnalyticR_ne_zero _))

/-- The classical source invariant in the actual level-two eta coordinate. -/
theorem modularJ_eq_levelTwoSourceJ (z : ℍ) :
    modularJ z = levelTwoSourceJ (levelTwoAnalyticR z) := by
  let f (w : ℍ) := modularJ w - levelTwoSourceJ (levelTwoAnalyticR w)
  have hf : MDiff f := modularJ_holo.sub levelTwoSourceJ_holo
  have hinfty : Tendsto f atImInfty (𝓝 0) := tendsto_modularJ_sub_levelTwoSourceJ
  obtain ⟨c, hc⟩ := exists_tendsto_modularJ_scaleTwo_sub_levelTwoTargetJ
  have hzeroCusp : Tendsto (fun w ↦ f (S • w)) atImInfty (𝓝 c) := by
    refine (hc.comp (tendsto_pos_real_smul_atImInfty ⟨1 / 2, by norm_num⟩)).congr ?_
    intro w
    change _ = modularJ (S • w) - levelTwoSourceJ (levelTwoAnalyticR (S • w))
    conv_rhs => rw [S_smul_eq_levelTwoFricke]
    simp only [Function.comp_apply, levelTwoAnalyticR_fricke,
      levelTwoSourceJ_fricke (levelTwoAnalyticR_ne_zero _)]
    rw [levelTwoFricke, modularJ_smul]
  obtain ⟨C, hC⟩ := constant_of_levelTwo_cusps f hf
    (fun γ hγ w ↦ by simp only [f, modularJ_smul, levelTwoAnalyticR_smul γ hγ])
    (isBoundedAtImInfty_of_tendsto hinfty) (isBoundedAtImInfty_of_tendsto hzeroCusp)
  rw [hC] at hinfty
  have hzero : C = 0 := tendsto_nhds_unique tendsto_const_nhds hinfty
  exact sub_eq_zero.mp (by simpa only [f, hzero, Function.const_apply] using congrFun hC z)

/-- The classical target invariant in the actual level-two eta coordinate. -/
theorem modularJ_scaleTwo_eq_levelTwoTargetJ (z : ℍ) :
    modularJ (scalePoint 2 (by decide) z) = levelTwoTargetJ (levelTwoAnalyticR z) := by
  have h := modularJ_eq_levelTwoSourceJ (levelTwoFricke z)
  rwa [levelTwoAnalyticR_fricke, levelTwoSourceJ_fricke (levelTwoAnalyticR_ne_zero z),
    levelTwoFricke, modularJ_smul] at h

/-- The level-two coordinate satisfies the nondual relation on consecutive
cyclic pullbacks `z ↦ 2z ↦ 4z`. -/
theorem levelTwoAnalyticR_scaleTwo_quadratic (z : ℍ) :
    let t := levelTwoAnalyticR z
    let s := levelTwoAnalyticR (scalePoint 2 (by decide) z)
    s ^ 2 = (t ^ 2 + 48 * t) * s + 4096 * t := by
  let t (w : ℂ) := levelTwoAnalyticR (ofComplex w)
  let s (w : ℂ) := levelTwoAnalyticR (scalePoint 2 (by decide) (ofComplex w))
  let A (w : ℂ) := t w * s w - 4096
  let B (w : ℂ) := s w ^ 2 - ((t w ^ 2 + 48 * t w) * s w + 4096 * t w)
  have ht : AnalyticOnNhd ℂ t upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp levelTwoAnalyticR_holo).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hs : AnalyticOnNhd ℂ s upperHalfPlaneSet := by
    intro w hw
    have he : (2 : ℂ) * w ∈ upperHalfPlaneSet := by
      change 0 < (2 * w).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hw
    have h := (ht _ he).comp (show AnalyticAt ℂ (fun w : ℂ ↦ 2 * w) w by fun_prop)
    refine h.congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hw] with v hv
    change levelTwoAnalyticR (ofComplex ((2 : ℂ) * v)) =
      levelTwoAnalyticR (scalePoint 2 (by decide) (ofComplex v))
    apply congrArg levelTwoAnalyticR
    have hv₂ : 0 < ((2 : ℂ) * v).im := by
      change 0 < v.im at hv
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hv
    apply UpperHalfPlane.ext
    rw [ofComplex_apply_of_im_pos hv₂, coe_scalePoint, ofComplex_apply_of_im_pos hv]
    norm_num
  have hA : AnalyticOnNhd ℂ A upperHalfPlaneSet := (ht.mul hs).sub analyticOnNhd_const
  have hB : AnalyticOnNhd ℂ B upperHalfPlaneSet := by
    intro w hw
    exact ((hs w hw).pow 2).sub
      ((((ht w hw).pow 2).add (analyticAt_const.mul (ht w hw))).mul (hs w hw)
        |>.add (analyticAt_const.mul (ht w hw)))
  have hAB (w : ℂ) (hw : w ∈ upperHalfPlaneSet) : A w * B w = 0 := by
    have he := (modularJ_eq_levelTwoSourceJ (scalePoint 2 (by decide) (ofComplex w))).symm.trans
      (modularJ_scaleTwo_eq_levelTwoTargetJ (ofComplex w))
    change (s w + 256) ^ 3 / s w ^ 2 = (t w + 16) ^ 3 / t w at he
    have hn₁ : s w ≠ 0 := levelTwoAnalyticR_ne_zero _
    have hn₂ : t w ≠ 0 := levelTwoAnalyticR_ne_zero _
    have he' := (div_eq_div_iff (pow_ne_zero 2 hn₁) hn₂).mp he
    dsimp only [A, B]
    linear_combination he'
  have hpre := (convex_halfSpace_im_gt 0).isPreconnected
  have hnotA : ¬ ∀ w ∈ upperHalfPlaneSet, A w = 0 := by
    intro ha
    have hprod (w : ℍ) : levelTwoAnalyticR w * levelTwoAnalyticR (scalePoint 2 (by decide) w) =
        4096 := by
      have hw := ha (w : ℂ) w.coe_im_pos
      exact sub_eq_zero.mp (by simpa only [A, t, s, ofComplex_apply] using hw)
    have hpoint (w : ℍ) : scalePoint 2 (by decide) w =
        (⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • w := by
      apply UpperHalfPlane.ext
      simp only [coe_scalePoint, Nat.cast_ofNat, coe_pos_real_smul,
        Complex.real_smul, Complex.ofReal_ofNat]
    have hlim := tendsto_levelTwoAnalyticR_inv.mul
      (tendsto_levelTwoAnalyticR_inv.comp (tendsto_pos_real_smul_atImInfty ⟨2, by norm_num⟩))
    have hconst : Tendsto (fun _ : ℍ ↦ (4096 : ℂ)⁻¹) atImInfty (𝓝 (0 * 0)) := by
      refine hlim.congr fun w ↦ ?_
      change (levelTwoAnalyticR w)⁻¹ *
        (levelTwoAnalyticR ((⟨2, by norm_num⟩ : {x : ℝ // 0 < x}) • w))⁻¹ = _
      rw [← hpoint, ← mul_inv, hprod]
    exact (by norm_num : (4096 : ℂ)⁻¹ ≠ 0) (by
      simpa using tendsto_nhds_unique tendsto_const_nhds hconst)
  have hBzero := (hA.eq_zero_or_eq_zero_of_mul_eq_zero hB hAB hpre).resolve_left hnotA
  have hz := hBzero (z : ℂ) z.coe_im_pos
  exact sub_eq_zero.mp (by simpa only [B, t, s, ofComplex_apply] using hz)

end NewmanParity
