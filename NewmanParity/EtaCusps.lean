module

public import NewmanParity.EtaMultiplier
import NewmanParity.EtaCuspLimit
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.Ring

/-!
# The symmetric relation of the level-six eta coordinates

The difference between the two sides is an invariant holomorphic function. We enumerate the
four cusp representatives of `Γ₀(6)` and use the Atkin–Lehner transformations to check regularity.
-/

public section

open Complex Filter UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology UpperHalfPlane

namespace NewmanParity

private def cuspMatrix (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.mk !![a, b; c, d] (by simpa [Matrix.det_fin_two_of] using h)

private def cuspTwoMatrix : SL(2, ℤ) := cuspMatrix 1 (-1) 3 (-2) (by decide)
private def cuspThreeMatrix : SL(2, ℤ) := cuspMatrix 1 (-2) 2 (-3) (by decide)

private def cuspRepresentative (i : Fin 4) : SL(2, ℤ) :=
  ![1, S, cuspTwoMatrix, cuspThreeMatrix] i

private def cuspBottomLeft (i : Fin 4) : ℤ := ![0, 1, 3, 2] i
private def cuspBottomRight (i : Fin 4) : ℤ := ![1, 0, -2, -3] i

private theorem cuspRepresentative_apply₁₀ (i : Fin 4) :
    cuspRepresentative i 1 0 = cuspBottomLeft i := by decide +revert

private theorem cuspRepresentative_apply₁₁ (i : Fin 4) :
    cuspRepresentative i 1 1 = cuspBottomRight i := by decide +revert

private theorem cuspResidues : ∀ c d : ZMod 6, ∃ (i : Fin 4) (j : Fin 6),
    c * ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) -
      d * (cuspBottomLeft i : ZMod 6) = 0 := by decide

private theorem mul_inv_cusp_translate_apply₁₀ (g r : SL(2, ℤ)) (j : ℤ) :
    (g * (r * T ^ j)⁻¹) 1 0 = g 1 0 * (r 1 1 + r 1 0 * j) - g 1 1 * r 1 0 := by
  simp [SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_mk, sub_eq_add_neg, mul_comm j]

private theorem cusp_decomposition (g : SL(2, ℤ)) :
    ∃ (γ : SL(2, ℤ)) (i : Fin 4) (j : ℤ), (6 : ℤ) ∣ γ 1 0 ∧
      g = γ * cuspRepresentative i * T ^ j := by
  obtain ⟨i, j, h⟩ := cuspResidues (g 1 0) (g 1 1)
  let r := cuspRepresentative i
  let γ := g * (r * T ^ (j.val : ℤ))⁻¹
  refine ⟨γ, i, j.val, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
    dsimp only [γ, r]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact h
  · simp [γ, r, mul_assoc]

private theorem tendsto_T_zpow_atImInfty (j : ℤ) :
    Tendsto (fun z : ℍ ↦ T ^ j • z) atImInfty atImInfty := by
  change Tendsto _ atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, modular_T_zpow_smul, vadd_im, atImInfty]
    using (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

private theorem bounded_cusp_of_representatives {f : ℍ → ℂ}
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ f (cuspRepresentative i • z)))
    (g : SL(2, ℤ)) : IsBoundedAtImInfty (fun z ↦ f (g • z)) := by
  obtain ⟨γ, i, j, hγ, rfl⟩ := cusp_decomposition g
  simpa only [IsBoundedAtImInfty, BoundedAtFilter, Function.comp_def, mul_smul,
    Pi.one_def, hΓ γ hγ] using
    (hrep i).comp_tendsto (tendsto_T_zpow_atImInfty j)

private theorem slash_zero_apply (f : ℍ → ℂ) (g : SL(2, ℤ)) :
    f ∣[(0 : ℤ)] g = fun z ↦ f (g • z) := by
  funext z
  simp [ModularForm.SL_slash_apply]

private theorem constant_of_levelSix_cusps (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ f (cuspRepresentative i • z))) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  let Γ := (CongruenceSubgroup.Gamma0 6).map (mapGL ℝ)
  let mf : ModularForm Γ 0 := {
    toFun := f
    slash_action_eq' := by
      intro g hg
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
      change f ∣[(0 : ℤ)] (γ : GL (Fin 2) ℝ) = f
      rw [← ModularForm.SL_slash, slash_zero_apply]
      exact funext (hΓ γ ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
        (CongruenceSubgroup.Gamma0_mem.mp hγ)))
    holo' := hf
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
      obtain ⟨g, rfl⟩ := hc
      rw [OnePoint.IsBoundedAt.smul_iff, OnePoint.isBoundedAt_infty_iff]
      change IsBoundedAtImInfty (f ∣[(0 : ℤ)] (g : GL (Fin 2) ℝ))
      rw [← ModularForm.SL_slash, slash_zero_apply]
      exact bounded_cusp_of_representatives hΓ hrep g }
  exact ModularForm.eq_const_of_weight_zero mf

/-- An invariant holomorphic function at level three is constant if it is bounded at
the cusps `∞` and `0`. In the level-six cusp enumeration, the two remaining
representatives become equivalent to `1` and `S`, respectively. -/
theorem constant_of_levelThree_cusps (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (3 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hinfty : IsBoundedAtImInfty f)
    (hzero : IsBoundedAtImInfty (fun z ↦ f (S • z))) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  apply constant_of_levelSix_cusps f hf
    (fun g hg ↦ hΓ g ((by decide : (3 : ℤ) ∣ 6).trans hg))
  intro i
  fin_cases i
  · change IsBoundedAtImInfty (fun z ↦ f ((1 : SL(2, ℤ)) • z))
    simpa only [one_smul] using hinfty
  · exact hzero
  · change IsBoundedAtImInfty (fun z ↦ f (cuspTwoMatrix • z))
    simpa only [hΓ cuspTwoMatrix (by decide)] using hinfty
  · change IsBoundedAtImInfty (fun z ↦ f (cuspThreeMatrix • z))
    have h (z : ℍ) : f (cuspThreeMatrix • z) = f (S • z) := by
      have he := hΓ (cuspThreeMatrix * S⁻¹) (by decide) (S • z)
      rwa [mul_smul, ← mul_smul S⁻¹ S z, inv_mul_cancel, one_smul] at he
    simpa only [h] using hzero


private noncomputable def etaSymmetricDifference (z : ℍ) : ℂ :=
  levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 -
    levelSixAnalyticU z ^ 2 - 9 * levelSixAnalyticU z

/-- The composition of Dedekind eta with positive real scaling is holomorphic on `ℍ`. -/
theorem eta_mul_differentiable {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((a : ℂ) * w)) z := by
  have h : (a : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((a : ℂ) * z).im
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using mul_pos ha hz
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h).comp z
    (show DifferentiableAt ℂ (fun w : ℂ ↦ (a : ℂ) * w) z by fun_prop)

private theorem etaSymmetricDifference_mdifferentiable : MDiff etaSymmetricDifference := by
  rw [mdifferentiable_iff]
  let f (z : ℂ) :=
    let t₁ := (ModularForm.eta z / ModularForm.eta (3 * z)) ^ (12 : ℕ)
    let t₂ := (ModularForm.eta (2 * z) / ModularForm.eta (6 * z)) ^ (12 : ℕ)
    let U := ((ModularForm.eta z * ModularForm.eta (2 * z)) /
      (ModularForm.eta (3 * z) * ModularForm.eta (6 * z))) ^ (4 : ℕ)
    t₁ + t₂ - U ^ 2 - 9 * U
  refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (2 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
    have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
    have h₆ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (6 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 6)
    have h₃' : ModularForm.eta (3 * z) ≠ 0 := ModularForm.eta_ne_zero (by
      change 0 < ((3 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz)
    have h₆' : ModularForm.eta (6 * z) ≠ 0 := ModularForm.eta_ne_zero (by
      change 0 < ((6 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 6) hz)
    have hU := ((h₁.mul h₂).div (h₃.mul h₆) (mul_ne_zero h₃' h₆')).pow 4
    have hC : DifferentiableAt ℂ (fun _ : ℂ ↦ (9 : ℂ)) z := by fun_prop
    exact ((((h₁.div h₃ h₃').pow 12).add ((h₂.div h₆ h₆').pow 12)).sub (hU.pow 2)).sub
      (hC.mul hU)
  · simp [f, etaSymmetricDifference, levelThreeAnalyticT, levelSixAnalyticU,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem etaSymmetricDifference_smul (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) (z : ℍ) :
    etaSymmetricDifference (g • z) = etaSymmetricDifference z := by
  have h3 : (3 : ℤ) ∣ g 1 0 := (by decide : (3 : ℤ) ∣ 6).trans hg
  simp only [etaSymmetricDifference, levelThreeAnalyticT_smul g h3,
    levelThreeAnalyticT_double_smul g hg, levelSixAnalyticU_smul g hg]

private theorem etaSymmetricDifference_atkinLehnerTwo (z : ℍ) :
    etaSymmetricDifference (levelSixAtkinLehnerTwo z) = etaSymmetricDifference z := by
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerTwo,
    levelThreeAnalyticT_double_atkinLehnerTwo, levelSixAnalyticU_atkinLehnerTwo, add_comm]

/-- Positive real scaling preserves the limit filter of the cusp at infinity. -/
theorem tendsto_pos_real_smul_atImInfty (a : {x : ℝ // 0 < x}) :
    Tendsto (fun z : ℍ ↦ a • z) atImInfty atImInfty := by
  change Tendsto _ atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, pos_real_im, atImInfty] using
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop a.property

private noncomputable def halfScale : {x : ℝ // 0 < x} := ⟨1 / 2, by norm_num⟩
private noncomputable def thirdScale : {x : ℝ // 0 < x} := ⟨1 / 3, by norm_num⟩
private noncomputable def sixthScale : {x : ℝ // 0 < x} := ⟨1 / 6, by norm_num⟩

private theorem cuspTwoMatrix_smul (z : ℍ) :
    cuspTwoMatrix • z = levelSixAtkinLehnerTwo (halfScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixAtkinLehnerTwo, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspTwoMatrix, cuspMatrix, halfScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring

private theorem cuspThreeMatrix_smul (z : ℍ) :
    cuspThreeMatrix • z = levelSixAtkinLehnerThree (thirdScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixAtkinLehnerThree, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspThreeMatrix, cuspMatrix, thirdScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring

private theorem cuspS_smul (z : ℍ) : S • z = levelSixFricke (sixthScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixFricke, coe_pos_real_smul, modular_S_smul, Complex.real_smul]
  change (-(z : ℂ))⁻¹ = -(6 * (((1 / 6 : ℝ) : ℂ) * z))⁻¹
  rw [inv_neg]
  push_cast
  congr 2
  ring


private theorem qParam_tendsto_zero :
    Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
  UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)

private theorem tendsto_inv_of_normalized {f g : ℍ → ℂ}
    (hf : ∀ z, f z ≠ 0) (hg : ∀ z, g z ≠ 0) (hg₀ : Tendsto g atImInfty (𝓝 0))
    (hR : Tendsto (fun z ↦ g z * f z) atImInfty (𝓝 1)) :
    Tendsto (fun z ↦ (f z)⁻¹) atImInfty (𝓝 0) := by
  have he : (fun z ↦ g z / (g z * f z)) = fun z ↦ (f z)⁻¹ := by
    funext z
    field_simp [hg z, hf z]
  simpa only [Pi.div_def, he, zero_div] using hg₀.div hR one_ne_zero

private theorem etaRatioAnalytic_tendsto (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun z : ℍ ↦ etaRatioAnalytic k (Function.Periodic.qParam 1 (z : ℂ)) ^ (12 : ℕ))
      atImInfty (𝓝 1) := by
  have hz : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have h₀ : etaRatioAnalytic k 0 = 1 := by
    simp [etaRatioAnalytic, hk, hz]
  have h := (analyticAt_etaRatioAnalytic k hk).continuousAt.tendsto.comp qParam_tendsto_zero
  simpa only [Function.comp_def, h₀, one_pow] using h.pow 12

private theorem levelThreeAnalyticT_inv_tendsto :
    Tendsto (fun z : ℍ ↦ (levelThreeAnalyticT z)⁻¹) atImInfty (𝓝 0) := by
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ))
    levelThreeAnalyticT_ne_zero (fun _ ↦ Complex.exp_ne_zero _) qParam_tendsto_zero
  simpa only [qParam_mul_levelThreeAnalyticT] using etaRatioAnalytic_tendsto 1 one_ne_zero

private theorem levelThreeAnalyticT_double_inv_tendsto :
    Tendsto (fun z : ℍ ↦
      ((ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ))⁻¹)
      atImInfty (𝓝 0) := by
  have hne (z : ℍ) :
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ) ≠ 0 := by
    have h := pow_ne_zero 3 (levelSixAnalyticU_ne_zero z)
    rw [← levelThreeAnalyticT_mul_double] at h
    exact (mul_ne_zero_iff.mp h).2
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ) ^ (2 : ℕ))
    hne (fun _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _))
  · simpa only [zero_pow (Nat.succ_ne_zero 1)] using qParam_tendsto_zero.pow 2
  · simpa only [qParam_sq_mul_doubleLevelThreeAnalyticT] using
      etaRatioAnalytic_tendsto 2 (by decide)

private theorem levelSixAnalyticU_inv_tendsto :
    Tendsto (fun z : ℍ ↦ (levelSixAnalyticU z)⁻¹) atImInfty (𝓝 0) := by
  have hz : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have h₀ : levelSixRegularAnalyticU 0 = 1 := by simp [levelSixRegularAnalyticU, hz]
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ))
    levelSixAnalyticU_ne_zero (fun _ ↦ Complex.exp_ne_zero _) qParam_tendsto_zero
  have h := analyticAt_levelSixRegularAnalyticU.continuousAt.tendsto.comp qParam_tendsto_zero
  simpa only [Function.comp_def, h₀, qParam_mul_levelSixAnalyticU] using h

private theorem etaSymmetricDifference_tendsto_atkinLehnerThree :
    Tendsto (fun z ↦ etaSymmetricDifference (levelSixAtkinLehnerThree z)) atImInfty (𝓝 0) := by
  have h₁ := levelThreeAnalyticT_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have h₂ := levelThreeAnalyticT_double_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have hU := levelSixAnalyticU_inv_tendsto.const_mul 81
  have ht := (((h₁.add h₂).sub (hU.pow 2)).sub (hU.const_mul 9))
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerThree,
    levelThreeAnalyticT_double_atkinLehnerThree, levelSixAnalyticU_atkinLehnerThree]
  simpa only [div_eq_mul_inv, mul_zero, add_zero, sub_zero, zero_pow (Nat.succ_ne_zero 1)] using ht

private theorem etaSymmetricDifference_cusps
    (h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0))
    (h₃ : Tendsto (fun z ↦ etaSymmetricDifference (levelSixAtkinLehnerThree z))
      atImInfty (𝓝 0)) :
    ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ etaSymmetricDifference (cuspRepresentative i • z)) :=
  fun i ↦ by
  apply IsZeroAtImInfty.isBoundedAtImInfty
  change Tendsto (fun z ↦ etaSymmetricDifference (cuspRepresentative i • z)) atImInfty (𝓝 0)
  fin_cases i
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference ((1 : SL(2, ℤ)) • z)) _ _
    simpa only [one_smul] using h₀
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (S • z)) _ _
    have ht := h₃.comp ((tendsto_T_zpow_atImInfty 1).comp
      (tendsto_pos_real_smul_atImInfty sixthScale))
    simpa only [cuspS_smul, levelSixFricke_eq_atkinLehner_comp,
      etaSymmetricDifference_atkinLehnerTwo, Function.comp_def, zpow_one] using ht
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspTwoMatrix • z)) _ _
    simpa only [cuspTwoMatrix_smul, etaSymmetricDifference_atkinLehnerTwo, Function.comp_def] using
      h₀.comp (tendsto_pos_real_smul_atImInfty halfScale)
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspThreeMatrix • z)) _ _
    simpa only [cuspThreeMatrix_smul, Function.comp_def] using
      h₃.comp (tendsto_pos_real_smul_atImInfty thirdScale)

/-- The sum of the two level-three eta coordinates pulled back to level six is `U² + 9U`. -/
theorem levelThreeAnalyticT_sum_double (z : ℍ) :
    levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      levelSixAnalyticU z ^ 2 + 9 * levelSixAnalyticU z := by
  have h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0) :=
    tendsto_levelThreeAnalyticT_sum_sub_levelSixAnalyticU
  obtain ⟨c, hc⟩ := constant_of_levelSix_cusps etaSymmetricDifference
    etaSymmetricDifference_mdifferentiable etaSymmetricDifference_smul
    (etaSymmetricDifference_cusps h₀ etaSymmetricDifference_tendsto_atkinLehnerThree)
  rw [hc] at h₀
  have hz : c = 0 := tendsto_nhds_unique tendsto_const_nhds h₀
  have h := congrFun hc z
  rw [Function.const_apply, hz, etaSymmetricDifference, sub_sub] at h
  exact sub_eq_zero.mp h

end NewmanParity
