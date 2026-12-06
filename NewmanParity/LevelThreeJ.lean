module

public import NewmanParity.LevelThreeJCusp
public import NewmanParity.EtaCusps
import Mathlib.Tactic.FieldSimp

/-!
# The actual source and target `j`-maps on `Γ₀(3)`

The source formula differs from the classical `j` by a holomorphic invariant.
The two cusp calculations show that it is constant, and its limit at `∞` is zero.
The Fricke involution interchanges the source and target.
-/

public section

open Complex Filter ModularForm UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology

namespace NewmanParity

/-- The classical modular invariant is unchanged by integral modular transformations. -/
theorem modularJ_smul (γ : SL(2, ℤ)) (z : ℍ) : modularJ (γ • z) = modularJ z := by
  have hγ : (mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hE : E₄ (γ • z) = denom (mapGL ℝ γ) z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' E₄ hγ z
  have hΔ : discriminant (γ • z) = denom (mapGL ℝ γ) z ^ (12 : ℤ) * discriminant z := by
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ z
    simp only [CuspForm.coe_discriminant] at h
    exact h
  have hd : denom (mapGL ℝ γ : GL (Fin 2) ℝ) z ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  unfold modularJ
  rw [hE, hΔ, mul_pow, ← zpow_natCast, ← zpow_mul]
  norm_num
  rw [mul_div_mul_left _ _ (pow_ne_zero 12 hd)]

private theorem modularJ_holo : MDiff modularJ := by
  have hE := ModularFormClass.holo E₄
  have hΔ : MDiff discriminant := CuspFormClass.holo CuspForm.discriminant
  rw [mdifferentiable_iff] at hE hΔ ⊢
  intro z hz
  exact ((hE z hz).pow 3).div (hΔ z hz) (discriminant_ne_zero _)

private theorem levelThreeAnalyticT_holo : MDiff levelThreeAnalyticT := by
  rw [mdifferentiable_iff]
  let f (z : ℂ) := (ModularForm.eta z / ModularForm.eta (3 * z)) ^ (12 : ℕ)
  refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h₁ := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using
        eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
    have hn : ModularForm.eta (3 * z) ≠ 0 := eta_ne_zero (by
      change 0 < ((3 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz)
    exact (h₁.div h₃ hn).pow 12
  · simp [f, levelThreeAnalyticT, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private theorem levelThreeSourceJ_holo :
    MDiff (fun z ↦ levelThreeSourceJ (levelThreeAnalyticT z)) := by
  have h := levelThreeAnalyticT_holo
  rw [mdifferentiable_iff] at h ⊢
  intro z hz
  unfold levelThreeSourceJ
  have h27 : DifferentiableWithinAt ℂ (fun _ : ℂ ↦ (27 : ℂ)) upperHalfPlaneSet z :=
    differentiableWithinAt_const _
  have h243 : DifferentiableWithinAt ℂ (fun _ : ℂ ↦ (243 : ℂ)) upperHalfPlaneSet z :=
    differentiableWithinAt_const _
  exact (((h z hz).add h27).mul (((h z hz).add h243).pow 3)).div ((h z hz).pow 3)
    (pow_ne_zero _ (levelThreeAnalyticT_ne_zero _))

private theorem levelThreeSourceJ_fricke {t : ℂ} (ht : t ≠ 0) :
    levelThreeSourceJ ((3 : ℂ) ^ 6 / t) = levelThreeTargetJ t := by
  unfold levelThreeSourceJ levelThreeTargetJ
  field_simp [ht]
  ring

private noncomputable def thirdScale : {x : ℝ // 0 < x} := ⟨1 / 3, by norm_num⟩

private theorem S_smul_eq_levelThreeFricke (z : ℍ) :
    S • z = levelThreeFricke (thirdScale • z) := by
  unfold levelThreeFricke
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_scalePoint, coe_pos_real_smul, Complex.real_smul]
  norm_num [thirdScale]
  ring

private theorem jSourceDifference_tendsto_zeroCusp :
    ∃ c : ℂ, Tendsto
      (fun z ↦ modularJ (S • z) - levelThreeSourceJ (levelThreeAnalyticT (S • z)))
      atImInfty (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_modularJ_scaleThree_sub_levelThreeTargetJ
  refine ⟨c, (hc.comp (tendsto_pos_real_smul_atImInfty thirdScale)).congr ?_⟩
  intro z
  dsimp only [Function.comp_apply]
  conv_rhs => rw [S_smul_eq_levelThreeFricke]
  rw [levelThreeAnalyticT_fricke, levelThreeSourceJ_fricke (levelThreeAnalyticT_ne_zero _)]
  rw [levelThreeFricke, modularJ_smul]

private theorem isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ}
    (hc : Tendsto f atImInfty (𝓝 c)) : IsBoundedAtImInfty f := by
  have hnorm := hc.norm
  have h := hnorm.eventually (eventually_lt_nhds (lt_add_one ‖c‖))
  obtain ⟨a, ha⟩ := atImInfty_mem _ |>.mp h
  exact isBoundedAtImInfty_iff.mpr ⟨‖c‖ + 1, a, fun z hz ↦ (ha z hz).le⟩

/-- In the actual eta coordinate `t(τ)`, the source elliptic curve has
`j = (t+27)(t+243)³/t³`. -/
theorem modularJ_eq_levelThreeSourceJ (z : ℍ) :
    modularJ z = levelThreeSourceJ (levelThreeAnalyticT z) := by
  let f (w : ℍ) := modularJ w - levelThreeSourceJ (levelThreeAnalyticT w)
  have hf : MDiff f := modularJ_holo.sub levelThreeSourceJ_holo
  have h₁ : Tendsto f atImInfty (𝓝 0) := tendsto_modularJ_sub_levelThreeSourceJ
  obtain ⟨c, hc⟩ := jSourceDifference_tendsto_zeroCusp
  obtain ⟨C, hC⟩ := constant_of_levelThree_cusps f hf
    (fun γ hγ w ↦ by simp only [f, modularJ_smul, levelThreeAnalyticT_smul γ hγ])
    (isBoundedAtImInfty_of_tendsto h₁) (isBoundedAtImInfty_of_tendsto hc)
  rw [hC] at h₁
  have hz : C = 0 := tendsto_nhds_unique tendsto_const_nhds h₁
  exact sub_eq_zero.mp (by simpa only [f, hz, Function.const_apply] using congrFun hC z)

/-- In the same actual coordinate `t(τ)`, the degree-three quotient has
`j(3τ) = (t+27)(t+3)³/t`. -/
theorem modularJ_scaleThree_eq_levelThreeTargetJ (z : ℍ) :
    modularJ (scalePoint 3 (by decide) z) = levelThreeTargetJ (levelThreeAnalyticT z) := by
  have h := modularJ_eq_levelThreeSourceJ (levelThreeFricke z)
  rw [levelThreeAnalyticT_fricke, levelThreeSourceJ_fricke (levelThreeAnalyticT_ne_zero z),
    levelThreeFricke, modularJ_smul] at h
  exact h

end NewmanParity
