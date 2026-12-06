module

public import NewmanParity.LevelThreeJ
import all NewmanParity.LevelThreeJ
import all NewmanParity.LevelThreeJCusp

/-!
# Nonzero values of the actual level-three eta coordinate

If a nonzero value were omitted, its translated reciprocal would define a
holomorphic invariant bounded at both cusps. Constancy then contradicts its
limit zero at infinity.
-/

public section

open Complex Filter ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace NewmanParity

/-- Every nonzero complex number is attained by the actual level-three eta quotient. -/
theorem exists_levelThreeAnalyticT_eq (c : ℂ) (hc : c ≠ 0) :
    ∃ z : ℍ, levelThreeAnalyticT z = c := by
  by_contra! h
  let f (z : ℍ) : ℂ := (levelThreeAnalyticT z - c)⁻¹
  have hne (z : ℍ) : levelThreeAnalyticT z - c ≠ 0 := sub_ne_zero.mpr (h z)
  have hf : MDiff f := by
    have hT : MDiff levelThreeAnalyticT := levelThreeAnalyticT_holo
    rw [mdifferentiable_iff] at hT ⊢
    intro z hz
    exact ((hT z hz).sub (differentiableWithinAt_const _)).inv (hne (ofComplex z))
  have hinfty : Tendsto f atImInfty (𝓝 0) := by
    let g (z : ℍ) := (levelThreeAnalyticT z)⁻¹
    have hg : Tendsto g atImInfty (𝓝 0) := levelThreeAnalyticT_inv_tendsto
    have hden : Tendsto (fun z ↦ 1 - c * g z) atImInfty (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hg.const_mul c)
    have hdiv := hg.div hden one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr fun z ↦ ?_
    have hz := levelThreeAnalyticT_ne_zero z
    change (levelThreeAnalyticT z)⁻¹ / (1 - c * (levelThreeAnalyticT z)⁻¹) =
      (levelThreeAnalyticT z - c)⁻¹
    have hd : 1 - c * (levelThreeAnalyticT z)⁻¹ =
        (levelThreeAnalyticT z - c) / levelThreeAnalyticT z := by
      rw [sub_div, div_self hz, div_eq_mul_inv c]
    rw [hd]
    field_simp [hz, hne z]
  have hzero : Tendsto (fun z ↦ f (S • z)) atImInfty (𝓝 (-c)⁻¹) := by
    have hi := levelThreeAnalyticT_inv_tendsto.comp (tendsto_pos_real_smul_atImInfty thirdScale)
    have ht : Tendsto (fun z ↦ levelThreeAnalyticT (S • z)) atImInfty (𝓝 0) := by
      have ht' := hi.const_mul ((3 : ℂ) ^ 6)
      rw [mul_zero] at ht'
      refine ht'.congr fun z ↦ ?_
      rw [Function.comp_apply, S_smul_eq_levelThreeFricke, levelThreeAnalyticT_fricke,
        div_eq_mul_inv]
    have hsub := ht.sub (tendsto_const_nhds (x := c))
    rw [zero_sub] at hsub
    exact hsub.inv₀ (neg_ne_zero.mpr hc)
  obtain ⟨C, hC⟩ := constant_of_levelThree_cusps f hf
    (fun γ hγ w ↦ by simp only [f, levelThreeAnalyticT_smul γ hγ])
    (isBoundedAtImInfty_of_tendsto hinfty) (isBoundedAtImInfty_of_tendsto hzero)
  have h0 : C = 0 := by
    rw [hC] at hinfty
    exact tendsto_nhds_unique tendsto_const_nhds hinfty
  exact inv_ne_zero (hne .I) (by simpa only [f, h0, Function.const_apply] using congrFun hC .I)

end NewmanParity
