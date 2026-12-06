module

public import NewmanParity.LevelSixProjectiveCosets
import all NewmanParity.LevelSixCMOrbits
import all NewmanParity.LevelSixProjectiveCosets
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Instances.Int

/-!
# Proper discontinuity of the actual projective level-six action

The real determinant-one action is proper. The integral determinant-one
matrices embed as a closed discrete subgroup, and the four projective
Atkin–Lehner representatives preserve compactness. This gives the Hausdorff
orbit quotient and local neighborhoods separated from nonstabilizing translates.
-/

public section

open UpperHalfPlane Set Topology
open scoped MatrixGroups

namespace NewmanParity

private theorem sl₂z_properlyDiscontinuous : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)
  have hf : IsClosedEmbedding f := Int.isClosedEmbedding_coe_real.specialLinearGroup_map
  let : ProperSMul SL(2, ℤ) ℍ := properSMul_of_isClosedEmbedding f hf (fun _ _ ↦ rfl)
  exact properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance

private theorem continuous_levelSixAtkinRepresentative (b c : Bool) :
    Continuous (levelSixAtkinRepresentative b c : ℍ → ℍ) := by
  have h (p e : Bool) : Continuous (optionalAtkin p e : ℍ → ℍ) := by
    cases e
    · exact continuous_id
    · change Continuous (fun z : ℍ ↦ atkinLehnerMatrix p • z)
      exact continuous_const_smul _
  exact (h false b).comp (h true c)

/-- Each projective transformation is continuous on the upper half-plane. -/
instance levelSix_continuousConstSMul : ContinuousConstSMul levelSixProjectiveGroup ℍ where
  continuous_const_smul g := by
    change Continuous (g.val : ℍ → ℍ)
    obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
    rw [hγ]
    simp only [Equiv.Perm.coe_mul]
    have h : Continuous (fun z : ℍ ↦ (γ : SL(2, ℤ)) • z) := by
      change Continuous (fun z : ℍ ↦ ((γ : SL(2, ℤ)) : SL(2, ℝ)) • z)
      exact continuous_const_smul _
    exact h.comp (continuous_levelSixAtkinRepresentative b c)

/-- The action of `Γ₀*(6)` by the actual projective transformations is properly
discontinuous: only finitely many transformations move one compact set to meet another. -/
instance levelSix_properlyDiscontinuous : ProperlyDiscontinuousSMul levelSixProjectiveGroup ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    let := sl₂z_properlyDiscontinuous
    let W (p : Bool × Bool) := levelSixAtkinRepresentative p.1 p.2
    let S (p : Bool × Bool) : Set SL(2, ℤ) :=
      {g | ((g • ·) '' (W p '' K) ∩ L).Nonempty}
    let f (p : Bool × Bool) (g : SL(2, ℤ)) : Equiv.Perm ℍ := MulAction.toPerm g * W p
    have hS (p : Bool × Bool) : (S p).Finite :=
      finite_disjoint_inter_image (hK.image (continuous_levelSixAtkinRepresentative p.1 p.2)) hL
    have hU : (⋃ p, f p '' S p).Finite := Set.finite_iUnion fun p ↦ (hS p).image (f p)
    refine (hU.preimage Subtype.val_injective.injOn).subset ?_
    intro g hg
    obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
    change g.val ∈ ⋃ p, f p '' S p
    refine mem_iUnion.mpr ⟨(b, c), (γ : SL(2, ℤ)), ?_, ?_⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
      change g.val z ∈ L at hgz
      rw [hγ, Equiv.Perm.mul_apply, levelSixGammaPerm_apply] at hgz
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hgz⟩
    · exact (congrArg (· * W (b, c)) (levelSixGammaPerm_eq_toPerm γ).symm).trans hγ.symm

/-- The orbit space of the upper half-plane under the genuine extended action,
with its quotient topology. No cusp is adjoined in this definition. -/
abbrev LevelSixAnalyticOrbit := Quotient (MulAction.orbitRel levelSixProjectiveGroup ℍ)

/-- The extended orbit space is Hausdorff. -/
theorem levelSix_analyticOrbit_t2 : T2Space LevelSixAnalyticOrbit := inferInstance

end NewmanParity
