module

public import NewmanParity.JacobiSplitHolomorphy
public import NewmanParity.JacobiComponentGrowth

/-!
# A weight-eight modular form from split Jacobi coefficients

The fourth power of the eta-cleared average of the unit components of
Zagier's weight-two index-six Jacobi function belongs to level 576.
-/

public section

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace NewmanParity

/-- The actual eta-cleared split scalar raised to the fourth power, bundled
as a holomorphic modular form of weight eight at level 576. -/
@[expose] noncomputable def splitJacobiEtaFourthModularForm :
    ModularForm ((CongruenceSubgroup.Gamma0 576).map (mapGL ℝ)) 8 where
  toFun z := splitJacobiEta z ^ 4
  slash_action_eq' := splitJacobiEtaFourth_slash_invariant
  holo' := mdifferentiable_splitJacobiEta.pow 4
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ ?_
    apply splitJacobiEtaFourth_cusp_bound_of_components (γ := γ)
    intro r
    exact bdd_eta_mul_zagierJacobiSixThetaComponent r.val

/-- The modular form has the prescribed actual analytic value at each point. -/
@[simp] theorem splitJacobiEtaFourthModularForm_apply (z : ℍ) :
    splitJacobiEtaFourthModularForm z = splitJacobiEta z ^ (4 : ℕ) := rfl

end NewmanParity
