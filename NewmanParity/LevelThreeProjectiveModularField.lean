import NewmanParity.LevelThreeModularField
import NewmanParity.LevelThreeProjectivePullback

/-!
# The projective source field and its Laurent modular realization

The function field of the projective integral model is identified with the
rational modular function field at level three. The projective map to the
source `j`-line agrees with the map sending the affine coordinate to `j(q)`.
-/

open AlgebraicGeometry
open scoped LaurentSeries

namespace NewmanParity.LevelThreeProjective

noncomputable section

open LevelThreeAffine

/-- The actual projective source function field, realized by its Laurent expansions. -/
def projectiveModularFieldEquiv :
    (Line TwoLocal).functionField ≃+* ModularCurve.modularFunctionFieldFull 3 :=
  projectiveFunctionFieldEquiv.trans levelThreeModularFieldEquiv

/-- In the modular realization the pullback of the affine `j` coordinate is the classical
Laurent `j`-expansion. -/
theorem projectiveModularFieldEquiv_pullback_j :
    (projectiveModularFieldEquiv (projectiveGenericPullback Polynomial.X) : LaurentSeries ℚ) =
      ModularCurve.jq := by
  change (levelThreeModularFieldEquiv (projectiveFunctionFieldEquiv
    (projectiveGenericPullback Polynomial.X)) : LaurentSeries ℚ) = ModularCurve.jq
  rw [levelThreeModularFieldEquiv_apply, projectiveFunctionFieldEquiv_pullback_j, jq_eq_levelThreeT]
  simp only [map_div₀, map_mul, map_pow, map_add, levelThreeRatFuncEvaluation_X, map_ofNat]

end

end NewmanParity.LevelThreeProjective
