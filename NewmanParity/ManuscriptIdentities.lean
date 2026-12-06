import NewmanParity.CMExample23Polynomials
import NewmanParity.LZTracePartition
import NewmanParity.QuotedPolynomialExample

/-!
# Class-polynomial identities for the odd series and the first example

The first logarithmic expression for the odd Lambert series uses the
reduced level-six class polynomial. At discriminant `-23`, its reciprocal
pullback can be compared directly with the classical edge polynomial.
-/

open Polynomial
open scoped LaurentSeries

namespace NewmanParity

/-- The odd partition Lambert series is the class-number correction of
the level-six class-polynomial logarithmic derivative at `x = t + t⁻¹`. -/
theorem coe_oddLambertSeries_eq_levelSixClassLogDerivative {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    let P := (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom (ZMod 2))
    let t := levelThreeT (ZMod 2)
    let x := t + t⁻¹
    (oddLambertSeries D : LaurentSeries (ZMod 2)) =
      (cmClassNumber D : LaurentSeries (ZMod 2)) +
        x * P.derivative.eval₂ HahnSeries.C x / P.eval₂ HahnSeries.C x := by
  rw [coe_oddLambertSeries_eq_edgeQuotient hd hD hsq, eulerDerivative_eq]
  exact edgeLogDerivative_eq_levelSixClassPolynomial hd hD hsq

/-- At discriminant `-23`, the actual reduced level-six cubic gives the same
reciprocal edge polynomial as the actual classical Hilbert class polynomial. -/
theorem cmLevelSixEdgeComparison_23 :
    let hd : 0 < (23 : ℕ) := by decide
    let hD : (23 : ℕ) % 24 = 23 := by decide
    let hsq := (show Nat.Prime 23 by norm_num).squarefree
    let P := (cmLevelSixClassPolynomialInt hd hD hsq).map (Int.castRingHom (ZMod 2))
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo 23 hD hsq)
    let x : (ZMod 2)[X] := X
    P = x ^ 3 + x ^ 2 + 1 ∧ etaReciprocalPullback P = G ∧
      G = x ^ 6 + x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  dsimp only
  refine ⟨?_, (edgePolynomial_C_D_eq_etaReciprocalPullback _ _ _).symm, ?_⟩
  · rw [show cmLevelSixClassPolynomialInt (D := 23) (by decide) (by decide)
      (show Nat.Prime 23 by norm_num).squarefree = quotedLevelSixPolynomial23 by
        rw [cmLevelSixClassPolynomialInt_23, quotedLevelSixPolynomial23]
        simp only [map_ofNat]]
    exact quotedLevelSixPolynomial23_mod_two
  · rw [cmHilbertClassPolynomialModTwo_23, edgePolynomial_example23]

end NewmanParity
