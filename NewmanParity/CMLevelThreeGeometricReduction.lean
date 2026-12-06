import NewmanParity.CMReducedClassPolynomial
import NewmanParity.LevelThreeGeometricPullback

/-!
# The reduced classical class-polynomial tests on geometric markings

At every ordinary geometric mark of order three, the two substitutions in the
reduction of the classical Hilbert class polynomial test the source and the
explicit rational isogeny target. The maps are represented on geometric
point groups; this is not a comparison of specialized endomorphism rings.
-/

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F] [IsAlgClosed F]

/-- The actual cleared and reciprocal class polynomials test the endpoints of
each marked rational point map on an ordinary characteristic-two curve. The
gcd tests their simultaneous vanishing. -/
theorem exists_levelThreeSubgroupQuotient_cm_root_criteria
    {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D)
    (W : WeierstrassCurve F) [W.IsElliptic] (hj : W.j ≠ 0)
    (H : {H : AddSubgroup W.toAffine.Point // Nat.card H = 3}) :
    ∃ (b : F) (hb : b ≠ 0) (h₁ : b + 1 ≠ 0),
      letI := levelThreeTateCurve_isElliptic hb h₁
      letI := levelThreeTateTarget_isElliptic hb h₁
      ∃ e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point,
      let V := levelThreeTateTarget b
      let q := (levelThreeTateQuotientHom (b := b) hb h₁).comp e.symm.toAddMonoidHom
      let t : F := levelThreeSubgroupsEquivSourceFiber W hj H
      let C_D := cmHilbertClassPolynomialModTwo D hD hsq
      let f := ZMod.castHom (dvd_refl 2) F
      q ∈ rationalHomSet F W V ∧ Function.Surjective q ∧ q.ker = H.val ∧
      V.j = (t + 1) ^ 4 / t ∧
      ((clearedJPolynomial C_D).eval₂ f t = 0 ↔ C_D.eval₂ f V.j = 0) ∧
      ((reciprocalJPolynomial C_D).eval₂ f t = 0 ↔ C_D.eval₂ f W.j = 0) ∧
      ((edgePolynomial C_D).eval₂ f t = 0 ↔ C_D.eval₂ f V.j = 0 ∧ C_D.eval₂ f W.j = 0) :=
  exists_levelThreeSubgroupQuotient_root_criteria W hj H (ZMod.castHom (dvd_refl 2) F)
    (monic_cmHilbertClassPolynomialModTwo D hD hsq)

end NewmanParity
