module

public import NewmanParity.LevelSixDiagonalPolynomial
public import NewmanParity.LevelSixTopDeterminantTrace
import all NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixOrbitMap
import all NewmanParity.LevelSixDeterminantDiagonal
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ENat.BigOperators

/-!
# Root multiplicities of the reduced determinant diagonal polynomial

The reduced product never vanishes identically. Its polynomial root
multiplicities are ordinary analytic orders divided by the local order
of the Hauptmodul, which is one at split CM points.
-/

public section

open Filter Polynomial Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

/-- No finite product of the nonzero determinant factors can vanish identically:
indeed every local analytic order is finite. -/
theorem analyticOrderAt_levelSixDeterminantDiagonalProduct_ne_top {n : ℕ}
    (hn : 0 < n) (z : ℍ) :
    analyticOrderAt (levelSixDeterminantDiagonalProduct hn ∘ ofComplex) (z : ℂ) ≠ ⊤ := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  let f (C : LevelSixMovingDeterminantCoset hn) (w : ℂ) :=
    levelSixDeterminantDiagonalFactor hn C.val (ofComplex w)
  change analyticOrderAt (fun w ↦ ∏ C, f C w) (z : ℂ) ≠ ⊤
  rw [(analyticAt_finset_prod_and_order Finset.univ f (z : ℂ)
    (fun C _ ↦ analyticAt_levelSixDeterminantDiagonalFactor hn C.val z)).2]
  apply ENat.sum_ne_top.2
  intro C _
  have hF : AnalyticOnNhd ℂ (f C) upperHalfPlaneSet := fun w hw ↦
    analyticAt_levelSixDeterminantDiagonalFactor hn C.val (⟨w, hw⟩ : ℍ)
  obtain ⟨u, hu⟩ : ∃ u : ℍ, levelSixDeterminantDiagonalFactor hn C.val u ≠ 0 := by
    by_contra! h
    exact C.property (funext h)
  have hu' : f C (u : ℂ) ≠ 0 := by simpa only [f, ofComplex_apply] using hu
  have ht : analyticOrderAt (f C) (u : ℂ) ≠ ⊤ := by
    intro h
    have he : f C =ᶠ[𝓝 (u : ℂ)] 0 := analyticOrderAt_eq_top.mp h
    exact hu' he.eq_of_nhds
  exact hF.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
    u.coe_im_pos z.coe_im_pos ht

private theorem analyticOrderAt_polynomial_eval_eq_rootMultiplicity {P : Polynomial ℂ}
    (hP : P ≠ 0) (c : ℂ) :
    analyticOrderAt P.eval c = (P.rootMultiplicity c : ℕ∞) := by
  obtain ⟨Q, hQ, hnd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP c
  refine ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P c trivial).analyticOrderAt_eq_natCast).mpr
    ⟨Q.eval, AnalyticOnNhd.eval_polynomial Q c trivial, ?_, Filter.Eventually.of_forall fun z ↦ ?_⟩
  · exact fun h ↦ hnd ((Polynomial.dvd_iff_isRoot).mpr h)
  · simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, smul_eq_mul] using congrArg (Polynomial.eval z) hQ

/-- The local multiplicity of the actual diagonal product is the polynomial
root multiplicity times the ramification index of the actual Hauptmodul. -/
theorem analyticOrderAt_levelSixDeterminantDiagonalProduct_eq_rootMultiplicity_mul {n : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (z : ℍ) :
    analyticOrderAt (levelSixDeterminantDiagonalProduct hn ∘ ofComplex) (z : ℂ) =
      (P.rootMultiplicity (levelSixAnalyticJ z) : ℕ∞) *
      analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
        (z : ℂ) := by
  have hne : P ≠ 0 := by
    intro hz
    have ht := analyticOrderAt_levelSixDeterminantDiagonalProduct_ne_top hn z
    apply ht
    apply analyticOrderAt_eq_top.mpr
    filter_upwards with w
    simpa [hz] using (hP (ofComplex w)).symm
  let J := levelSixAnalyticJ ∘ ofComplex
  have hJ : AnalyticAt ℂ J (z : ℂ) := analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos
  have hE : levelSixDeterminantDiagonalProduct hn ∘ ofComplex = P.eval ∘ J := by
    funext w
    exact (hP (ofComplex w)).symm
  rw [hE, (AnalyticOnNhd.eval_polynomial P (J (z : ℂ)) trivial).analyticOrderAt_comp hJ,
    analyticOrderAt_polynomial_eval_eq_rootMultiplicity hne]
  simp only [J, Function.comp_apply, ofComplex_apply]

/-- At a split CM point, the multiplicity of the polynomial root is exactly
its number of vanishing ordinary moving cosets. -/
theorem rootMultiplicity_levelSixDeterminantDiagonalPolynomial_split {n d : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (hd : 0 < d) (hds : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) :
    P.rootMultiplicity (levelSixAnalyticJ (Q.point hd)) =
      Nat.card {C : LevelSixMovingDeterminantCoset hn //
        levelSixDeterminantDiagonalFactor hn C.val (Q.point hd) = 0} := by
  let z := Q.point hd
  have hJ : AnalyticAt ℂ (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) :=
    analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos
  have ho : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = 1 := by
    have hderiv := deriv_levelSixAnalyticJ_ne_zero_split_CM hd hds Q
    simpa only [Function.comp_apply, ofComplex_apply] using
      hJ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hderiv
  have h := analyticOrderAt_levelSixDeterminantDiagonalProduct_eq_rootMultiplicity_mul hn P hP z
  rw [ho, mul_one] at h
  exact_mod_cast h.symm.trans (analyticOrderAt_levelSixDeterminantDiagonalProduct_split hn hd hds Q)

/-- The two ordinary traces `±1` give a double polynomial root at every
point of the top split discriminant. Other factors need not be absent. -/
theorem two_le_rootMultiplicity_levelSixDeterminantDiagonalPolynomial_top {n d : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - 1) (hds : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) :
    2 ≤ P.rootMultiplicity (levelSixAnalyticJ (Q.point hd)) := by
  rw [rootMultiplicity_levelSixDeterminantDiagonalPolynomial_split hn P hP hd hds Q]
  have h := two_le_analyticOrderAt_levelSixDeterminantDiagonalProduct_top hn hd hD hds Q
  rw [analyticOrderAt_levelSixDeterminantDiagonalProduct_split hn hd hds Q] at h
  exact_mod_cast h

end NewmanParity
