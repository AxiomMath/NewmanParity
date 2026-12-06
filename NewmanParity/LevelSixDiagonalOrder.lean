module

public import NewmanParity.LevelSixSplitTwists
import all NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.LevelSixTwistFixedForms
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The local order of the finite diagonal product at a split point

Every moving factor is holomorphic on the upper half-plane. A factor
through a split point has order one if it vanishes, and order zero
otherwise. Thus the order of the full reduced product is precisely the
number of its vanishing cosets at such a point.
-/

public section

open UpperHalfPlane Set
open scoped BigOperators

namespace NewmanParity

/-- Every determinant-coset factor is analytic in the upper-half-plane chart. -/
theorem analyticAt_levelSixDeterminantDiagonalFactor {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) (z : ℍ) :
    AnalyticAt ℂ (fun w : ℂ ↦ levelSixDeterminantDiagonalFactor hn C (ofComplex w)) (z : ℂ) := by
  let A := Quotient.out C
  let J := levelSixAnalyticJ ∘ ofComplex
  let F (w : ℂ) := ((A.matrix 0 0 : ℂ) * w + (A.matrix 0 1 : ℂ)) /
    ((A.matrix 1 0 : ℂ) * w + (A.matrix 1 1 : ℂ))
  have hJ : AnalyticAt ℂ J (z : ℂ) := analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos
  have hF : AnalyticAt ℂ F (z : ℂ) := ((analyticAt_const.mul analyticAt_id).add
    analyticAt_const).div ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    (A.denom_ne_zero hn z)
  have hFz : F (z : ℂ) = (A.realMatrix hn • z : ℍ) :=
    (A.coe_realMatrix_smul hn z).symm
  have hJF : AnalyticAt ℂ J (F (z : ℂ)) := by
    rw [hFz]
    exact analyticOnNhd_levelSixAnalyticJ _ (A.realMatrix hn • z : ℍ).coe_im_pos
  apply (hJ.sub (hJF.comp hF)).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  have hFw : F w = (A.realMatrix hn • τ : ℍ) := (A.coe_realMatrix_smul hn τ).symm
  change J w - J (F w) = _
  rw [hFw, show w = (τ : ℂ) from rfl]
  simp only [J, Function.comp_apply, ofComplex_apply, levelSixDeterminantDiagonalFactor_out]
  rfl

private theorem analyticAt_finset_prod_and_order {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z ∧
      analyticOrderAt (fun w ↦ ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simpa only [Finset.prod_empty] using (analyticAt_const (v := (1 : ℂ)) (x := z))
    · simp only [Finset.prod_empty, Finset.sum_empty, analyticOrderAt_eq_zero]
      exact Or.inr one_ne_zero
  | insert a s ha ih =>
    obtain ⟨hs, horder⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨ha'.mul hs, ?_⟩
    exact (analyticOrderAt_mul ha' hs).trans (congrArg (analyticOrderAt (f a) z + ·) horder)

/-- The actual reduced product is holomorphic throughout the upper half-plane. -/
theorem analyticAt_levelSixDeterminantDiagonalProduct {n : ℕ} (hn : 0 < n) (z : ℍ) :
    AnalyticAt ℂ (fun w : ℂ ↦ levelSixDeterminantDiagonalProduct hn (ofComplex w)) (z : ℂ) := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  exact (analyticAt_finset_prod_and_order Finset.univ
    (fun (C : LevelSixMovingDeterminantCoset hn) w ↦
      levelSixDeterminantDiagonalFactor hn C.val (ofComplex w)) (z : ℂ)
    (fun C _ ↦ analyticAt_levelSixDeterminantDiagonalFactor hn C.val z)).1

/-- At a split CM point, the analytic order of the actual reduced diagonal
product equals the number of vanishing ordinary left-coset factors. -/
theorem analyticOrderAt_levelSixDeterminantDiagonalProduct_split {n d : ℕ} (hn : 0 < n)
    (hd : 0 < d) (hds : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) :
    analyticOrderAt (fun w : ℂ ↦ levelSixDeterminantDiagonalProduct hn (ofComplex w))
      (Q.point hd : ℂ) = (Nat.card {C : LevelSixMovingDeterminantCoset hn //
        levelSixDeterminantDiagonalFactor hn C.val (Q.point hd) = 0} : ℕ∞) := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  let z := Q.point hd
  let f (C : LevelSixMovingDeterminantCoset hn) (w : ℂ) :=
    levelSixDeterminantDiagonalFactor hn C.val (ofComplex w)
  let p (C : LevelSixMovingDeterminantCoset hn) := levelSixDeterminantDiagonalFactor hn C.val z = 0
  change analyticOrderAt (fun w ↦ ∏ C, f C w) (z : ℂ) = (Nat.card (Subtype p) : ℕ∞)
  rw [(analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun C _ ↦
    analyticAt_levelSixDeterminantDiagonalFactor hn C.val z)).2]
  have hpt (C : LevelSixMovingDeterminantCoset hn) :
      analyticOrderAt (f C) (z : ℂ) = if p C then 1 else 0 := by
    by_cases hz : p C
    · simp only [hz, ite_true]
      exact analyticOrderAt_levelSixMovingDeterminantCoset_split hn C hd hds Q hz
    · simp only [hz, ite_false, analyticOrderAt_eq_zero]
      refine Or.inr ?_
      simpa only [f, ofComplex_apply] using hz
  simp only [hpt, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun C ↦ by simp [p])).symm

end NewmanParity
