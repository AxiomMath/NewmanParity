module

public import NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixTwistFixedForms
import all NewmanParity.LevelSixDeterminantCosets
import all NewmanParity.LevelSixEllipticMatrices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Ordinary determinant classes over the top split discriminant

Two sign-normalized ordinary matrices fixing the same point give
distinct left cosets unless the matrices coincide. In particular the
two traces `r = ±1` at discriminant `1 - 4n` produce two distinct
vanishing factors at every actual split CM point of that discriminant,
including imprimitive forms. Other factors (including twists) may also
vanish at the same point.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private theorem LevelSixDeterminantMatrix.eq_smul_one_of_globally_fixed {n : ℕ}
    (A : LevelSixDeterminantMatrix n) (hn : 0 < n) (h : ∀ w : ℍ, A.realMatrix hn • w = w) :
    A.matrix = A.matrix 0 0 • 1 := by
  let i : ℍ := ⟨Complex.I, by simp⟩
  let j : ℍ := ⟨1 + Complex.I, by simp⟩
  have hi := (A.fixed_equations hn i (h i)).1
  have hj := (A.fixed_equations hn j (h j)).1
  have hir : i.re = 0 := Complex.I_re
  have hjr : j.re = 1 := by simp [j, UpperHalfPlane.re]
  rw [hir] at hi
  rw [hjr] at hj
  have hc : (A.matrix 1 0 : ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * (hj - hi)
  exact A.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hn i (h i) (by exact_mod_cast hc)

/-- In the ordinary correspondence, fixed matrices with positive lower-left
entry are uniquely determined by their left coset at an anchored point. -/
theorem LevelSixDeterminantMatrix.eq_of_fixed_of_coset_eq {n : ℕ} (hn : 0 < n)
    (A B : LevelSixDeterminantMatrix n) (z : ℍ)
    (ha : A.realMatrix hn • z = z) (hb : B.realMatrix hn • z = z)
    (ha₁ : 0 < A.matrix 1 0) (hb₁ : 0 < B.matrix 1 0)
    (h : (Quotient.mk _ A : LevelSixDeterminantCoset n) = Quotient.mk _ B) : A = B := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • B = A at hg
  have hfix : levelSixGammaPerm g z = z := by
    rw [levelSixGammaPerm_apply]
    calc
      _ = (g : SL(2, ℤ)) • (B.realMatrix hn • z) := congrArg ((g : SL(2, ℤ)) • ·) hb.symm
      _ = z := (B.realMatrix_smul_smul hn g z).symm.trans (hg ▸ ha)
  have hperm := levelSixGammaPerm_eq_one_of_fix g z hfix
  let G : LevelSixDeterminantMatrix 1 :=
    ⟨g.val, g.val.det_coe, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp g.property)⟩
  have hG (w : ℍ) : G.realMatrix Nat.one_pos • w = w := by
    have hh : (g : SL(2, ℤ)) • w = w := by
      rw [← levelSixGammaPerm_apply, hperm, Equiv.Perm.one_apply]
    have hreal : G.realMatrix Nat.one_pos = Matrix.SpecialLinearGroup.mapGL ℝ g.val := by
      apply Units.ext
      rfl
    rw [hreal]
    exact hh
  let k := G.matrix 0 0
  have hk : G.matrix = k • 1 := G.eq_smul_one_of_globally_fixed Nat.one_pos hG
  have hk₁ : k ^ 2 = 1 := by
    have hdet : G.matrix.det = 1 := G.determinant
    rw [hk, Matrix.det_fin_two] at hdet
    simpa [Matrix.smul_apply, pow_two] using hdet
  have hmat : A.matrix = k • B.matrix := by
    rw [← hg, B.smul_matrix]
    change G.matrix * B.matrix = _
    rw [hk, Matrix.smul_mul, Matrix.one_mul]
  have he : k = 1 := by
    rcases sq_eq_one_iff.mp hk₁ with h | h
    · exact h
    · have hbad : A.matrix 1 0 = k * B.matrix 1 0 :=
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 1 0) hmat
      rw [h, neg_one_mul] at hbad
      omega
  apply LevelSixDeterminantMatrix.ext
  simpa [he] using hmat

/-- Each top split form produces two different vanishing moving cosets, one
from trace `+1` and one from trace `-1`. It follows that the analytic order
of the whole reduced product is at least two at that point. -/
theorem two_le_analyticOrderAt_levelSixDeterminantDiagonalProduct_top {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hD : (d : ℤ) = 4 * n - 1) (hds : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) :
    (2 : ℕ∞) ≤ analyticOrderAt (fun w : ℂ ↦
      levelSixDeterminantDiagonalProduct hn (ofComplex w)) (Q.point hd : ℂ) := by
  classical
  let z := Q.point hd
  let hpos : (d : ℤ) = 4 * n - (1 : ℤ) ^ 2 := by simpa using hD
  let hneg : (d : ℤ) = 4 * n - (-1 : ℤ) ^ 2 := by simpa using hD
  let X : LevelSixOrientedCMForm d Q.orientation := ⟨Q, rfl⟩
  let A := LevelSixEllipticMatrix.ofOrientedForm hpos X
  let B := LevelSixEllipticMatrix.ofOrientedForm hneg X
  have hfix {r : ℤ} (hh : (d : ℤ) = 4 * n - r ^ 2) :
      (LevelSixEllipticMatrix.ofOrientedForm hh X).realMatrix hn • z = z := by
    apply ((LevelSixEllipticMatrix.ofOrientedForm hh X).realMatrix_smul_eq_self_iff hd hh hn z).mpr
    exact congrArg (fun R : LevelSixOrientedCMForm d Q.orientation ↦ R.val.point hd)
      ((levelSixEllipticMatrixEquiv hh).apply_symm_apply X).symm
  have hmov {r : ℤ} (hh : (d : ℤ) = 4 * n - r ^ 2) :
      levelSixDeterminantDiagonalFactor hn
        (Quotient.mk _ (LevelSixEllipticMatrix.ofOrientedForm hh X).toDeterminantMatrix) ≠ 0 := by
    intro heq
    have h₁ := analyticOrderAt_levelSixDiagonalFactor_split hd hh hds hn
      (LevelSixEllipticMatrix.ofOrientedForm hh X) z (hfix hh)
    have h₂ : (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ
        ((LevelSixEllipticMatrix.ofOrientedForm hh X).realMatrix hn • ofComplex w)) = 0 := by
      funext w
      have hzero := congrFun heq (ofComplex w)
      rw [levelSixDeterminantDiagonalFactor_mk,
        LevelSixEllipticMatrix.toDeterminantMatrix_realMatrix] at hzero
      exact hzero
    rw [h₂] at h₁
    have hz : analyticOrderAt (0 : ℂ → ℂ) (z : ℂ) = ⊤ := by
      apply analyticOrderAt_eq_top.mpr
      exact Filter.EventuallyEq.rfl
    rw [hz] at h₁
    exact (by decide : (⊤ : ℕ∞) ≠ 1) h₁
  let a : LevelSixMovingDeterminantCoset hn := ⟨Quotient.mk _ A.toDeterminantMatrix, hmov hpos⟩
  let b : LevelSixMovingDeterminantCoset hn := ⟨Quotient.mk _ B.toDeterminantMatrix, hmov hneg⟩
  let V := {C : LevelSixMovingDeterminantCoset hn //
    levelSixDeterminantDiagonalFactor hn C.val z = 0}
  let aV : V := ⟨a, by
    change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ A.toDeterminantMatrix) z = 0
    rw [levelSixDeterminantDiagonalFactor_mk, A.toDeterminantMatrix_realMatrix,
      hfix hpos, sub_self]⟩
  let bV : V := ⟨b, by
    change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ B.toDeterminantMatrix) z = 0
    rw [levelSixDeterminantDiagonalFactor_mk, B.toDeterminantMatrix_realMatrix,
      hfix hneg, sub_self]⟩
  have hab : aV ≠ bV := by
    intro heq
    have hcoset := congrArg (fun x : V ↦ x.val.val) heq
    have hAB := A.toDeterminantMatrix.eq_of_fixed_of_coset_eq hn B.toDeterminantMatrix z
      (by rw [A.toDeterminantMatrix_realMatrix]; exact hfix hpos)
      (by rw [B.toDeterminantMatrix_realMatrix]; exact hfix hneg)
      A.lowerLeft_pos B.lowerLeft_pos hcoset
    have htr := congrArg (fun Y : LevelSixDeterminantMatrix n ↦ Y.matrix 0 0 + Y.matrix 1 1) hAB
    change A.matrix 0 0 + A.matrix 1 1 = B.matrix 0 0 + B.matrix 1 1 at htr
    exact (by decide : (1 : ℤ) ≠ -1) (A.trace.symm.trans (htr.trans B.trace))
  let f : Bool → V := fun p ↦ if p then aV else bV
  have hf : Function.Injective f := by
    intro u v huv
    cases u <;> cases v <;> simp [f, hab, hab.symm] at huv ⊢
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  have hc := Nat.card_le_card_of_injective f hf
  have hBool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hBool] at hc
  rw [analyticOrderAt_levelSixDeterminantDiagonalProduct_split hn hd hds Q]
  change (2 : ℕ∞) ≤ (Nat.card V : ℕ∞)
  exact_mod_cast hc

end NewmanParity
