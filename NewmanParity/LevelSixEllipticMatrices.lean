module

public import NewmanParity.LevelSixOrientedTraces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Elliptic integral matrices and oriented CM forms

For a matrix with trace `r` and determinant `n`, the fixed-point quadratic
has coefficients `(c, d - a, -b)`. Its discriminant is `r² - 4n`.
Choosing the lower-left entry positive removes the sign ambiguity of a
projective integral matrix. Imprimitive forms are not discarded.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Integral level-six matrices of prescribed determinant, trace and orientation,
with positive lower-left entry. -/
@[ext] structure LevelSixEllipticMatrix (n : ℕ) (r : ℤ) (β : ZMod 12) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  trace : matrix 0 0 + matrix 1 1 = r
  lowerLeft_pos : 0 < matrix 1 0
  level : (6 : ℤ) ∣ matrix 1 0
  orientation : ((matrix 1 1 - matrix 0 0 : ℤ) : ZMod 12) = β

/-- The fixed-point quadratic of an elliptic matrix is the oriented CM form
with positive leading coefficient. -/
def LevelSixEllipticMatrix.toOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LevelSixEllipticMatrix n r β) :
    LevelSixOrientedCMForm d β := by
  refine ⟨⟨⟨M.matrix 1 0, M.matrix 1 1 - M.matrix 0 0, -M.matrix 0 1,
    M.lowerLeft_pos, ?_⟩, M.level⟩, M.orientation⟩
  have hdet := M.determinant
  rw [Matrix.det_fin_two] at hdet
  have htrace := congrArg (fun t : ℤ ↦ t ^ 2) M.trace
  linear_combination -4 * hdet + htrace + hD

private theorem matrix_of_orientedForm_parity {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    (r : ZMod 2) = (Q.val.b : ZMod 2) := by
  have h : Q.val.b ^ 2 - 4 * Q.val.a * Q.val.c = -(4 * (n : ℤ) - r ^ 2) :=
    Q.val.disc.trans (congrArg Neg.neg hD)
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h
  have hs : ∀ x : ZMod 2, x ^ 2 = x := by decide
  simpa [hs, show (4 : ZMod 2) = 0 by decide, eq_comm] using h₂

private theorem matrix_of_orientedForm_entries {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    2 * ((r - Q.val.b) / 2) = r - Q.val.b ∧
      2 * ((r + Q.val.b) / 2) = r + Q.val.b := by
  have h := matrix_of_orientedForm_parity hD Q
  have hsub : (2 : ℤ) ∣ r - Q.val.b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  have hadd : (2 : ℤ) ∣ r + Q.val.b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add, h, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  exact ⟨Int.mul_ediv_cancel' hsub, Int.mul_ediv_cancel' hadd⟩

/-- Recover the unique integral matrix with the specified trace and prescribed
fixed-point quadratic. -/
def LevelSixEllipticMatrix.ofOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    LevelSixEllipticMatrix n r β := by
  let a := (r - Q.val.b) / 2
  let e := (r + Q.val.b) / 2
  obtain ⟨ha, he⟩ := matrix_of_orientedForm_entries hD Q
  change 2 * a = r - Q.val.b at ha
  change 2 * e = r + Q.val.b at he
  refine ⟨!![a, -Q.val.c; Q.val.a, e], ?_, ?_, Q.val.a_pos, Q.val.level, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have hprod : 4 * (a * e) = r ^ 2 - Q.val.b ^ 2 := by
      calc
        _ = (2 * a) * (2 * e) := by ring
        _ = _ := by rw [ha, he]; ring
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination hprod - Q.val.disc + hD
  · change a + e = r
    omega
  · change ((e - a : ℤ) : ZMod 12) = β
    have hb : e - a = Q.val.b := by omega
    rw [hb]
    exact Q.property

/-- The elliptic matrices and oriented forms correspond bijectively before
passing to conjugacy classes. -/
def levelSixEllipticMatrixEquiv {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) :
    LevelSixEllipticMatrix n r β ≃ LevelSixOrientedCMForm d β where
  toFun := LevelSixEllipticMatrix.toOrientedForm hD
  invFun := LevelSixEllipticMatrix.ofOrientedForm hD
  left_inv M := by
    have ht := M.trace
    have h₁ : (r - (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 0 0 := by omega
    have h₂ : (r + (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 1 1 := by omega
    apply LevelSixEllipticMatrix.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LevelSixEllipticMatrix.ofOrientedForm, LevelSixEllipticMatrix.toOrientedForm, h₁, h₂]
  right_inv Q := by
    obtain ⟨ha, he⟩ := matrix_of_orientedForm_entries hD Q
    apply Subtype.ext
    apply LevelSixCMForm.ext
    · rfl
    · change (r + Q.val.b) / 2 - (r - Q.val.b) / 2 = Q.val.b
      omega
    · exact neg_neg _

/-- The real matrix acting on the upper half-plane by the original Möbius transformation. -/
noncomputable def LevelSixEllipticMatrix.realMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LevelSixEllipticMatrix n r β) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')

private theorem LevelSixEllipticMatrix.realMatrix_det_pos {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LevelSixEllipticMatrix n r β) :
    0 < (M.realMatrix hn).det.val := by
  change 0 < ((Int.castRingHom ℝ).mapMatrix M.matrix).det
  rw [← RingHom.map_det, M.determinant]
  change 0 < (((n : ℤ) : ℝ))
  exact_mod_cast hn

/-- The elliptic matrix fixes precisely the upper-half-plane point of its
positive definite quadratic form. -/
theorem LevelSixEllipticMatrix.realMatrix_smul_eq_self_iff {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (hn : 0 < n)
    (M : LevelSixEllipticMatrix n r β) (z : ℍ) :
    M.realMatrix hn • z = z ↔ z = (M.toOrientedForm hD).val.point hd := by
  let Q : LevelSixCMForm d := (M.toOrientedForm hD).val
  rw [← UpperHalfPlane.coe_inj, coe_smul_of_det_pos (M.realMatrix_det_pos hn),
    div_eq_iff (UpperHalfPlane.denom_ne_zero _ _)]
  change ((M.matrix 0 0 : ℂ) * (z : ℂ) + (M.matrix 0 1 : ℂ) =
    (z : ℂ) * ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ))) ↔ z = Q.point hd
  constructor
  · intro hz
    rw [LevelSixCMForm.point_toPositiveCMForm]
    apply Q.toPositiveCMForm.eq_point_of_quadratic hd
    change (M.matrix 1 0 : ℂ) * (z : ℂ) ^ 2 +
      ((M.matrix 1 1 - M.matrix 0 0 : ℤ) : ℂ) * (z : ℂ) + ((-M.matrix 0 1 : ℤ) : ℂ) = 0
    push_cast
    linear_combination -hz
  · rintro rfl
    have hz := Q.point_quadratic hd
    change (M.matrix 1 0 : ℂ) * (Q.point hd : ℂ) ^ 2 +
      ((M.matrix 1 1 - M.matrix 0 0 : ℤ) : ℂ) * (Q.point hd : ℂ) +
      ((-M.matrix 0 1 : ℤ) : ℂ) = 0 at hz
    push_cast at hz
    linear_combination -hz

end NewmanParity
