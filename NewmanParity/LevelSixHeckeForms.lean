module

public import NewmanParity.LevelSixDeterminantCosets
public import NewmanParity.LevelSixOrientations
import all NewmanParity.LevelSixDeterminantCosets
import all NewmanParity.LevelSixOrientations
import Mathlib.Tactic.FinCases

/-!
# Integral substitution for the good-prime CM correspondence

An integral determinant `n` correspondence acts on forms by substitution of
its adjugate. The form remains integral, its discriminant is multiplied by
`n²`, and its upper-half-plane root moves by the actual Möbius action. No
primitive-part operation is used.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Coefficients of a homogeneous binary quadratic polynomial. -/
@[ext] structure CMFormCoefficients (R : Type*) where
  a : R
  b : R
  c : R

namespace CMFormCoefficients

variable {R : Type*} [CommRing R]

/-- Substitution of the two linear forms given by the rows of `A`. -/
@[expose] def substitute (Q : CMFormCoefficients R) (A : Matrix (Fin 2) (Fin 2) R) :
    CMFormCoefficients R :=
  ⟨Q.a * (A 0 0) ^ 2 + Q.b * A 0 0 * A 1 0 + Q.c * (A 1 0) ^ 2,
    2 * Q.a * A 0 0 * A 0 1 + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
      2 * Q.c * A 1 0 * A 1 1,
    Q.a * (A 0 1) ^ 2 + Q.b * A 0 1 * A 1 1 + Q.c * (A 1 1) ^ 2⟩

/-- Multiplication of all three coefficients by the same scalar. -/
@[expose] def scale (Q : CMFormCoefficients R) (s : R) : CMFormCoefficients R :=
  ⟨s * Q.a, s * Q.b, s * Q.c⟩

/-- The discriminant of the binary polynomial. -/
@[expose] def discriminant (Q : CMFormCoefficients R) : R := Q.b ^ 2 - 4 * Q.a * Q.c

@[simp] theorem substitute_mul (Q : CMFormCoefficients R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (Q.substitute A).substitute B = Q.substitute (A * B) := by
  ext <;> simp only [substitute, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem substitute_smul_one (Q : CMFormCoefficients R) (s : R) :
    Q.substitute (s • (1 : Matrix (Fin 2) (Fin 2) R)) = Q.scale (s ^ 2) := by
  ext <;> simp [substitute, scale, Matrix.smul_apply] <;> ring

@[simp] theorem discriminant_substitute (Q : CMFormCoefficients R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (Q.substitute A).discriminant = Q.discriminant * A.det ^ 2 := by
  simp only [substitute, discriminant, Matrix.det_fin_two]
  ring

@[simp] theorem substitute_scale (Q : CMFormCoefficients R) (s : R)
    (A : Matrix (Fin 2) (Fin 2) R) : (Q.scale s).substitute A = (Q.substitute A).scale s := by
  ext <;> simp only [substitute, scale] <;> ring

end CMFormCoefficients

/-- Forget positivity and the specified discriminant, retaining all coefficients. -/
@[expose] def PositiveCMForm.coefficients {d : ℕ} (Q : PositiveCMForm d) :
    CMFormCoefficients ℤ := ⟨Q.a, Q.b, Q.c⟩

/-- The determinant representative giving the reverse projective transformation. -/
@[expose] def LevelSixDeterminantMatrix.adj {n : ℕ} (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n where
  matrix := M.matrix.adjugate
  determinant := by simpa using (Matrix.det_adjugate M.matrix).trans (by simp [M.determinant])
  level := by simpa [Matrix.adjugate_fin_two] using M.level

/-- The unscaled image form on the determinant correspondence. -/
@[expose] def LevelSixCMForm.detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) : LevelSixCMForm (d * n ^ 2) := by
  let R := Q.toPositiveCMForm.coefficients.substitute M.matrix.adjugate
  refine ⟨⟨R.a, R.b, R.c, ?_, ?_⟩, ?_⟩
  · have hcol : M.matrix 1 1 ≠ 0 ∨ -M.matrix 1 0 ≠ 0 := by
      by_contra! hnz
      have h := M.determinant
      rw [Matrix.det_fin_two, hnz.1, neg_eq_zero.mp hnz.2] at h
      simp only [mul_zero, sub_self] at h
      exact hn.ne' (by exact_mod_cast h.symm)
    simpa [R, CMFormCoefficients.substitute, PositiveCMForm.coefficients,
      Matrix.adjugate_fin_two] using Q.toPositiveCMForm.eval_pos hd hcol
  · change R.discriminant = -(↑(d * n ^ 2) : ℤ)
    have h := M.adj.determinant
    change M.matrix.adjugate.det = (n : ℤ) at h
    rw [CMFormCoefficients.discriminant_substitute, h]
    change (Q.b ^ 2 - 4 * Q.a * Q.c) * (n : ℤ) ^ 2 = -(↑(d * n ^ 2) : ℤ)
    rw [Q.disc, Nat.cast_mul, Nat.cast_pow, neg_mul]
  · change (6 : ℤ) ∣ R.a
    simp only [R, CMFormCoefficients.substitute, PositiveCMForm.coefficients,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', neg_sq]
    obtain ⟨l, hl⟩ := M.level
    obtain ⟨k, hk⟩ := Q.level
    refine ⟨k * (M.matrix 1 1) ^ 2 - Q.b * M.matrix 1 1 * l + 6 * Q.c * l ^ 2, ?_⟩
    rw [hl, hk]
    ring

/-- The image form is exactly the adjugate substitution on coefficients. -/
theorem LevelSixCMForm.detTransform_coefficients {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.substitute M.matrix.adjugate := rfl

/-- Reversing the correspondence multiplies all three original coefficients by `n²`. -/
theorem LevelSixCMForm.detTransform_substitute_matrix {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).toPositiveCMForm.coefficients.substitute M.matrix =
      Q.toPositiveCMForm.coefficients.scale ((n : ℤ) ^ 2) := by
  rw [Q.detTransform_coefficients, CMFormCoefficients.substitute_mul, Matrix.adjugate_mul,
    M.determinant, CMFormCoefficients.substitute_smul_one]

/-- The middle coefficient is multiplied by the determinant modulo twelve. -/
theorem LevelSixCMForm.orientation_detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).orientation = (n : ZMod 12) * Q.orientation := by
  have hb := congrArg CMFormCoefficients.b (Q.detTransform_coefficients hd hn M)
  change (Q.detTransform hd hn M).b = _ at hb
  obtain ⟨k, hk⟩ := Q.level
  obtain ⟨l, hl⟩ := M.level
  have hm : M.matrix 0 0 * M.matrix 1 1 + M.matrix 0 1 * M.matrix 1 0 =
      (n : ℤ) + 2 * M.matrix 0 1 * M.matrix 1 0 := by
    have h := M.determinant
    rw [Matrix.det_fin_two] at h
    linear_combination h
  change (((Q.detTransform hd hn M).b : ℤ) : ZMod 12) = ↑n * ↑Q.b
  rw [hb, ← Int.cast_natCast (R := ZMod 12) n, ← Int.cast_mul]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k * M.matrix 1 1 * M.matrix 0 1 - Q.b * M.matrix 0 1 * l +
    Q.c * l * M.matrix 0 0, ?_⟩
  simp only [CMFormCoefficients.substitute, PositiveCMForm.coefficients, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  rw [hl] at hm
  rw [hl, hk]
  linear_combination -Q.b * hm

/-- Integral adjugate substitution moves the CM root by the given Möbius map. -/
theorem LevelSixCMForm.point_detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).point (Nat.mul_pos hd (pow_pos hn 2)) =
      M.realMatrix hn • Q.point hd := by
  let R := Q.detTransform hd hn M
  symm
  rw [LevelSixCMForm.point_toPositiveCMForm _ R]
  apply R.toPositiveCMForm.eq_point_of_quadratic
  let z : ℂ := Q.point hd
  let x : ℂ := (M.matrix 0 0 : ℤ)
  let y : ℂ := (M.matrix 0 1 : ℤ)
  let u : ℂ := (M.matrix 1 0 : ℤ)
  let v : ℂ := (M.matrix 1 1 : ℤ)
  have he : (↑(M.realMatrix hn • Q.point hd) : ℂ) = (x * z + y) / (u * z + v) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos]
    · rfl
    · rw [M.realMatrix_det]
      exact_mod_cast hn
  have hv : u * z + v ≠ 0 := denom_ne_zero (M.realMatrix hn) (Q.point hd)
  have hq : (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + Q.c = 0 := Q.point_quadratic hd
  rw [he]
  have hR := Q.detTransform_coefficients hd hn M
  change R.toPositiveCMForm.coefficients = _ at hR
  have ha := congrArg CMFormCoefficients.a hR
  have hb := congrArg CMFormCoefficients.b hR
  have hc := congrArg CMFormCoefficients.c hR
  change R.a = _ at ha
  change R.b = _ at hb
  change R.c = _ at hc
  change (R.a : ℂ) * _ + (R.b : ℂ) * _ + (R.c : ℂ) = 0
  rw [ha, hb, hc]
  simp only [CMFormCoefficients.substitute, PositiveCMForm.coefficients, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Int.cast_add,
    Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  change ((Q.a : ℂ) * v ^ 2 + Q.b * v * -u + Q.c * (-u) ^ 2) * ((x * z + y) / (u * z + v)) ^ 2 +
    (2 * (Q.a : ℂ) * v * (-y) + Q.b * (v * x + (-y) * (-u)) + 2 * Q.c * (-u) * x) *
      ((x * z + y) / (u * z + v)) + ((Q.a : ℂ) * (-y) ^ 2 + Q.b * (-y) * x + Q.c * x ^ 2) = 0
  field_simp [hv]
  linear_combination (x * v - y * u) ^ 2 * hq

end NewmanParity
