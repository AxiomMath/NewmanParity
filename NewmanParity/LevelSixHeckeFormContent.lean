module

public import NewmanParity.LevelSixHeckePrimeFibers
import all NewmanParity.LevelSixHeckeForms
import all NewmanParity.LevelSixOrientations
import all NewmanParity.PositiveCMForms
import Mathlib.RingTheory.Int.Basic

/-!
# Content and normalization of the integral CM forms

Scaling by `s` identifies forms of discriminant `-d` with precisely those
forms of discriminant `-d s²` whose three coefficients are divisible by
`s`, provided `s` is coprime to six. The root does not move under scaling.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

namespace CMFormCoefficients

@[simp] theorem scale_discriminant (Q : CMFormCoefficients ℤ) (s : ℤ) :
    (Q.scale s).discriminant = s ^ 2 * Q.discriminant := by
  simp only [scale, discriminant]
  ring

/-- Multiplying all coefficients by a nonzero integer is injective. -/
theorem scale_injective {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun Q : CMFormCoefficients ℤ ↦ Q.scale s) := by
  intro Q R h
  exact CMFormCoefficients.ext
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.a h))
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.b h))
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.c h))

/-- Divide each coefficient by a common integral divisor. -/
@[expose] def divide (Q : CMFormCoefficients ℤ) (s : ℤ) : CMFormCoefficients ℤ :=
  ⟨Q.a / s, Q.b / s, Q.c / s⟩

@[simp] theorem divide_scale {s : ℤ} (hs : s ≠ 0) (Q : CMFormCoefficients ℤ) :
    (Q.scale s).divide s = Q := by
  ext <;> simp [divide, scale, Int.mul_ediv_cancel_left _ hs]

@[simp] theorem divide_scale_eq {Q : CMFormCoefficients ℤ} {s : ℤ} (h : Q.HasContent s) :
    (Q.divide s).scale s = Q := by
  exact CMFormCoefficients.ext (Int.mul_ediv_cancel' h.1)
    (Int.mul_ediv_cancel' h.2.1) (Int.mul_ediv_cancel' h.2.2)

/-- Substitution by an integral matrix preserves divisibility of every coefficient. -/
theorem HasContent.substitute {Q : CMFormCoefficients ℤ} {s : ℤ} (h : Q.HasContent s)
    (A : Matrix (Fin 2) (Fin 2) ℤ) : (Q.substitute A).HasContent s := by
  rw [← divide_scale_eq h, substitute_scale]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

/-- After multiplying a form by a nonzero scalar, content gains that factor. -/
@[simp] theorem hasContent_scale_mul_iff (Q : CMFormCoefficients ℤ) {s : ℤ} (h : s ≠ 0) (r : ℤ) :
    (Q.scale s).HasContent (s * r) ↔ Q.HasContent r := by
  simp only [HasContent, scale, mul_dvd_mul_iff_left h]

end CMFormCoefficients

@[simp] theorem PositiveCMForm.discriminant_coefficients {d : ℕ} (Q : PositiveCMForm d) :
    Q.coefficients.discriminant = -(d : ℤ) := Q.disc

/-- The three coefficients determine a level-six form of a fixed discriminant. -/
theorem LevelSixCMForm.coefficients_injective {d : ℕ} :
    Function.Injective (fun Q : LevelSixCMForm d ↦ Q.toPositiveCMForm.coefficients) := by
  intro Q R h
  exact LevelSixCMForm.ext (congrArg CMFormCoefficients.a h)
    (congrArg CMFormCoefficients.b h) (congrArg CMFormCoefficients.c h)

/-- Scale the actual integral CM form without taking its primitive part. -/
@[expose] def LevelSixCMForm.scaleContent {d s : ℕ} (hs : 0 < s) (Q : LevelSixCMForm d) :
    LevelSixCMForm (d * s ^ 2) := by
  let R := Q.toPositiveCMForm.coefficients.scale (s : ℤ)
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  refine ⟨⟨R.a, R.b, R.c, mul_pos hs' Q.a_pos, ?_⟩, ?_⟩
  · change R.discriminant = _
    rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients]
    push_cast
    ring
  · exact Q.level.mul_left _

@[simp] theorem LevelSixCMForm.coefficients_scaleContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.scale (s : ℤ) := rfl

/-- Division is permitted only when all three coefficients are divisible.
Coprimality with six preserves the level condition after division. -/
def LevelSixCMForm.factorContent {d s : ℕ} (hs : 0 < s) (hcop : s.Coprime 6)
    (Q : LevelSixCMForm (d * s ^ 2)) (h : Q.toPositiveCMForm.coefficients.HasContent s) :
    LevelSixCMForm d := by
  let R := Q.toPositiveCMForm.coefficients.divide (s : ℤ)
  have hf : R.scale (s : ℤ) = Q.toPositiveCMForm.coefficients :=
    CMFormCoefficients.divide_scale_eq h
  have ha : (s : ℤ) * R.a = Q.a := congrArg CMFormCoefficients.a hf
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  refine ⟨⟨R.a, R.b, R.c, pos_of_mul_pos_right (ha.symm ▸ Q.a_pos) hs'.le, ?_⟩, ?_⟩
  · change R.discriminant = _
    have hh := congrArg CMFormCoefficients.discriminant hf
    rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hs'.ne')
    rw [hh]
    push_cast
    ring
  · have hcop' : IsCoprime (6 : ℤ) (s : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using hcop.symm
    exact hcop'.dvd_of_dvd_mul_left (ha.symm ▸ Q.level)

@[simp] theorem LevelSixCMForm.scaleContent_factorContent {d s : ℕ} (hs : 0 < s)
    (hcop : s.Coprime 6) (Q : LevelSixCMForm (d * s ^ 2))
    (h : Q.toPositiveCMForm.coefficients.HasContent s) :
    (Q.factorContent hs hcop h).scaleContent hs = Q := by
  apply LevelSixCMForm.coefficients_injective
  dsimp only
  rw [LevelSixCMForm.coefficients_scaleContent]
  unfold LevelSixCMForm.factorContent
  exact CMFormCoefficients.divide_scale_eq h

@[simp] theorem LevelSixCMForm.scaleContent_hasContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).toPositiveCMForm.coefficients.HasContent s := by
  rw [LevelSixCMForm.coefficients_scaleContent]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

/-- The inverse map really cancels integral scaling. -/
theorem LevelSixCMForm.scaleContent_injective {d s : ℕ} (hs : 0 < s) :
    Function.Injective (LevelSixCMForm.scaleContent (d := d) hs) := by
  intro Q R h
  apply LevelSixCMForm.coefficients_injective
  apply CMFormCoefficients.scale_injective (s := (s : ℤ)) (by exact_mod_cast hs.ne')
  have hh := congrArg (fun Q : LevelSixCMForm (d * s ^ 2) ↦ Q.toPositiveCMForm.coefficients) h
  rwa [LevelSixCMForm.coefficients_scaleContent, LevelSixCMForm.coefficients_scaleContent] at hh

@[simp] theorem LevelSixCMForm.point_scaleContent {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (Q : LevelSixCMForm d) :
    (Q.scaleContent hs).point (Nat.mul_pos hd (pow_pos hs 2)) = Q.point hd := by
  symm
  rw [LevelSixCMForm.point_toPositiveCMForm hd Q] at *
  rw [LevelSixCMForm.point_toPositiveCMForm _ (Q.scaleContent hs)]
  apply (Q.scaleContent hs).toPositiveCMForm.eq_point_of_quadratic
  change ((s : ℤ) * Q.a : ℤ) * ((↑(Q.toPositiveCMForm.point hd)) : ℂ) ^ 2 +
    ((s : ℤ) * Q.b : ℤ) * ((↑(Q.toPositiveCMForm.point hd)) : ℂ) + ((s : ℤ) * Q.c : ℤ) = 0
  push_cast
  linear_combination (s : ℂ) * Q.toPositiveCMForm.point_quadratic hd

@[simp] theorem LevelSixCMForm.orientation_scaleContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).orientation = (s : ZMod 12) * Q.orientation := by
  change (((s : ℤ) * Q.b : ℤ) : ZMod 12) = (s : ZMod 12) * (Q.b : ZMod 12)
  push_cast
  rfl

/-- Dividing out genuine integral content does not change the CM point. -/
theorem LevelSixCMForm.point_factorContent {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hcop : s.Coprime 6) (Q : LevelSixCMForm (d * s ^ 2))
    (h : Q.toPositiveCMForm.coefficients.HasContent s) :
    (Q.factorContent hs hcop h).point hd = Q.point (Nat.mul_pos hd (pow_pos hs 2)) := by
  rw [← LevelSixCMForm.point_scaleContent hd hs (Q.factorContent hs hcop h),
    LevelSixCMForm.scaleContent_factorContent]

/-- The ordinary change of variables is adjugate substitution on coefficients. -/
theorem LevelSixCMForm.coefficients_gammaTransform {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (γ : CongruenceSubgroup.Gamma0 6) :
    (Q.gammaTransform hd γ).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.substitute (γ.val : Matrix (Fin 2) (Fin 2) ℤ).adjugate := by
  ext <;> simp only [LevelSixCMForm.gammaTransform, PositiveCMForm.coefficients,
    PositiveCMForm.slTransform, Matrix.adjugate_fin_two, CMFormCoefficients.substitute,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] <;> ring

/-- Common integral divisors are invariant under the ordinary group. -/
theorem LevelSixCMForm.hasContent_gammaTransform_iff {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (γ : CongruenceSubgroup.Gamma0 6) (s : ℤ) :
    (Q.gammaTransform hd γ).toPositiveCMForm.coefficients.HasContent s ↔
      Q.toPositiveCMForm.coefficients.HasContent s := by
  constructor
  · intro he
    have hh := he.substitute (γ.val : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Q.coefficients_gammaTransform, CMFormCoefficients.substitute_mul, Matrix.adjugate_mul,
      γ.val.det_coe, CMFormCoefficients.substitute_smul_one, one_pow] at hh
    convert hh using 1
    ext <;> simp [CMFormCoefficients.scale]
  · intro he
    rw [Q.coefficients_gammaTransform]
    exact he.substitute _

end NewmanParity
