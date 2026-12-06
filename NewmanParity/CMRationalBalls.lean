module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Rat.Floor

/-! Exact rational disk arithmetic for certified numerical evaluation. -/

public section

namespace NewmanParity

/-- Rational complex numbers, represented by their rational Cartesian coordinates. -/
abbrev CMRationalComplex := QuadraticAlgebra ℚ (-1) 0

namespace CMRationalComplex

/-- The exact embedding of a rational complex number in `ℂ`. -/
@[expose] noncomputable def embed : CMRationalComplex →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp⟩

@[simp] theorem embed_eq (z : CMRationalComplex) :
    embed z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  rw [embed, QuadraticAlgebra.lift_apply_apply]
  simp [Algebra.smul_def]

/-- Cartesian `ℓ¹` size, computed exactly in `ℚ`. -/
@[expose] def size (z : CMRationalComplex) : ℚ := |z.re| + |z.im|

theorem norm_embed_le (z : CMRationalComplex) : ‖embed z‖ ≤ (z.size : ℝ) := by
  calc
    ‖embed z‖ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := by
      rw [embed_eq]
      exact norm_add_le _ _
    _ = (z.size : ℝ) := by simp [size, Complex.norm_mul, Complex.norm_ratCast]

@[simp] theorem cast_size_eq (z : CMRationalComplex) :
    (z.size : ℝ) = |(embed z).re| + |(embed z).im| := by
  simp [size, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem half_size_le_norm (z : CMRationalComplex) : (z.size : ℝ) / 2 ≤ ‖embed z‖ := by
  rw [cast_size_eq]
  linarith [Complex.abs_re_le_norm (embed z), Complex.abs_im_le_norm (embed z)]

/-- Conjugation divided by the sum of squares, with zero mapped to zero. -/
@[expose] def inv (z : CMRationalComplex) : CMRationalComplex :=
  let N := z.re ^ 2 + z.im ^ 2
  ⟨z.re / N, -z.im / N⟩

@[simp] theorem embed_re (z : CMRationalComplex) : (embed z).re = (z.re : ℝ) := by
  simp [Complex.add_re, Complex.mul_re]

@[simp] theorem embed_im (z : CMRationalComplex) : (embed z).im = (z.im : ℝ) := by
  simp [Complex.add_im, Complex.mul_im]

@[simp] theorem embed_inv (z : CMRationalComplex) : embed z.inv = (embed z)⁻¹ := by
  apply Complex.ext
  · rw [embed_re, Complex.inv_re, Complex.normSq_apply, embed_re, embed_im]
    change (↑(z.re / (z.re ^ 2 + z.im ^ 2)) : ℝ) = _
    push_cast
    rw [pow_two, pow_two, div_eq_mul_inv]
  · rw [embed_im, Complex.inv_im, Complex.normSq_apply, embed_re, embed_im]
    change (↑(-z.im / (z.re ^ 2 + z.im ^ 2)) : ℝ) = _
    push_cast
    rw [pow_two, pow_two, div_eq_mul_inv]

end CMRationalComplex

/-- A disk with rational center and radius. `Contains` ties it to an exact value. -/
structure CMRationalBall where
  center : CMRationalComplex
  radius : ℚ

namespace CMRationalBall

/-- The disk's analytic interpretation; a negative radius denotes an empty set. -/
@[expose] def Contains (A : CMRationalBall) (z : ℂ) : Prop :=
  ‖z - CMRationalComplex.embed A.center‖ ≤ (A.radius : ℝ)

/-- An exact rational point is enclosed with radius zero. -/
@[expose] def exact (z : CMRationalComplex) : CMRationalBall := ⟨z, 0⟩

@[simp] theorem exact_contains (z : CMRationalComplex) :
    (exact z).Contains (CMRationalComplex.embed z) := by simp [Contains, exact]

/-- Addition with the sum of the radii. -/
@[expose] def add (A B : CMRationalBall) : CMRationalBall :=
  ⟨A.center + B.center, A.radius + B.radius⟩

/-- Negation leaves the radius unchanged. -/
@[expose] def neg (A : CMRationalBall) : CMRationalBall := ⟨-A.center, A.radius⟩

/-- The product disk with a computable upper estimate for the norm of each center. -/
@[expose] def mul (A B : CMRationalBall) : CMRationalBall :=
  ⟨A.center * B.center,
    A.radius * (B.center.size + B.radius) + A.center.size * B.radius⟩

theorem Contains.radius_nonneg {A : CMRationalBall} {z : ℂ} (hz : A.Contains z) :
    (0 : ℝ) ≤ (A.radius : ℝ) := (norm_nonneg _).trans hz

theorem Contains.norm_le {A : CMRationalBall} {z : ℂ} (hz : A.Contains z) :
    ‖z‖ ≤ (A.center.size : ℝ) + (A.radius : ℝ) := by
  have h := norm_le_norm_sub_add z (CMRationalComplex.embed A.center)
  unfold Contains at hz
  linarith only [h, hz, CMRationalComplex.norm_embed_le A.center]

theorem Contains.add {A B : CMRationalBall} {z w : ℂ}
    (hz : A.Contains z) (hw : B.Contains w) : (A.add B).Contains (z + w) := by
  unfold Contains CMRationalBall.add
  change ‖z + w - CMRationalComplex.embed (A.center + B.center)‖ ≤
    (↑(A.radius + B.radius) : ℝ)
  simp only [map_add, Rat.cast_add]
  rw [show z + w - (CMRationalComplex.embed A.center + CMRationalComplex.embed B.center) =
    (z - CMRationalComplex.embed A.center) + (w - CMRationalComplex.embed B.center) by ring]
  exact norm_add_le_of_le hz hw

theorem Contains.neg {A : CMRationalBall} {z : ℂ} (hz : A.Contains z) :
    A.neg.Contains (-z) := by
  simpa only [Contains, CMRationalBall.neg, map_neg, neg_sub_neg, norm_sub_rev] using hz

theorem Contains.mul {A B : CMRationalBall} {z w : ℂ}
    (hz : A.Contains z) (hw : B.Contains w) : (A.mul B).Contains (z * w) := by
  unfold Contains CMRationalBall.mul
  change ‖z * w - CMRationalComplex.embed (A.center * B.center)‖ ≤
    (↑(A.radius * (B.center.size + B.radius) + A.center.size * B.radius) : ℝ)
  simp only [map_mul, Rat.cast_add, Rat.cast_mul]
  let a := CMRationalComplex.embed A.center
  let b := CMRationalComplex.embed B.center
  change ‖z * w - a * b‖ ≤ _
  rw [show z * w - a * b = (z - a) * w + a * (w - b) by ring]
  apply norm_add_le_of_le
  · rw [Complex.norm_mul]
    exact mul_le_mul hz hw.norm_le (norm_nonneg _ ) hz.radius_nonneg
  · rw [Complex.norm_mul]
    exact mul_le_mul (CMRationalComplex.norm_embed_le _) hw (norm_nonneg _)
      ((norm_nonneg _).trans (CMRationalComplex.norm_embed_le _))

/-- The computable lower estimate for the distance of the center from zero. -/
@[expose] def lower (A : CMRationalBall) : ℚ := A.center.size / 2

/-- The inverse disk, to be used only when `radius < lower`. -/
@[expose] def inv (A : CMRationalBall) : CMRationalBall :=
  ⟨A.center.inv, A.radius / (A.lower * (A.lower - A.radius))⟩

theorem Contains.inv {A : CMRationalBall} {z : ℂ}
    (hz : A.Contains z) (hA : A.radius < A.lower) : A.inv.Contains z⁻¹ := by
  let a := CMRationalComplex.embed A.center
  have hl : (A.lower : ℝ) ≤ ‖a‖ := by
    change (A.lower : ℝ) ≤ ‖CMRationalComplex.embed A.center‖
    simpa only [lower, Rat.cast_div, Rat.cast_ofNat] using
      CMRationalComplex.half_size_le_norm A.center
  have hh : (A.radius : ℝ) < (A.lower : ℝ) := by exact_mod_cast hA
  have hlow : (0 : ℝ) < (A.lower : ℝ) := hz.radius_nonneg.trans_lt hh
  have hA0 : 0 < ‖a‖ := hlow.trans_le hl
  have hZ : (A.lower : ℝ) - A.radius ≤ ‖z‖ := by
    have h := norm_le_norm_sub_add a z
    rw [norm_sub_rev] at h
    change ‖z - a‖ ≤ (A.radius : ℝ) at hz
    linarith only [h, hl, hz]
  have hZ0 : 0 < ‖z‖ := (sub_pos.mpr hh).trans_le hZ
  have ha0 := norm_pos_iff.mp hA0
  have hz0 := norm_pos_iff.mp hZ0
  unfold Contains CMRationalBall.inv
  change ‖z⁻¹ - CMRationalComplex.embed A.center.inv‖ ≤
    (↑(A.radius / (A.lower * (A.lower - A.radius))) : ℝ)
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, CMRationalComplex.embed_inv]
  change ‖z⁻¹ - a⁻¹‖ ≤ _
  rw [show z⁻¹ - a⁻¹ = (a - z) / (a * z) by field_simp,
    Complex.norm_div, Complex.norm_mul, norm_sub_rev]
  exact div_le_div₀ hz.radius_nonneg hz
    (mul_pos hlow (sub_pos.mpr hh))
    (mul_le_mul hl hZ (sub_nonneg.mpr hh.le) hA0.le)

/-- Embed a real rational number as a disk of radius zero. -/
@[expose] def ofRat (q : ℚ) : CMRationalBall := exact ⟨q, 0⟩

@[simp] theorem ofRat_contains (q : ℚ) : (ofRat q).Contains (q : ℂ) := by
  simpa only [ofRat, embed_eq_ofRat] using exact_contains (⟨q, 0⟩ : CMRationalComplex)
where
  embed_eq_ofRat : CMRationalComplex.embed (⟨q, 0⟩ : CMRationalComplex) = (q : ℂ) := by
    simp

/-- Subtraction with the sum of the radii. -/
@[expose] def sub (A B : CMRationalBall) : CMRationalBall := A.add B.neg

theorem Contains.sub {A B : CMRationalBall} {z w : ℂ}
    (hz : A.Contains z) (hw : B.Contains w) : (A.sub B).Contains (z - w) :=
  sub_eq_add_neg z w ▸ hz.add hw.neg

/-- Power by repeated disk multiplication. -/
@[expose] def pow (A : CMRationalBall) : ℕ → CMRationalBall
  | 0 => ofRat 1
  | k + 1 => (pow A k).mul A

theorem Contains.pow {A : CMRationalBall} {z : ℂ} (hz : A.Contains z) (k : ℕ) :
    (A.pow k).Contains (z ^ k) := by
  induction k with
  | zero => simpa only [CMRationalBall.pow, pow_zero, Rat.cast_one] using ofRat_contains 1
  | succ k ih => simpa only [CMRationalBall.pow, pow_succ] using ih.mul hz

/-- Increase the radius while keeping the center fixed. -/
@[expose] def widen (A : CMRationalBall) (r : ℚ) : CMRationalBall :=
  ⟨A.center, A.radius + r⟩

theorem Contains.widen {A : CMRationalBall} {z w : ℂ} (hz : A.Contains z) {r : ℚ}
    (h : ‖w - z‖ ≤ (r : ℝ)) : (A.widen r).Contains w := by
  rw [Contains, CMRationalBall.widen, Rat.cast_add]
  rw [show w - CMRationalComplex.embed A.center =
    (z - CMRationalComplex.embed A.center) + (w - z) by abel]
  exact norm_add_le_of_le hz h

end CMRationalBall
end NewmanParity
