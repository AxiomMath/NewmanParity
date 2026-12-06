module

public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic.Ring

/-!
# Integral positive definite CM forms

The upper-half-plane root and integral change of variables for quadratic forms
of a fixed negative discriminant. No primitivity condition is imposed.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- A positive definite integral binary form `a X² + b X Y + c Y²` of
negative discriminant `-d` with no primitivity condition. -/
@[ext] structure PositiveCMForm (d : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  a_pos : 0 < a
  disc : b ^ 2 - 4 * a * c = -(d : ℤ)

/-- The root of `a X² + b X + c` in the upper half-plane. -/
noncomputable def PositiveCMForm.point {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) : ℍ :=
  ⟨((-(Q.b : ℝ) / (2 * Q.a) : ℝ) : ℂ) +
    ((Real.sqrt d / (2 * Q.a) : ℝ) : ℂ) * Complex.I, by
    have hpos : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact div_pos (Real.sqrt_pos.mpr hd') (mul_pos zero_lt_two hpos)⟩

/-- The chosen CM point satisfies the quadratic equation of its form. -/
theorem PositiveCMForm.point_quadratic {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    let z : ℂ := Q.point hd
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 := by
  let z : ℂ := Q.point hd
  have hQ : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hs : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  have hx : 2 * (Q.a : ℂ) * z + (Q.b : ℂ) = ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
    dsimp only [z, point]
    push_cast
    field_simp [hQ]
    ring
  have hsq := congrArg (fun x : ℂ ↦ x ^ (2 : ℕ)) hx
  rw [mul_pow, hs, Complex.I_sq, mul_neg_one] at hsq
  have hdisc : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -(d : ℂ) := by
    exact_mod_cast Q.disc
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hQ)
  linear_combination hsq - hdisc

/-- For fixed negative discriminant the root determines the integral form. -/
theorem PositiveCMForm.point_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (PositiveCMForm.point hd) := by
  intro Q R he
  have hQ : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hR : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.a_pos.ne'
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hi := congrArg (fun z : ℍ ↦ (z : ℂ).im) he
  have hr := congrArg (fun z : ℍ ↦ (z : ℂ).re) he
  simp only [PositiveCMForm.point, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add] at hi
  simp only [PositiveCMForm.point, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero] at hr
  have ha : Q.a = R.a := by
    have hi' := (div_eq_div_iff (mul_ne_zero two_ne_zero hQ) (mul_ne_zero two_ne_zero hR)).mp hi
    exact_mod_cast (mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ hs hi')).symm
  have hb : Q.b = R.b := by
    rw [ha] at hr
    have hr' := (div_left_inj₀ (mul_ne_zero two_ne_zero hR)).mp hr
    exact_mod_cast neg_injective hr'
  have hc : Q.c = R.c := by
    have hdif := Q.disc.trans R.disc.symm
    rw [ha, hb, sub_right_inj, mul_right_inj' (mul_ne_zero (by decide : (4 : ℤ) ≠ 0)
      R.a_pos.ne')] at hdif
    exact hdif
  exact PositiveCMForm.ext ha hb hc

/-- The real part of the upper-half-plane root. -/
theorem PositiveCMForm.point_re {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    (Q.point hd).re = -(Q.b : ℝ) / (2 * Q.a) := by
  simp only [point, UpperHalfPlane.re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]

/-- The imaginary part of the upper-half-plane root. -/
theorem PositiveCMForm.point_im {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    (Q.point hd).im = Real.sqrt d / (2 * Q.a) := by
  simp only [point, UpperHalfPlane.im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add]

/-- A root of the quadratic in the upper half-plane is necessarily the chosen root. -/
theorem PositiveCMForm.eq_point_of_quadratic {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (z : ℍ) (hz : (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0) :
    z = Q.point hd := by
  have hQ : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hdisc : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -(d : ℂ) := by
    exact_mod_cast Q.disc
  have hs : (2 * (Q.a : ℂ) * z + Q.b) ^ 2 = -(d : ℂ) := by
    linear_combination 4 * (Q.a : ℂ) * hz + hdisc
  rw [show -(d : ℂ) = (((Real.sqrt d : ℝ) : ℂ) * Complex.I) ^ 2 by
    rw [mul_pow, Complex.I_sq, mul_neg_one]
    congr 1
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))).symm,
    sq_eq_sq_iff_eq_or_eq_neg] at hs
  have him (w : ℍ) : (2 * (Q.a : ℂ) * w + Q.b).im = 2 * (Q.a : ℝ) * w.im := by
    simp [Complex.mul_im, add_comm]
  have hpos : 0 < (Real.sqrt (d : ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hp : 2 * (Q.a : ℂ) * (Q.point hd : ℂ) + Q.b = ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
    have ha : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
    dsimp only [point]
    push_cast
    field_simp [ha]
    ring
  rcases hs with h | h
  · apply UpperHalfPlane.ext
    have ha : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha)
    linear_combination h - hp
  · have hn := congrArg Complex.im h
    rw [him] at hn
    simp only [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re] at hn
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hQ) z.im_pos]

/-- The quadratic evaluated at a nonzero integral pair is positive. -/
theorem PositiveCMForm.eval_pos {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have he : 4 * Q.a * (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) =
      (2 * Q.a * x + Q.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    linear_combination -y ^ 2 * Q.disc
  by_cases hy : y = 0
  · have hx := hxy.resolve_right (not_not_intro hy)
    simpa [hy] using mul_pos Q.a_pos (sq_pos_of_ne_zero hx)
  · have hp : 0 < 4 * Q.a * (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) := by
      rw [he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd' (sq_pos_of_ne_zero hy))
    exact pos_of_mul_pos_right hp (mul_nonneg (by norm_num) Q.a_pos.le)

private theorem det_sl₂ (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

/-- Transform the form by substitution of the inverse integral matrix. -/
def PositiveCMForm.slTransform {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : PositiveCMForm d where
  a := Q.a * (g 1 1) ^ 2 + Q.b * (g 1 1) * (-g 1 0) + Q.c * (g 1 0) ^ 2
  b := -(2 * Q.a * (g 1 1) * (g 0 1)) + Q.b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) -
    2 * Q.c * (g 1 0) * (g 0 0)
  c := Q.a * (g 0 1) ^ 2 + Q.b * (-g 0 1) * (g 0 0) + Q.c * (g 0 0) ^ 2
  a_pos := by
    have hn : g 1 1 ≠ 0 ∨ (-g 1 0 : ℤ) ≠ 0 := by
      by_contra! hn
      exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa [hn.1, neg_eq_zero.mp hn.2] using det_sl₂ g)
    simpa only [neg_sq] using Q.eval_pos hd hn
  disc := by
    calc
      _ = (Q.b ^ 2 - 4 * Q.a * Q.c) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by ring
      _ = _ := by rw [det_sl₂, one_pow, mul_one, Q.disc]

/-- The leading coefficient after inverse integral substitution. -/
theorem PositiveCMForm.slTransform_a {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).a =
      Q.a * (g 1 1) ^ 2 + Q.b * (g 1 1) * (-g 1 0) + Q.c * (g 1 0) ^ 2 := by
  unfold slTransform
  rfl

/-- The middle coefficient after inverse integral substitution. -/
theorem PositiveCMForm.slTransform_b {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).b =
      -(2 * Q.a * (g 1 1) * (g 0 1)) + Q.b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) -
        2 * Q.c * (g 1 0) * (g 0 0) := by
  unfold slTransform
  rfl

/-- Change of variables acts on the root by the corresponding Möbius map. -/
theorem PositiveCMForm.point_slTransform {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).point hd = g • Q.point hd := by
  symm
  apply (Q.slTransform hd g).eq_point_of_quadratic hd
  let z : ℂ := Q.point hd
  let x : ℂ := (g 0 0 : ℤ)
  let y : ℂ := (g 0 1 : ℤ)
  let u : ℂ := (g 1 0 : ℤ)
  let v : ℂ := (g 1 1 : ℤ)
  have he : (↑(g • Q.point hd) : ℂ) = (x * z + y) / (u * z + v) := by
    simpa [x, y, u, v, z] using coe_specialLinearGroup_apply g (Q.point hd)
  have hv : u * z + v ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) (Q.point hd)
  have hq : (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + Q.c = 0 := Q.point_quadratic hd
  rw [he]
  simp only [slTransform, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  change ((Q.a : ℂ) * v ^ 2 + Q.b * v * -u + Q.c * u ^ 2) * ((x * z + y) / (u * z + v)) ^ 2 +
    (-(2 * (Q.a : ℂ) * v * y) + Q.b * (x * v + y * u) - 2 * Q.c * u * x) *
      ((x * z + y) / (u * z + v)) + ((Q.a : ℂ) * y ^ 2 + Q.b * -y * x + Q.c * x ^ 2) = 0
  field_simp [hv]
  linear_combination (x * v - y * u) ^ 2 * hq

/-- Forms whose roots lie in the closed fundamental domain form a finite set. -/
theorem finite_reducedPositiveCMForms {d : ℕ} (hd : 0 < d) :
    Finite { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd } := by
  let M : ℤ := (d : ℤ) ^ 2 + d
  let S := Set.Icc (-M) M
  have : Finite S := (Set.finite_Icc _ _).to_subtype
  have bounds (Q : { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd }) :
      Q.val.a ∈ S ∧ Q.val.b ∈ S ∧ Q.val.c ∈ S := by
    obtain ⟨Q, hQ⟩ := Q
    dsimp only
    have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
    have ha1' : 1 ≤ Q.a := by have := Q.a_pos; omega
    have ha1 : (1 : ℝ) ≤ Q.a := by exact_mod_cast ha1'
    have hD := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hQ
    rw [Q.point_im, div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero (by positivity)),
      Real.sq_sqrt (Nat.cast_nonneg _)] at hD
    have haD : Q.a ≤ (d : ℤ) := by
      exact_mod_cast (show (Q.a : ℝ) ≤ d by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)])
    have hb : |Q.b| ≤ Q.a := by
      have hr : |(Q.point hd).re| ≤ (1 : ℝ) / 2 := hQ.2
      rw [Q.point_re, abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two ha),
        div_le_iff₀ (mul_pos zero_lt_two ha)] at hr
      exact_mod_cast (show |(Q.b : ℝ)| ≤ Q.a by linarith)
    have hc : 0 < Q.c := by simpa using Q.eval_pos hd (x := 0) (y := 1) (Or.inr one_ne_zero)
    have hbD := hb.trans haD
    have hMd : (d : ℤ) ≤ M := by dsimp [M]; nlinarith
    have hcM : Q.c ≤ M := by
      have hbsq : Q.b ^ 2 ≤ (d : ℤ) ^ 2 := by
        apply sq_le_sq.mpr
        simpa only [abs_of_nonneg (Nat.cast_nonneg d : (0 : ℤ) ≤ d)] using hbD
      have hacc : Q.c ≤ Q.a * Q.c := le_mul_of_one_le_left hc.le ha1'
      dsimp [M]
      linarith [Q.disc]
    have ha0 := Q.a_pos
    have hM : 0 ≤ M := (Nat.cast_nonneg d).trans hMd
    exact ⟨⟨by omega, haD.trans hMd⟩, ⟨by have := neg_abs_le Q.b; omega,
      (le_abs_self _).trans (hbD.trans hMd)⟩, ⟨by omega, hcM⟩⟩
  let f (Q : { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd }) : S × S × S :=
    (⟨Q.val.a, (bounds Q).1⟩, ⟨Q.val.b, (bounds Q).2.1⟩, ⟨Q.val.c, (bounds Q).2.2⟩)
  apply Finite.of_injective f
  intro Q R h
  apply Subtype.ext
  exact PositiveCMForm.ext (congrArg (fun x : S × S × S ↦ x.1.val) h)
    (congrArg (fun x : S × S × S ↦ x.2.1.val) h)
    (congrArg (fun x : S × S × S ↦ x.2.2.val) h)

/-- The integral modular transformations taking one upper-half-plane point to
another form a finite set, including at the elliptic points. -/
theorem finite_sl₂_smul_fiber (z w : ℍ) : Finite { g : SL(2, ℤ) // g • z = w } := by
  classical
  obtain ⟨h, hh⟩ := ModularGroup.exists_smul_mem_fd z
  let s : Finset SL(2, ℤ) :=
    let S := ModularGroup.S
    let T := ModularGroup.T
    {1, -1, T, -T, T⁻¹, -T⁻¹, S, -S, T * S, -(T * S), T⁻¹ * S * T⁻¹,
      -(T⁻¹ * S * T⁻¹), S * T⁻¹, -(S * T⁻¹), S * T, -(S * T), T * S * T,
      -(T * S * T), T⁻¹ * S, -(T⁻¹ * S)}
  have hs (g : SL(2, ℤ)) (hg : g • z = z) : h * g * h⁻¹ ∈ s := by
    have he : (h * g * h⁻¹) • (h • z) = h • z := by
      rw [mul_smul, inv_smul_smul, mul_smul, hg]
    have hk := ModularGroup.cases_of_mem_fd_smul_mem_fd hh (he ▸ hh)
    rcases hk with (h | h) | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ |
      ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ | ⟨h | h, _⟩ <;>
      simp only [s, Finset.mem_insert, Finset.mem_singleton, h, or_true, true_or]
  by_cases hzw : ∃ g : SL(2, ℤ), g • z = w
  · obtain ⟨g, hg⟩ := hzw
    let f (a : { b : SL(2, ℤ) // b • z = w }) : s :=
      ⟨h * (g⁻¹ * a.val) * h⁻¹, hs _ (by rw [mul_smul, a.property, ← hg, inv_smul_smul])⟩
    apply Finite.of_injective f
    intro a b e
    have he := congrArg Subtype.val e
    apply Subtype.ext
    exact mul_left_cancel (mul_left_cancel (mul_right_cancel he))
  · have : IsEmpty { g : SL(2, ℤ) // g • z = w } := ⟨fun a ↦ hzw ⟨a.val, a.property⟩⟩
    infer_instance

end NewmanParity
