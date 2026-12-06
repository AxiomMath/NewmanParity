import NewmanParity.CMEndomorphismCommutative

/-!
# The coordinate of iterated doubling in characteristic two

For `y²+a*x*y+y=x³` the doubling map has x-coordinate
`(x⁴+a*x²)/(a*x+1)²`. Iterating this expression gives coprime polynomials of
strictly unequal degree without using division-polynomial identities at
arbitrary integers. The denominator detects precisely the points killed by
that power of two.
-/

open WeierstrassCurve Polynomial

namespace NewmanParity

private theorem charTwo_parameter_ne_root {k : Type*} [Field k] [CharP k 2]
    (a : k) [(twoReductionModel a).IsElliptic] : a ^ 3 + 1 ≠ 0 := by
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hΔ : (twoReductionModel a).Δ = a ^ 3 + 1 := by
    rw [twoReductionModel_Δ]
    linear_combination -14 * htwo
  rw [← hΔ]
  exact isUnit_iff_ne_zero.mp (twoReductionModel a).isUnit_Δ

private theorem charTwo_double_eq_zero_iff {k : Type*} [Field k] [DecidableEq k] [CharP k 2]
    (a : k) {x y : k} (h : (twoReductionModel a).toAffine.Nonsingular x y) :
    (2 : ℕ) • (Affine.Point.some x y h : (twoReductionModel a).toAffine.Point) = 0 ↔
      a * x + 1 = 0 := by
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [true_and, Affine.negY, twoReductionModel, toAffine]
  constructor <;> intro H
  · linear_combination H - y * htwo
  · linear_combination H + y * htwo

/-- The affine `x`-coordinate of doubling on a characteristic-two good model,
when the doubled point is not the identity. -/
theorem twoReductionModel_two_nsmul_x {k : Type*} [Field k] [DecidableEq k] [CharP k 2]
    (a : k) {x y : k} (h : (twoReductionModel a).toAffine.Nonsingular x y)
    (hx : a * x + 1 ≠ 0) :
    ∃ (t : k) (ht : (twoReductionModel a).toAffine.Nonsingular
      ((x ^ 4 + a * x ^ 2) / (a * x + 1) ^ 2) t),
      (2 : ℕ) • (Affine.Point.some x y h : (twoReductionModel a).toAffine.Point) =
        .some _ t ht := by
  let V := (twoReductionModel a).toAffine
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hX : y - V.negY x y = a * x + 1 := by
    simp only [V, Affine.negY, twoReductionModel]
    linear_combination y * htwo
  have hy : y ≠ V.negY x y := fun he ↦ hx (hX ▸ sub_eq_zero.mpr he)
  have hnot : ¬(x = x ∧ y = V.negY x y) := fun s ↦ hy s.2
  let s := V.slope x x y y
  have hs : s = (x ^ 2 - a * y) / (a * x + 1) := by
    change V.slope x x y y = _
    rw [Affine.slope_of_Y_ne rfl hy, hX]
    congr 1
    simp only [V, twoReductionModel, mul_zero, zero_mul, add_zero]
    linear_combination x ^ 2 * htwo
  have hcoord : V.addX x x s = (x ^ 4 + a * x ^ 2) / (a * x + 1) ^ 2 := by
    have heq := h.1
    simp only [Affine.equation_iff, twoReductionModel, toAffine, zero_mul, add_zero] at heq
    rw [Affine.addX, hs]
    simp only [V, twoReductionModel, sub_zero]
    generalize hden : a * x + 1 = z at hx ⊢
    have hmul : a * ((x ^ 2 - a * y) / z) = a * (x ^ 2 - a * y) * z / z ^ 2 := by
      field_simp [hx]
    have hxx : x + x = 0 := by linear_combination x * htwo
    rw [div_pow, hmul, ← sub_add_eq_sub_sub, hxx, sub_zero, ← add_div]
    congr 1
    rw [← hden]
    linear_combination a ^ 2 * heq +
      (a ^ 2 * x ^ 3 - a ^ 2 * y * (a * x + 1) - a * x ^ 2 * y) * htwo
  refine ⟨V.addY x x y s, ?_, ?_⟩
  · exact hcoord ▸ Affine.nonsingular_add h h hnot
  · rw [two_nsmul, Affine.Point.add_some hnot]
    exact (Affine.Point.some.injEq ..).mpr ⟨hcoord, rfl⟩

/-- The integral recurrence for the numerator and denominator of the `x`
coordinate of multiplication by `2^n` on `twoReductionModel a`. -/
noncomputable def twoPowerXPolys {k : Type*} [Field k] (a : k) : ℕ → k[X] × k[X]
  | 0 => (X, 1)
  | n + 1 =>
    let (p, q) := twoPowerXPolys a n
    (p ^ 4 + C a * p ^ 2 * q ^ 2, q ^ 2 * (C a * p + q) ^ 2)

private theorem twoPowerXPolys_at_zero {k : Type*} [Field k] (a : k) (n : ℕ) :
    ((twoPowerXPolys a n).1.eval 0 = 0) ∧ ((twoPowerXPolys a n).2.eval 0 = 1) := by
  induction n with
  | zero => simp [twoPowerXPolys]
  | succ n ih =>
    rcases ih with ⟨hp, hq⟩
    simp [twoPowerXPolys, hp, hq]

theorem twoPowerXPolys_den_ne_zero {k : Type*} [Field k] (a : k) (n : ℕ) :
    (twoPowerXPolys a n).2 ≠ 0 := by
  intro h
  simpa [h] using (twoPowerXPolys_at_zero a n).2

set_option maxHeartbeats 1200000 in
-- Elaborating the degree inequalities involves unfolding the recursive pair.
/-- The numerator has degree `4^n`, strictly larger than the denominator's degree. -/
theorem twoPowerXPolys_degrees {k : Type*} [Field k] (a : k) (n : ℕ) :
    (twoPowerXPolys a n).1.natDegree = 4 ^ n ∧
      (twoPowerXPolys a n).2.natDegree < 4 ^ n := by
  induction n with
  | zero => simp [twoPowerXPolys]
  | succ n ih =>
    let p := (twoPowerXPolys a n).1
    let q := (twoPowerXPolys a n).2
    obtain ⟨hp, hq⟩ := ih
    change p.natDegree = _ at hp
    change q.natDegree < _ at hq
    have hdegP : (p ^ 4).natDegree = 4 ^ (n + 1) := by rw [natDegree_pow, hp, pow_succ, mul_comm]
    have hdegX : (C a * p ^ 2 * q ^ 2).natDegree < (p ^ 4).natDegree := by
      have h₀ : (C a * p ^ 2 * q ^ 2).natDegree ≤
          (C a * p ^ 2).natDegree + (q ^ 2).natDegree := natDegree_mul_le
      have h₁ : (C a * p ^ 2).natDegree ≤ (p ^ 2).natDegree := natDegree_C_mul_le a _
      rw [natDegree_pow, hp] at h₁
      rw [natDegree_pow] at h₀
      rw [hdegP, pow_succ (4 : ℕ) n]
      omega
    change (p ^ 4 + C a * p ^ 2 * q ^ 2).natDegree = _ ∧
      (q ^ 2 * (C a * p + q) ^ 2).natDegree < _
    refine ⟨(natDegree_add_eq_left_of_natDegree_lt hdegX).trans hdegP, ?_⟩
    have hd : (C a * p + q).natDegree ≤ 4 ^ n :=
      (natDegree_add_le (C a * p) q).trans
        (max_le (by simpa only [hp] using natDegree_C_mul_le a p) hq.le)
    have h₀ : (q ^ 2 * (C a * p + q) ^ 2).natDegree ≤
        (q ^ 2).natDegree + ((C a * p + q) ^ 2).natDegree := natDegree_mul_le
    rw [natDegree_pow, natDegree_pow] at h₀
    rw [pow_succ (4 : ℕ) n]
    omega

/-- The numerator and denominator have no common zero on the good model. -/
theorem twoPowerXPolys_coprime {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k]
    (a : k) [(twoReductionModel a).IsElliptic] (n : ℕ) :
    IsCoprime (twoPowerXPolys a n).1 (twoPowerXPolys a n).2 := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k]
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  intro x
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id]
  induction n with
  | zero => simp [twoPowerXPolys]
  | succ n ih =>
    let p := (twoPowerXPolys a n).1.eval x
    let q := (twoPowerXPolys a n).2.eval x
    simp only [twoPowerXPolys, eval_add, eval_pow, eval_mul, eval_C]
    change p ^ 4 + a * p ^ 2 * q ^ 2 ≠ 0 ∨ q ^ 2 * (a * p + q) ^ 2 ≠ 0
    by_cases hq : q = 0
    · left
      rcases ih with hp | hq'
      · simpa [hq, p] using pow_ne_zero 4 hp
      · exact False.elim (hq' hq)
    by_cases he : a * p + q = 0
    · left
      have hpe : p ≠ 0 := fun hp ↦ hq (by simpa [hp] using he)
      rw [eq_neg_of_add_eq_zero_right he]
      convert mul_ne_zero (pow_ne_zero 4 hpe) (charTwo_parameter_ne_root a) using 1; ring
    · exact Or.inr (mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 he))

/-- The denominator is zero exactly at the affine points killed by `[2^n]`;
otherwise the polynomials compute the actual doubled x-coordinate. -/
theorem twoPowerXPolys_apply {k : Type*} [Field k] [DecidableEq k] [CharP k 2]
    (a : k) (n : ℕ) {x y : k} (h : (twoReductionModel a).toAffine.Nonsingular x y) :
    let p := (twoPowerXPolys a n).1.eval x
    let q := (twoPowerXPolys a n).2.eval x
    let T := (2 ^ n : ℕ) • (Affine.Point.some x y h : (twoReductionModel a).toAffine.Point)
    (q = 0 ∧ T = 0) ∨ (q ≠ 0 ∧ ∃ t ht, T = Affine.Point.some (p / q) t ht) := by
  dsimp only
  induction n with
  | zero => exact Or.inr ⟨by simp [twoPowerXPolys], y, by simpa [twoPowerXPolys] using h,
      by simp [twoPowerXPolys, pow_zero]⟩
  | succ n ih =>
    let p := (twoPowerXPolys a n).1.eval x
    let q := (twoPowerXPolys a n).2.eval x
    let T := (2 ^ n : ℕ) • (Affine.Point.some x y h : (twoReductionModel a).toAffine.Point)
    let U := p ^ 4 + a * p ^ 2 * q ^ 2
    let V := q ^ 2 * (a * p + q) ^ 2
    have hp : (twoPowerXPolys a (n + 1)).1.eval x = U := by
      simp only [twoPowerXPolys, eval_add, eval_pow, eval_mul, eval_C, U, p, q]
    have hq : (twoPowerXPolys a (n + 1)).2.eval x = V := by
      simp only [twoPowerXPolys, eval_add, eval_pow, eval_mul, eval_C, V, p, q]
    rw [hp, hq, pow_succ' (2 : ℕ) n, mul_smul]
    change (V = 0 ∧ (2 : ℕ) • T = 0) ∨
      (V ≠ 0 ∧ ∃ t ht, (2 : ℕ) • T = Affine.Point.some (U / V) t ht)
    change (q = 0 ∧ T = 0) ∨ (q ≠ 0 ∧ ∃ t ht, T = Affine.Point.some (p / q) t ht) at ih
    rcases ih with ⟨h0, hT⟩ | ⟨h0, t, ht, hT⟩
    · exact Or.inl ⟨by simp [V, h0], by rw [hT, nsmul_zero]⟩
    have he : a * (p / q) + 1 = (a * p + q) / q := by field_simp [h0]
    by_cases hz : a * p + q = 0
    · exact Or.inl ⟨by simp [V, hz], by
        rw [hT, charTwo_double_eq_zero_iff, he, hz, zero_div]⟩
    have hV : V ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hz)
    obtain ⟨r, hr, hh⟩ := twoReductionModel_two_nsmul_x a ht
      (by rw [he]; exact div_ne_zero hz h0)
    have hf : ((p / q) ^ 4 + a * (p / q) ^ 2) / (a * (p / q) + 1) ^ 2 = U / V := by
      rw [he]
      simp only [U, V]
      field_simp [h0, hz]
    refine Or.inr ⟨hV, r, hf ▸ hr, ?_⟩
    rw [hT, hh]
    exact (Affine.Point.some.injEq ..).mpr ⟨hf, rfl⟩

end NewmanParity
