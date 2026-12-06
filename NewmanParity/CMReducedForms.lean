import NewmanParity.CMFormIdealClasses

/-!
# Reduced forms and maximal-order ideal classes

We use the half-open convention `-a < b ≤ a` on the vertical sides
of the modular fundamental domain. The application below requires that
no reduced form for the discriminant is on the circular side `a = c`.
-/

open NumberField UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Half-open reduction by the inequalities on the integral coefficients. -/
def PositiveCMForm.IsReduced {D : ℕ} (Q : PositiveCMForm D) : Prop :=
  -Q.a < Q.b ∧ Q.b ≤ Q.a ∧ Q.a ≤ Q.c

private theorem PositiveCMForm.normSq_point {D : ℕ} (hd : 0 < D) (Q : PositiveCMForm D) :
    Complex.normSq (Q.point hd : ℂ) = (Q.c : ℝ) / Q.a := by
  have ha : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hdisc : (Q.b : ℝ) ^ 2 - 4 * Q.a * Q.c = -(D : ℝ) := by exact_mod_cast Q.disc
  change (Q.point hd).re * (Q.point hd).re + (Q.point hd).im * (Q.point hd).im = _
  rw [Q.point_re, Q.point_im, ← sq, ← sq, div_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  linarith

private theorem PositiveCMForm.coeff_le_of_point_mem_fd {D : ℕ}
    (hd : 0 < D) (Q : PositiveCMForm D) (hQ : Q.point hd ∈ ModularGroup.fd) :
    -Q.a ≤ Q.b ∧ Q.b ≤ Q.a ∧ Q.a ≤ Q.c := by
  have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hc : 1 ≤ Complex.normSq (Q.point hd : ℂ) := hQ.1
  have hb : |(Q.point hd).re| ≤ (1 : ℝ) / 2 := hQ.2
  rw [Q.normSq_point hd, le_div_iff₀ ha, one_mul] at hc
  rw [Q.point_re, abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two ha),
    div_le_iff₀ (mul_pos zero_lt_two ha)] at hb
  have hb' : |(Q.b : ℝ)| ≤ Q.a := by linarith
  have h : |Q.b| ≤ Q.a := by exact_mod_cast hb'
  exact ⟨(abs_le.mp h).1, (abs_le.mp h).2, by exact_mod_cast hc⟩

private theorem PositiveCMForm.exists_smul_isReduced {D : ℕ} (hd : 0 < D)
    (Q : PositiveCMForm D) : ∃ g : SL(2, ℤ), (Q.slTransform hd g).IsReduced := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd (Q.point hd)
  let R := Q.slTransform hd g
  have hR : R.point hd ∈ ModularGroup.fd := by simpa only [R, Q.point_slTransform] using hg
  obtain ⟨hb, hb', hc⟩ := R.coeff_le_of_point_mem_fd hd hR
  by_cases h : -R.a < R.b
  · exact ⟨g, h, hb', hc⟩
  have he : R.b = -R.a := by omega
  let S := R.slTransform hd ModularGroup.T⁻¹
  have haS : S.a = R.a := by
    simp [S, R.slTransform_a]
  have hbS : S.b = R.a := by
    simp [S, R.slTransform_b, he]
    ring
  have hcS : S.c = R.c := by
    have hdisc := S.disc
    rw [haS, hbS] at hdisc
    have hdiscR := R.disc
    rw [he, neg_sq] at hdiscR
    apply mul_left_cancel₀ (show 4 * R.a ≠ 0 by linarith [R.a_pos])
    linarith
  have hS : S.IsReduced := ⟨by rw [haS, hbS]; linarith [R.a_pos], by rw [haS, hbS],
    by rw [haS, hcS]; exact hc⟩
  have ht : S = Q.slTransform hd (ModularGroup.T⁻¹ * g) := by
    apply PositiveCMForm.point_injective hd
    simp only [S, R, PositiveCMForm.point_slTransform, mul_smul]
  exact ⟨_, ht ▸ hS⟩

/-- A reduced representative exists in every ideal class. -/
theorem surjective_reducedPositiveCMForm_idealClass (D : ℕ) (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    Function.Surjective (fun Q : {Q : PositiveCMForm D // Q.IsReduced} ↦
      Q.val.idealClass hd hD hsq) := by
  intro A
  obtain ⟨Q, hQ⟩ := surjective_positiveCMForm_idealClass D hd hD hsq A
  obtain ⟨g, hg⟩ := Q.exists_smul_isReduced hd
  refine ⟨⟨Q.slTransform hd g, hg⟩, ?_⟩
  exact (((Q.idealClass_eq_iff _ hd hD hsq).mpr ⟨g, (Q.point_slTransform hd g).symm⟩).symm).trans hQ

private theorem one_le_sq_add_sq_sub_abs_mul_of_ne_zero {x y : ℤ} (hy : y ≠ 0) :
    1 ≤ x ^ 2 + y ^ 2 - |x * y| := by
  have hy' : 1 ≤ y ^ 2 := by have := sq_pos_of_ne_zero hy; omega
  by_cases hx : x = 0
  · simpa [hx] using hy'
  have hx' : 1 ≤ x ^ 2 := by have := sq_pos_of_ne_zero hx; omega
  rw [abs_mul, ← sq_abs x, ← sq_abs y] at *
  rcases le_total |x| |y| with h | h
  · nlinarith [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)]

private theorem PositiveCMForm.lt_eval_of_isReduced {D : ℕ} (Q : PositiveCMForm D)
    (hQ : Q.IsReduced) (hstrict : Q.a < Q.c) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    Q.a < Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2 := by
  have hb : |Q.b| ≤ Q.a := abs_le.mpr ⟨hQ.1.le, hQ.2.1⟩
  have h1 := mul_le_mul_of_nonneg_right hb (abs_nonneg (x * y))
  rw [← abs_mul] at h1
  have h2 := neg_abs_le (Q.b * (x * y))
  have h3 := mul_le_mul_of_nonneg_left (one_le_sq_add_sq_sub_abs_mul_of_ne_zero (x := x) hy)
    Q.a_pos.le
  have h4 := mul_pos (sub_pos.mpr hstrict) (sq_pos_of_ne_zero hy)
  nlinarith

private theorem PositiveCMForm.le_slTransform_a_of_isReduced {D : ℕ} (hd : 0 < D)
    (Q : PositiveCMForm D) (hQ : Q.IsReduced) (hstrict : Q.a < Q.c) (g : SL(2, ℤ)) :
    Q.a ≤ (Q.slTransform hd g).a := by
  by_cases h : g 1 0 = 0
  · have hdg : g 0 0 * g 1 1 = 1 := by
      simpa only [Matrix.det_fin_two, h, mul_zero, sub_zero] using g.property
    have hv : g 1 1 ≠ 0 := by intro hv; simp [hv] at hdg
    have hh : 1 ≤ (g 1 1) ^ 2 := by have := sq_pos_of_ne_zero hv; omega
    simp only [Q.slTransform_a, h, neg_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    simpa using mul_le_mul_of_nonneg_left hh Q.a_pos.le
  · have hh := Q.lt_eval_of_isReduced hQ hstrict (g 1 1) (neg_ne_zero.mpr h)
    exact le_of_lt (by simpa only [Q.slTransform_a, neg_sq] using hh)

/-- Two half-open reduced forms with `a < c` are in the same ideal class
only when all their coefficients agree. -/
theorem PositiveCMForm.eq_of_isReduced_of_idealClass_eq {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) {Q R : PositiveCMForm D}
    (hQ : Q.IsReduced) (hR : R.IsReduced) (hQc : Q.a < Q.c) (hRc : R.a < R.c)
    (he : Q.idealClass hd hD hsq = R.idealClass hd hD hsq) : Q = R := by
  obtain ⟨g, hg⟩ := (Q.idealClass_eq_iff R hd hD hsq).mp he
  have hQR : Q.slTransform hd g = R := PositiveCMForm.point_injective hd
    ((Q.point_slTransform hd g).trans hg)
  have hRQ : R.slTransform hd g⁻¹ = Q := by
    apply PositiveCMForm.point_injective hd
    rw [PositiveCMForm.point_slTransform, ← hg, inv_smul_smul]
  have ha : Q.a = R.a := le_antisymm (hQR ▸ Q.le_slTransform_a_of_isReduced hd hQ hQc g)
    (hRQ ▸ R.le_slTransform_a_of_isReduced hd hR hRc g⁻¹)
  have hzero : g 1 0 = 0 := by
    by_contra hg0
    have hh := Q.lt_eval_of_isReduced hQ hQc (g 1 1) (neg_ne_zero.mpr hg0)
    rw [neg_sq, ← Q.slTransform_a hd, hQR, ha] at hh
    exact (lt_irrefl _) hh
  have hdet : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hzero, mul_zero, sub_zero] using g.property
  have hb : R.b = Q.b - 2 * Q.a * (g 1 1 * g 0 1) := by
    rw [← hQR, Q.slTransform_b, hzero, mul_zero, add_zero, hdet, mul_one, mul_zero, zero_mul,
      sub_zero]
    ring
  have habs : -(2 * Q.a) < R.b - Q.b ∧ R.b - Q.b < 2 * Q.a := by
    obtain ⟨h1, h2, _⟩ := hQ
    obtain ⟨h3, h4, _⟩ := hR
    omega
  have hk : g 1 1 * g 0 1 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hn | hn
    · have hle : g 1 1 * g 0 1 ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ 2 * Q.a by linarith [Q.a_pos]) (sub_nonneg.mpr hle), habs.2]
    · have hle : 1 ≤ g 1 1 * g 0 1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ 2 * Q.a by linarith [Q.a_pos]) (sub_nonneg.mpr hle), habs.1]
  rw [hk, mul_zero, sub_zero] at hb
  have hc : Q.c = R.c := by
    have hdisc := Q.disc.trans R.disc.symm
    rw [← ha, hb, sub_right_inj] at hdisc
    exact mul_left_cancel₀ (show 4 * Q.a ≠ 0 by linarith [Q.a_pos]) hdisc
  exact PositiveCMForm.ext ha hb.symm hc

/-- A reduced form satisfies the standard discriminant bound on `a`. -/
theorem PositiveCMForm.three_mul_a_sq_le {D : ℕ} (Q : PositiveCMForm D)
    (hQ : Q.IsReduced) : 3 * Q.a ^ 2 ≤ D := by
  have hb : |Q.b| ≤ Q.a := abs_le.mpr ⟨hQ.1.le, hQ.2.1⟩
  have hb' : Q.b ^ 2 ≤ Q.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos Q.a_pos])
  have hc := mul_le_mul_of_nonneg_left hQ.2.2 Q.a_pos.le
  nlinarith [Q.disc]

end NewmanParity
