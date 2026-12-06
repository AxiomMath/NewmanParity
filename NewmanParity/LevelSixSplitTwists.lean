module

public import NewmanParity.LevelSixTwistFixedForms
import all NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixOrientations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Primitive scales and effective degrees of split twists

Distinct discriminants can have the same actual CM point. At a point of
a primitive split form, an arbitrary fixed form is a positive integral
multiple of that primitive form. The Atkin–Lehner degree divides the
multiple, so the corresponding raw matrix can be divided by the degree
without losing the level condition. Its effective determinant is `n/e`,
not `en`. No such reduction is asserted at ramified points.
-/

public section

open Matrix UpperHalfPlane

namespace NewmanParity

/-- Two integral CM forms with the same root differ by positive integral
scaling when the source form is primitive. The other form need not be primitive. -/
theorem LevelSixCMForm.exists_integral_scale_of_point_eq {d D : ℕ}
    (hd : 0 < d) (hD : 0 < D) (Q : LevelSixCMForm d) (R : LevelSixCMForm D)
    (hprim : Int.gcd (Int.gcd Q.a Q.b : ℤ) Q.c = 1) (hpt : Q.point hd = R.point hD) :
    ∃ k : ℤ, 0 < k ∧ R.a = k * Q.a ∧ R.b = k * Q.b ∧ R.c = k * Q.c ∧
      (D : ℤ) = k ^ 2 * (d : ℤ) := by
  have hQ : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hR : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.a_pos.ne'
  have h := congrArg UpperHalfPlane.re hpt
  rw [LevelSixCMForm.point_toPositiveCMForm, LevelSixCMForm.point_toPositiveCMForm,
      PositiveCMForm.point_re, PositiveCMForm.point_re] at h
  change -(Q.b : ℝ) / (2 * (Q.a : ℝ)) = -(R.b : ℝ) / (2 * (R.a : ℝ)) at h
  have h₁ := (div_eq_div_iff (mul_ne_zero two_ne_zero hQ) (mul_ne_zero two_ne_zero hR)).mp h
  have hbR : (R.b : ℝ) * (Q.a : ℝ) = (Q.b : ℝ) * (R.a : ℝ) := by
    linear_combination (1 / 2 : ℝ) * h₁
  have hb : R.b * Q.a = Q.b * R.a := by exact_mod_cast hbR
  have hbC : (R.b : ℂ) * (Q.a : ℂ) = (Q.b : ℂ) * (R.a : ℂ) := by exact_mod_cast hb
  have hQq := Q.point_quadratic hd
  have hRq := R.point_quadratic hD
  rw [← hpt] at hRq
  have hcC : (R.c : ℂ) * (Q.a : ℂ) = (Q.c : ℂ) * (R.a : ℂ) := by
    linear_combination (Q.a : ℂ) * hRq - (R.a : ℂ) * hQq - (Q.point hd : ℂ) * hbC
  have hc : R.c * Q.a = Q.c * R.a := by exact_mod_cast hcC
  let g : ℤ := Int.gcd Q.a Q.b
  have hg₀ : (Int.gcd g Q.c : ℤ) = 1 := by exact_mod_cast hprim
  have hg₁ : g = Q.a * Int.gcdA Q.a Q.b + Q.b * Int.gcdB Q.a Q.b :=
    Int.gcd_eq_gcd_ab Q.a Q.b
  have hg₂ : (Int.gcd g Q.c : ℤ) = g * Int.gcdA g Q.c + Q.c * Int.gcdB g Q.c :=
    Int.gcd_eq_gcd_ab g Q.c
  let x := Int.gcdA Q.a Q.b * Int.gcdA g Q.c
  let y := Int.gcdB Q.a Q.b * Int.gcdA g Q.c
  let z := Int.gcdB g Q.c
  have hBez : Q.a * x + Q.b * y + Q.c * z = 1 := by
    dsimp only [x, y, z]
    linear_combination hg₀ - hg₂ - Int.gcdA g Q.c * hg₁
  let k := R.a * x + R.b * y + R.c * z
  have ha : R.a = k * Q.a := by
    dsimp only [k]
    linear_combination -R.a * hBez - y * hb - z * hc
  have hk : 0 < k := pos_of_mul_pos_left (ha ▸ R.a_pos) Q.a_pos.le
  have hbk : R.b = k * Q.b := by
    apply mul_right_cancel₀ Q.a_pos.ne'
    rw [hb, ha]
    ring
  have hck : R.c = k * Q.c := by
    apply mul_right_cancel₀ Q.a_pos.ne'
    rw [hc, ha]
    ring
  refine ⟨k, hk, ha, hbk, hck, ?_⟩
  have hdisc := R.disc
  rw [ha, hbk, hck] at hdisc
  linear_combination hdisc - k ^ 2 * Q.disc

/-- The middle coefficient of every split form is coprime to six. -/
theorem LevelSixCMForm.isCoprime_middle_six {d : ℕ} (Q : LevelSixCMForm d)
    (hd : d ≡ 23 [MOD 24]) : IsCoprime Q.b (6 : ℤ) := by
  have aux (x : ℤ) (hx : IsCoprime x (6 : ℤ)) (h : Q.orientation = (x : ZMod 12)) :
      IsCoprime Q.b (6 : ℤ) := by
    change (Q.b : ZMod 12) = (x : ZMod 12) at h
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
    obtain ⟨u, v, huv⟩ := hx
    refine ⟨u, v - 2 * k * u, ?_⟩
    linear_combination huv + u * hk
  rcases Q.orientation_cases hd with h | h | h | h
  · exact aux 1 ⟨1, 0, by decide⟩ (by exact h)
  · exact aux 5 ⟨-1, 1, by decide⟩ (by exact h)
  · exact aux 7 ⟨1, -1, by decide⟩ (by exact h)
  · exact aux 11 ⟨-1, 2, by decide⟩ (by exact h)

/-- For a split primitive base point, a twisted fixed matrix has determinant
`en` before removing its forced scalar factor `e`, and effective determinant
`n/e` after removing it. Its raw form may have additional content. -/
theorem LevelSixEllipticMatrix.split_twist_scale {n e d D : ℕ} {r : ℤ} {β : ZMod 12}
    (he : 0 < e) (he₆ : e ∣ 6) (hd : 0 < d) (hD : 0 < D) (hdS : d ≡ 23 [MOD 24])
    (hdisc : (D : ℤ) = 4 * (e * n : ℕ) - r ^ 2)
    (Q : LevelSixCMForm d) (E : LevelSixEllipticMatrix (e * n) r β)
    (hprim : Int.gcd (Int.gcd Q.a Q.b : ℤ) Q.c = 1)
    (hpt : Q.point hd = (E.toOrientedForm hdisc).val.point hD)
    (hdg : ∀ i : Fin 2, (e : ℤ) ∣ E.matrix i i) :
    ∃ k : ℤ, 0 < k ∧ (D : ℤ) = k ^ 2 * (d : ℤ) ∧ (e : ℤ) ∣ k ∧ e ∣ n ∧
      (e : ℤ) ∣ r ∧ (D : ℤ) = (e : ℤ) ^ 2 * (4 * (n / e : ℕ) - (r / e) ^ 2) ∧
      (∃ N : LevelSixDeterminantMatrix (n / e), E.matrix = (e : ℤ) • N.matrix) ∧
      (1 < e → 4 * ((n / e : ℕ) : ℤ) - (r / e) ^ 2 < 4 * (n : ℤ) - 1) := by
  let R := (E.toOrientedForm hdisc).val
  obtain ⟨k, hk, hka, hkb, hkc, hkd⟩ := Q.exists_integral_scale_of_point_eq hd hD R hprim hpt
  have hab : (e : ℤ) ∣ R.b := dvd_sub (hdg 1) (hdg 0)
  rw [hkb] at hab
  have hcop : IsCoprime (e : ℤ) Q.b := by
    obtain ⟨l, hl⟩ := Int.ofNat_dvd.mpr he₆
    change (6 : ℤ) = (e : ℤ) * l at hl
    obtain ⟨u, v, hv⟩ := (Q.isCoprime_middle_six hdS).symm
    rw [hl] at hv
    exact ⟨u * l, v, by linear_combination hv⟩
  have hek := hcop.dvd_of_dvd_mul_right hab
  have her : (e : ℤ) ∣ r := E.trace ▸ dvd_add (hdg 0) (hdg 1)
  have heZ : (e : ℤ) ≠ 0 := by exact_mod_cast he.ne'
  have hll : (e : ℤ) ∣ E.matrix 1 0 := by
    change (e : ℤ) ∣ R.a
    rw [hka]
    exact dvd_mul_of_dvd_left hek _
  have hur : (e : ℤ) ∣ E.matrix 0 1 := by
    apply dvd_neg.mp
    change (e : ℤ) ∣ R.c
    rw [hkc]
    exact dvd_mul_of_dvd_left hek _
  obtain ⟨a, ha⟩ := hdg 0
  obtain ⟨b, hb⟩ := hur
  obtain ⟨c, hc⟩ := hll
  obtain ⟨f, hf⟩ := hdg 1
  have hdet : (e : ℤ) * (a * f - b * c) = n := by
    have heq := E.determinant
    rw [Matrix.det_fin_two, ha, hb, hc, hf, Nat.cast_mul] at heq
    apply mul_left_cancel₀ heZ
    linear_combination heq
  have hen : e ∣ n := Int.ofNat_dvd.mp ⟨a * f - b * c, hdet.symm⟩
  refine ⟨k, hk, hkd, hek, hen, her, ?_, ?_, ?_⟩
  · have hen' : (e : ℤ) * (n / e : ℕ) = n := by
      exact_mod_cast (mul_comm e (n / e)).trans (Nat.div_mul_cancel hen)
    have her' : (e : ℤ) * (r / e) = r := Int.mul_ediv_cancel' her
    push_cast at hdisc
    calc
      (D : ℤ) = 4 * ((e : ℤ) * (n : ℤ)) - r ^ 2 := hdisc
      _ = (e : ℤ) ^ 2 * (4 * (n / e : ℕ) - (r / e) ^ 2) := by
        conv_lhs => rw [← hen', ← her']
        ring
  · have hc₆ : (6 : ℤ) ∣ c := by
      obtain ⟨v, hv⟩ := hek
      obtain ⟨l, hl⟩ := Q.level
      change E.matrix 1 0 = k * Q.a at hka
      rw [hv, hl, hc] at hka
      refine ⟨v * l, mul_left_cancel₀ heZ ?_⟩
      linear_combination hka
    have hdet' : a * f - b * c = (n / e : ℕ) := by
      apply mul_left_cancel₀ heZ
      rw [hdet]
      exact_mod_cast (Nat.div_mul_cancel hen).symm.trans (mul_comm (n / e) e)
    refine ⟨⟨!![a, b; c, f], by rwa [Matrix.det_fin_two_of], hc₆⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hf
  · intro he₁
    have hn : 0 < n := by
      by_contra! h
      have heq : n = 0 := by omega
      simp only [heq, mul_zero, Nat.cast_zero, zero_sub] at hdisc
      have hdZ : (0 : ℤ) < D := by exact_mod_cast hD
      nlinarith
    have hlt : ((n / e : ℕ) : ℤ) < n := by exact_mod_cast Nat.div_lt_self hn he₁
    nlinarith [sq_nonneg (r / (e : ℤ))]

end NewmanParity
