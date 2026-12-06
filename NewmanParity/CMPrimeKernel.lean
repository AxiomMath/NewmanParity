module

public import NewmanParity.LevelSixCMDegeneracy
public import NewmanParity.CMSplitPrimeIdeals
import Mathlib.Tactic.FieldSimp

/-!
# Comparison of the cyclic periods with the selected ideal quotient

The complex lattice of the quotient by the selected cyclic subgroup is
`ℤτ + ℤ/n`. We identify this lattice with the image of the actual ideal
quotient by `(n, ω-m)`, using its two generators and the quadratic equation
of `τ`.
-/

public section

open NumberField UpperHalfPlane
open scoped nonZeroDivisors

namespace NewmanParity

/-- When the level divides `24`, the leading coefficient condition makes
the middle coefficient prime to the level. -/
theorem PositiveCMForm.isCoprime_level_middle {D : ℕ} (Q : PositiveCMForm D)
    (hD : D % 24 = 23) (n : ℕ) (hn24 : n ∣ 24) (hna : (n : ℤ) ∣ Q.a) :
    IsCoprime (n : ℤ) Q.b := by
  have h24 : (24 : ℤ) ∣ (D : ℤ) + 1 := ⟨D / 24 + 1, by
    have h : (D : ℤ) + 1 = (24 : ℤ) * (↑(D / 24) + 1) := by omega
    exact h⟩
  have hnD := (show (n : ℤ) ∣ 24 by exact_mod_cast hn24).trans h24
  have he : Q.b ^ 2 - 1 = 4 * Q.a * Q.c - ((D : ℤ) + 1) := by
    linarith [Q.disc]
  have hdiv : (n : ℤ) ∣ Q.b ^ 2 - 1 := by
    rw [he]
    exact dvd_sub ((hna.mul_left _).mul_right _) hnD
  obtain ⟨k, hk⟩ := hdiv
  exact ⟨-k, Q.b, by linear_combination hk⟩

private theorem period_omega_sub_mul_point {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D) :
    ((Q.a : ℂ) * (Q.point hd : ℂ)) * (Q.point hd : ℂ) =
      -(Q.b : ℂ) * (Q.point hd : ℂ) - (Q.c : ℂ) := by
  linear_combination Q.point_quadratic hd

private theorem period_coefficient_eq {z : ℍ} {a b c d : ℤ}
    (h : (a : ℂ) * (z : ℂ) + (b : ℂ) = (c : ℂ) * (z : ℂ) + (d : ℂ)) : a = c := by
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero] at hi
  exact_mod_cast mul_right_cancel₀ z.im_pos.ne' hi

/-- Multiplication by the two ideal generators detects membership in the
enlarged period lattice of the cyclic quotient. -/
theorem PositiveCMForm.mem_primeKernelSpan_iff {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (n : ℕ) (hn : 0 < n) (hdiv : (n : ℤ) ∣ Q.a) (hc : IsCoprime (n : ℤ) Q.b)
    (x : ℂ) :
    x ∈ Submodule.span ℤ {(Q.point hd : ℂ), 1 / (n : ℂ)} ↔
      (n : ℂ) * x ∈ cmPeriodSpan (Q.point hd) ∧
        ((Q.a : ℂ) * (Q.point hd : ℂ)) * x ∈ cmPeriodSpan (Q.point hd) := by
  let τ : ℂ := Q.point hd
  let L := cmPeriodSpan (Q.point hd)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hτ := period_omega_sub_mul_point Q hd
  change (Q.a : ℂ) * τ * τ = -(Q.b : ℂ) * τ - (Q.c : ℂ) at hτ
  obtain ⟨k, hk⟩ := hdiv
  have hkC : (Q.a : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hk
  change x ∈ Submodule.span ℤ {τ, 1 / (n : ℂ)} ↔
    (n : ℂ) * x ∈ L ∧ ((Q.a : ℂ) * τ) * x ∈ L
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨r, s, rfl⟩
    refine ⟨(mem_cmPeriodSpan _ _).mpr ⟨(n : ℤ) * r, s, ?_⟩,
      (mem_cmPeriodSpan _ _).mpr ⟨-r * Q.b + s * k, -r * Q.c, ?_⟩⟩
    · simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      field_simp [hnC]
      rfl
    · simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
      have hcalc : (Q.a : ℂ) * τ * (1 / (n : ℂ)) = (k : ℂ) * τ := by
        rw [hkC]
        field_simp [hnC]
      change (-(r : ℂ) * ↑Q.b + ↑s * ↑k) * τ + -(r : ℂ) * ↑Q.c =
        (Q.a : ℂ) * τ * ((r : ℂ) * τ + (s : ℂ) * (1 / (n : ℂ)))
      linear_combination -(r : ℂ) * hτ - (s : ℂ) * hcalc
  · rintro ⟨hx, hx'⟩
    obtain ⟨r, s, hrs⟩ := (mem_cmPeriodSpan _ _).mp hx
    obtain ⟨u, v, huv⟩ := (mem_cmPeriodSpan _ _).mp hx'
    have he : (((n : ℤ) * u : ℤ) : ℂ) * τ + (((n : ℤ) * v : ℤ) : ℂ) =
        ((-r * Q.b + s * Q.a : ℤ) : ℂ) * τ + ((-r * Q.c : ℤ) : ℂ) := by
      push_cast
      calc
        _ = ((Q.a : ℂ) * τ) * ((n : ℂ) * x) := by
          change (n : ℂ) * (u : ℂ) * τ + (n : ℂ) * (v : ℂ) = _
          linear_combination (n : ℂ) * huv
        _ = _ := by
          rw [← hrs]
          linear_combination (r : ℂ) * hτ
    have hcoef : (n : ℤ) * u = -r * Q.b + s * Q.a := period_coefficient_eq he
    have hnr : (n : ℤ) ∣ r := by
      apply hc.dvd_of_dvd_mul_right
      refine ⟨s * k - u, ?_⟩
      rw [hk] at hcoef
      linear_combination hcoef
    obtain ⟨l, hl⟩ := hnr
    have hlC : (r : ℂ) = (n : ℂ) * (l : ℂ) := by exact_mod_cast hl
    refine ⟨l, s, ?_⟩
    simp only [zsmul_eq_mul]
    apply mul_left_cancel₀ hnC
    rw [← hrs, hlC]
    field_simp [hnC]
    rfl

end NewmanParity
