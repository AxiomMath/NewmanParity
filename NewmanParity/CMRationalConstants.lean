module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

/-! Rational truncations for the constants in the CM points, with explicit errors. -/

open scoped BigOperators

public section

namespace NewmanParity

/-- A dyadic lower approximation to the square root of a natural number. -/
@[expose] def cmRationalSqrt (D n : ℕ) : ℚ :=
  ((D * (2 ^ n) ^ 2).sqrt : ℚ) / (2 ^ n)

/-- The integer square-root computation is correct to one dyadic unit. -/
theorem abs_sqrt_sub_cmRationalSqrt_lt (D n : ℕ) :
    |Real.sqrt (D : ℝ) - (cmRationalSqrt D n : ℝ)| < (1 / 2 : ℝ) ^ n := by
  let Q : ℕ := 2 ^ n
  let T : ℕ := D * Q ^ 2
  have hQ : (0 : ℝ) < (Q : ℝ) := by positivity
  have h₁ : ((T.sqrt : ℝ) ^ 2) ≤ T := by
    exact_mod_cast (Nat.le_sqrt'.mp (le_refl T.sqrt))
  have h₂ : (T : ℝ) < (T.sqrt + (1 : ℝ)) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' T
  have hT : Real.sqrt (T : ℝ) = Real.sqrt (D : ℝ) * Q := by
    push_cast [T]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  have ht0 := Real.sqrt_nonneg (T : ℝ)
  have hTsq := Real.sq_sqrt (Nat.cast_nonneg T)
  have hlo : (T.sqrt : ℝ) ≤ Real.sqrt (T : ℝ) := by
    exact (sq_le_sq₀ (Nat.cast_nonneg _) ht0).mp (h₁.trans_eq hTsq.symm)
  have hhi : Real.sqrt (T : ℝ) < (T.sqrt : ℝ) + 1 := by
    exact (sq_lt_sq₀ ht0 (by positivity)).mp (hTsq.trans_lt h₂)
  rw [hT] at hlo hhi
  have hcast : (cmRationalSqrt D n : ℝ) = (T.sqrt : ℝ) / Q := by
    simp [cmRationalSqrt, T, Q]
  rw [hcast, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hQ).mpr hlo)),
    one_div, inv_pow, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow]
  change Real.sqrt (D : ℝ) - (T.sqrt : ℝ) / Q < ((Q : ℝ)⁻¹)
  rw [← one_div]
  apply (lt_div_iff₀ hQ).mpr
  rw [sub_mul, div_mul_cancel₀ _ hQ.ne']
  linarith

/-- A partial sum of the rational arctangent series. -/
@[expose] def cmRationalArctan (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1 : ℚ) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)

private theorem abs_arctan_sub_cmRationalArctan_le {x : ℚ}
    (hx : 0 ≤ (x : ℝ)) (hx' : (x : ℝ) ≤ 1 / 2) (n : ℕ) :
    |Real.arctan (x : ℝ) - (cmRationalArctan x n : ℝ)| ≤ 2 * (1 / 2 : ℝ)^n := by
  let f (j : ℕ) : ℝ := (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) / (2 * j + 1 : ℕ)
  have hsum : HasSum f (Real.arctan (x : ℝ)) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs, abs_of_nonneg hx]; linarith)
  have hfin : (cmRationalArctan x n : ℝ) = ∑ j ∈ Finset.range n, f j := by
    simp [cmRationalArctan, f]
  have hs : Summable (fun j : ℕ ↦ f (j + n)) := (summable_nat_add_iff n).mpr hsum.summable
  have hTail : HasSum (fun j : ℕ ↦ f (j + n))
      (Real.arctan (x : ℝ) - (cmRationalArctan x n : ℝ)) := by
    convert hs.hasSum using 1
    rw [hfin, ← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hGeo : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ)^n * (1/2 : ℝ)^j) (2 * (1/2 : ℝ)^n) := by
    convert (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left
      ((1 / 2 : ℝ)^n) using 1; ring
  rw [← Real.norm_eq_abs]
  apply hTail.norm_le_of_bounded hGeo
  intro j
  have hz : 0 ≤ (x : ℝ) ^ (2 * (j + n) + 1) := pow_nonneg hx _
  have hd : (1 : ℝ) ≤ (↑(2 * (j + n) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * (j + n) + 1)
  simp only [f, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg hx, Nat.abs_cast]
  refine (div_le_self hz hd).trans ?_
  rw [← pow_add, add_comm n j]
  exact (pow_le_pow_left₀ hx hx' _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

/-- Rational π from the addition formula for arctangents at `1/2` and `1/3`. -/
@[expose] def cmRationalPi (n : ℕ) : ℚ :=
  4 * (cmRationalArctan (1/2) n + cmRationalArctan (1/3) n)

/-- A uniform elementary error bound for the rational approximation to π. -/
theorem abs_pi_sub_cmRationalPi_le (n : ℕ) :
    |Real.pi - (cmRationalPi n : ℝ)| ≤ 16 * (1/2 : ℝ)^n := by
  have h : Real.arctan (1/2 : ℝ) + Real.arctan (1/3 : ℝ) = Real.pi/4 := by
    rw [Real.arctan_add (by norm_num), show (1/2 + 1/3 : ℝ) / (1-1/2*(1/3)) = 1 by norm_num,
      Real.arctan_one]
  have h₁ := abs_arctan_sub_cmRationalArctan_le (x := 1/2) (by norm_num) (by norm_num) n
  have h₂ := abs_arctan_sub_cmRationalArctan_le (x := 1/3) (by norm_num) (by norm_num) n
  push_cast at h₁ h₂
  unfold cmRationalPi
  push_cast
  rw [show Real.pi = 4 * (Real.arctan (1/2 : ℝ) + Real.arctan (1/3 : ℝ)) by linarith only [h],
    ← mul_sub]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hb := abs_add_le (Real.arctan (1/2 : ℝ) - (cmRationalArctan (1/2) n : ℝ))
    (Real.arctan (1/3 : ℝ) - (cmRationalArctan (1/3) n : ℝ))
  rw [show Real.arctan (1/2 : ℝ) - (cmRationalArctan (1/2) n : ℝ) +
      (Real.arctan (1/3 : ℝ) - (cmRationalArctan (1/3) n : ℝ)) =
      Real.arctan (1/2 : ℝ) + Real.arctan (1/3 : ℝ) -
        ((cmRationalArctan (1/2) n : ℝ) + (cmRationalArctan (1/3) n : ℝ)) by ring] at hb
  linarith only [h₁, h₂, hb]

end NewmanParity
