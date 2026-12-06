module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# Finite eta-product truncation

Modulo `q^14`, the inverse eta parameter
`q * ∏ (1 - q^(3n))^12 / ∏ (1 - q^n)^12` depends only on the first
three factors. The truncated denominator is a unit.
-/

public section

namespace NewmanParity

open scoped BigOperators

/-- Every finite eta quotient with at least three factors has the same inverse
parameter modulo `q^14`. The hypothesis `q^14 = 0` expresses the truncation. -/
theorem etaInverse_truncation {R : Type*} [CommRing R] [CharP R 2]
    {q : R} (hq : q ^ 14 = 0) {N : ℕ} (hN : 3 ≤ N) :
    let a := ∏ i ∈ Finset.range N, (1 - q ^ (3 * (i + 1))) ^ 12
    let b := ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 12
    IsUnit b ∧ q * a = (q + q ^ 5 + q ^ 9 + q ^ 13) * b := by
  have hpow {n : ℕ} (hn : 14 ≤ n) : q ^ n = 0 := by
    rw [← Nat.add_sub_of_le hn, pow_add, hq, zero_mul]
  have hsq (x : R) : (1 - x) ^ 2 = 1 + x ^ 2 := by
    ring_nf
    reduce_mod_char!
  have hsq' (x : R) : (1 + x) ^ 2 = 1 + x ^ 2 := by
    ring_nf
    reduce_mod_char!
  have hfactor (n : ℕ) : (1 - q ^ n) ^ 12 = (1 + q ^ (4 * n)) ^ 3 := by
    calc
      (1 - q ^ n) ^ 12 = (((1 - q ^ n) ^ 2) ^ 2) ^ 3 := by rw [← pow_mul, ← pow_mul]
      _ = (1 + q ^ (4 * n)) ^ 3 := by
        rw [hsq, hsq', ← pow_mul, ← pow_mul, Nat.mul_comm n (2 * 2)]
  have hnum : (∏ i ∈ Finset.range N, (1 - q ^ (3 * (i + 1))) ^ 12) =
      ∏ i ∈ Finset.range 3, (1 - q ^ (3 * (i + 1))) ^ 12 := by
    symm
    apply Finset.prod_subset (Finset.range_mono hN)
    intro i _ hi
    have hi' : 3 ≤ i := Nat.le_of_not_gt (fun hlt ↦ hi (Finset.mem_range.mpr hlt))
    rw [hfactor, hpow (by omega), add_zero, one_pow]
  have hden : (∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) ^ 12) =
      ∏ i ∈ Finset.range 3, (1 - q ^ (i + 1)) ^ 12 := by
    symm
    apply Finset.prod_subset (Finset.range_mono hN)
    intro i _ hi
    have hi' : 3 ≤ i := Nat.le_of_not_gt (fun hlt ↦ hi (Finset.mem_range.mpr hlt))
    rw [hfactor, hpow (by omega), add_zero, one_pow]
  dsimp only
  rw [hnum, hden]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, hfactor, one_mul]
  norm_num only
  rw [hpow (by decide : 14 ≤ 24), hpow (by decide : 14 ≤ 36), add_zero, one_pow, mul_one, mul_one]
  have h₄ : (1 + q ^ 4) ^ 3 = 1 + q ^ 4 + q ^ 8 + q ^ 12 := by
    ring_nf
    reduce_mod_char!
  have h₈ : (1 + q ^ 8) ^ 3 = 1 + q ^ 8 := by
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  have h₁₂ : (1 + q ^ 12) ^ 3 = 1 + q ^ 12 := by
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  rw [h₄, h₈, h₁₂]
  have hmul : (1 + q ^ 4 + q ^ 8 + q ^ 12) * (1 + q ^ 8) = 1 + q ^ 4 := by
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  rw [hmul]
  have hc : (q + q ^ 5 + q ^ 9 + q ^ 13) * (1 + q ^ 4) = q := by
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  rw [← mul_assoc, hc]
  refine ⟨?_, rfl⟩
  apply IsUnit.mul
  · apply IsUnit.of_mul_eq_one (1 + q ^ 4 + q ^ 8 + q ^ 12)
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]
  · apply IsUnit.of_mul_eq_one (1 + q ^ 12)
    ring_nf
    reduce_mod_char!
    simp (disch := decide) only [hpow, add_zero]

end NewmanParity
