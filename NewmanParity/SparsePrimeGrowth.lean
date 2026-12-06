module

public import NewmanParity.SparsePrimes
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Quantitative sparsity of the cubic-gap subsequence

For any admissible choice of multipliers, only the first doubly logarithmically
many sparse prime discriminants can give a partition index below a fixed cutoff.
-/

public section

open scoped Asymptotics

namespace NewmanParity

/-- With zero-based indexing, the `i`th sparse prime is at least `23^(3^i)`. -/
theorem pow_pow_le_sparsePrimeDiscriminant (i : ℕ) : 23 ^ (3 ^ i) ≤ sparsePrimeDiscriminant i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ 3, pow_mul]
    exact (pow_le_pow_left₀ (Nat.zero_le _) ih _).trans (sparsePrimeDiscriminant_cube_lt i).le

/-- A partition index at most `B` can only arise from one of the first
`1 + log₃(log₂₃(24B - 1))` sparse discriminants. -/
theorem sparseProgressionIndex_position_le_log_log {i m B : ℕ} (hm : Admissible m)
    (hB : progressionIndex (sparsePrimeDiscriminant i) m ≤ B) :
    i ≤ Nat.log 3 (Nat.log 23 (24 * B - 1)) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 3)
  apply Nat.le_log_of_pow_le (by decide : 1 < 23)
  exact (pow_pow_le_sparsePrimeDiscriminant i).trans
    ((discriminant_le_index_bound (sparsePrimeDiscriminant_modEq i) hm).trans (by omega))

/-- Sparse progression positions with an admissible multiplier and partition index at most `B`. -/
def sparseProgressionPositionsThrough (m : ℕ → ℕ) (B : ℕ) : Finset ℕ :=
  (Finset.range (Nat.log 3 (Nat.log 23 (24 * B - 1)) + 1)).filter
    (fun i ↦ Admissible (m i) ∧ progressionIndex (sparsePrimeDiscriminant i) (m i) ≤ B)

@[simp] theorem mem_sparseProgressionPositionsThrough {m : ℕ → ℕ} {B i : ℕ} :
    i ∈ sparseProgressionPositionsThrough m B ↔
      Admissible (m i) ∧ progressionIndex (sparsePrimeDiscriminant i) (m i) ≤ B := by
  simp only [sparseProgressionPositionsThrough, Finset.mem_filter, Finset.mem_range]
  exact and_iff_right_of_imp fun ⟨hm, hi⟩ ↦ Nat.lt_succ_of_le
    (sparseProgressionIndex_position_le_log_log hm hi)

/-- Explicit bound on the number of positions at or below the cutoff. -/
theorem card_sparseProgressionPositionsThrough_le (m : ℕ → ℕ) (B : ℕ) :
    (sparseProgressionPositionsThrough m B).card ≤ Nat.log 3 (Nat.log 23 (24 * B - 1)) + 1 := by
  rw [← Finset.card_range (Nat.log 3 (Nat.log 23 (24 * B - 1)) + 1)]
  exact Finset.card_filter_le ..

private theorem log_log_le {B : ℕ} (hB : 24 ≤ B) :
    ((Nat.log 3 (Nat.log 23 (24 * B - 1)) + 1 : ℕ) : ℝ) ≤
      (2 / Real.log 3 + 1 / Real.log 2) * Real.log (Real.log (B : ℝ)) := by
  have h24B : (24 : ℝ) ≤ B := by exact_mod_cast hB
  have hposB : (0 : ℝ) < B := by linarith
  have hlogB : 2 ≤ Real.log (B : ℝ) := by
    rw [← Real.log_exp 2]
    apply Real.log_le_log (Real.exp_pos 2)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have he := Real.exp_pos 1
    have hE : Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
      mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le he.le (by norm_num)
    linarith
  have hlog23 : 1 ≤ Real.log 23 := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    linarith [Real.exp_one_lt_three]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hloglog : Real.log 2 ≤ Real.log (Real.log (B : ℝ)) :=
    Real.log_le_log (by norm_num) hlogB
  have hlo : 0 ≤ Real.log (Real.log (B : ℝ)) := (hlog2.trans_le hloglog).le
  have hone : 1 ≤ (1 / Real.log 2) * Real.log (Real.log (B : ℝ)) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hlog2, one_mul]
    exact hloglog
  let A := 24 * B - 1
  let C := Nat.log 23 A
  have hA : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by dsimp [A]; omega)
  have hAle : (A : ℝ) ≤ 24 * (B : ℝ) := by
    exact_mod_cast (Nat.sub_le (24 * B) 1)
  have hC : (C : ℝ) ≤ 2 * Real.log (B : ℝ) := by
    calc
      (C : ℝ) ≤ Real.log (A : ℝ) / Real.log 23 := Real.natLog_le_logb A 23
      _ ≤ Real.log (A : ℝ) :=
        div_le_self (Real.log_nonneg (by exact_mod_cast (show 1 ≤ A by dsimp [A]; omega))) hlog23
      _ ≤ Real.log (24 * (B : ℝ)) := Real.log_le_log hA hAle
      _ ≤ 2 * Real.log (B : ℝ) := by
        rw [Real.log_mul (by norm_num) hposB.ne']
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 24) h24B]
  change ((Nat.log 3 C + 1 : ℕ) : ℝ) ≤ _
  push_cast
  have houter : (Nat.log 3 C : ℝ) ≤ (2 / Real.log 3) * Real.log (Real.log (B : ℝ)) := by
    rcases eq_or_ne C 0 with hC₀ | hC₀
    · rw [hC₀, Nat.log_zero_right, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (by norm_num) hlog3.le) hlo
    have hCpos : (0 : ℝ) < C := by exact_mod_cast Nat.pos_of_ne_zero hC₀
    calc
      (Nat.log 3 C : ℝ) ≤ Real.log (C : ℝ) / Real.log 3 := Real.natLog_le_logb C 3
      _ ≤ Real.log (2 * Real.log (B : ℝ)) / Real.log 3 :=
        div_le_div_of_nonneg_right (Real.log_le_log hCpos hC) hlog3.le
      _ ≤ (2 / Real.log 3) * Real.log (Real.log (B : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by linarith), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hlog3.le
  rw [add_mul]
  exact add_le_add houter hone

/-- The sparse progression has `O(log log B)` positions with partition index at most `B`. -/
theorem card_sparseProgressionPositionsThrough_isBigO (m : ℕ → ℕ) :
    (fun B : ℕ ↦ ((sparseProgressionPositionsThrough m B).card : ℝ))
      =O[Filter.atTop] fun B : ℕ ↦ Real.log (Real.log (B : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound (2 / Real.log 3 + 1 / Real.log 2)
  filter_upwards [Filter.eventually_ge_atTop 24] with B hB
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  exact (Nat.cast_le.mpr (card_sparseProgressionPositionsThrough_le m B)).trans
    ((log_log_le hB).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

end NewmanParity
