module

public import NewmanParity.JacobiComponentGrowth
import all NewmanParity.JacobiComponentGrowth
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Arithmetic counts for the trace-unit determinant restriction

The ordinary width selects which prime-wise phases may occur. The first
case gives divisor counts and coefficients of the Jacobi form.
-/

public section

namespace NewmanParity

/-- Cusp blocks for determinant `n` and ordinary width `w` when
only traces prime to six are retained and `6 ∣ n`. -/
@[expose] def levelSixUnitBlockPairs (n w : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter fun ad ↦
    ad.1 * ad.2 = n ∧ w ∣ ad.1 ∧ Nat.gcd (Nat.gcd ad.1 ad.2) 6 ∣ w

/-- The phase count in the cusp of ordinary width `w`. -/
@[expose] def levelSixUnitPhaseCount (n w : ℕ) : ℕ :=
  Nat.totient w * ∑ ad ∈ levelSixUnitBlockPairs n w, ad.2

/-- The adjacent ordered pairs in the infinity cusp. -/
@[expose] def levelSixUnitAdjacentCount (n : ℕ) : ℕ :=
  ((levelSixUnitBlockPairs n 1).filter fun ad ↦
    ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1).card

/-- The first determinant gives width-wise phase counts `12,4,6,2` and
exactly two adjacent ordered pairs. -/
theorem levelSixUnitCounts_six :
    levelSixUnitPhaseCount 6 1 = 12 ∧ levelSixUnitPhaseCount 6 2 = 4 ∧
      levelSixUnitPhaseCount 6 3 = 6 ∧ levelSixUnitPhaseCount 6 6 = 2 ∧
      levelSixUnitAdjacentCount 6 = 2 := by decide

/-- The discriminant-23 coefficients are both 13. The two further unit
terms in the same `q`-row are the two polar coefficients, each one. -/
theorem zagierJacobiSixActualCoeff_one_unit :
    zagierJacobiSixActualCoeff 1 1 = 13 ∧ zagierJacobiSixActualCoeff 1 (-1) = 13 ∧
      zagierJacobiSixActualCoeff 1 5 = 1 ∧ zagierJacobiSixActualCoeff 1 (-5) = 1 := by
  have h (r : ℤ) := three_mul_zagierJacobiSixActualCoeff (n := 1) (by decide) r
  have hp (r : ℤ) := polar_jet_coeff 1 r (by decide)
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 5
  have h₄ := h (-5)
  rw [hp] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, h₃, h₄⟩
  · linear_combination h₁ / 3
  · linear_combination h₂ / 3

/-- The elliptic trace-unit integers for determinant six are precisely
`−1,1`. The two boundary polar terms of the Jacobi contraction instead
occur at `−5,5`. -/
theorem levelSixEllipticUnitTraces_six (r : ℤ) :
    (r ^ 2 < 24 ∧ Nat.Coprime r.natAbs 6) ↔ r = 1 ∨ r = -1 := by
  constructor
  · rintro ⟨hr, hc⟩
    have h₁ : -4 ≤ r := by
      by_contra! h
      have h₀ : r ≤ -5 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -5 - r by omega) (show 0 ≤ 5 - r by omega)]
    have h₂ : r ≤ 4 := by
      by_contra! h
      have h₀ : 5 ≤ r := by omega
      nlinarith [mul_nonneg (show 0 ≤ r - 5 by omega) (show 0 ≤ r + 5 by omega)]
    interval_cases r <;> norm_num [Nat.Coprime] at *
  · rintro (rfl | rfl) <;> decide

/-- Sign and multiplicity check for the arithmetic side at `n=6`. This
compares the positive discriminant terms only; the two polar terms are
accounted for by the adjacent-pair count. -/
theorem levelSixUnitTraceComparison_six :
    ((levelSixUnitPhaseCount 6 1 : ℂ) - 5 * (levelSixUnitPhaseCount 6 2 : ℂ) -
      7 * (levelSixUnitPhaseCount 6 3 : ℂ) + 11 * (levelSixUnitPhaseCount 6 6 : ℂ) +
      (levelSixUnitAdjacentCount 6 : ℂ)) =
      -(zagierJacobiSixActualCoeff 1 1 + zagierJacobiSixActualCoeff 1 (-1)) := by
  obtain ⟨h₁, h₂, h₃, h₆, ha⟩ := levelSixUnitCounts_six
  obtain ⟨c₁, c₂, _, _⟩ := zagierJacobiSixActualCoeff_one_unit
  rw [h₁, h₂, h₃, h₆, ha, c₁, c₂]
  norm_num

end NewmanParity
