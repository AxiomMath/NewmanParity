module

public import NewmanParity.JacobiUnitBoundary
public import NewmanParity.LevelSixUnitFixedPoints

/-!
# Matching the arithmetic sum to the ordinary signed trace indices

This reindexing uses the same trace integer and unit reduction as the
actual fixed-point decomposition, with no quotient by sign.
-/

public section

open scoped BigOperators

namespace NewmanParity

private theorem isUnit_intCast_six_iff (r : ℤ) :
    IsUnit (r : ZMod 6) ↔ Nat.Coprime r.natAbs 6 := by
  let s := r % 6
  have hs₀ : 0 ≤ s := Int.emod_nonneg _ (by decide)
  have hs₆ : s < 6 := Int.emod_lt_of_pos _ (by decide)
  have h6 : (6 : ℤ) ∣ r - s := by
    refine ⟨r / 6, ?_⟩
    dsimp [s]
    omega
  have hcast := ((ZMod.intCast_eq_intCast_iff_dvd_sub s r 6).mpr h6).symm
  have hg : r.gcd 6 = Nat.gcd r.natAbs 6 := rfl
  rw [hcast, Nat.Coprime, ← hg, ← Int.gcd_emod r 6]
  change IsUnit (s : ZMod 6) ↔ s.gcd 6 = 1
  interval_cases s <;> decide +kernel

/-- The finite arithmetic side of the ordinary trace comparison, indexed
by exactly the signed trace type from actual unit fixed points. -/
theorem levelSixUnitTraceComparison_index {m : ℕ} (hm : 0 < m) :
    letI : Finite (LevelSixUnitTraceIndex (6 * m)) := finite_levelSixUnitTraceIndex _
    letI : Fintype (LevelSixUnitTraceIndex (6 * m)) := Fintype.ofFinite _
    (levelSixUnitPhaseCount (6 * m) 1 : ℂ) - 5 * (levelSixUnitPhaseCount (6 * m) 2 : ℂ) -
      7 * (levelSixUnitPhaseCount (6 * m) 3 : ℂ) + 11 * (levelSixUnitPhaseCount (6 * m) 6 : ℂ) +
      (levelSixUnitAdjacentCount (6 * m) : ℂ) =
        -(∑ I : LevelSixUnitTraceIndex (6 * m), zagierJacobiSixActualCoeff m I.val) := by
  letI : Finite (LevelSixUnitTraceIndex (6 * m)) := finite_levelSixUnitTraceIndex _
  letI : Fintype (LevelSixUnitTraceIndex (6 * m)) := Fintype.ofFinite _
  rw [levelSixUnitTraceComparison hm]
  congr 1
  let S := (Finset.Icc (-(m : ℤ) - 12) ((m : ℤ) + 12)).filter
    (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 < 24 * (m : ℤ))
  change ∑ r ∈ S, zagierJacobiSixActualCoeff m r = _
  refine Finset.sum_subtype S (p := fun r : ℤ ↦ r ^ 2 < 4 * ((6 * m : ℕ) : ℤ) ∧
    IsUnit (r : ZMod 6)) (fun r ↦ ?_) _
  dsimp only [S]
  rw [Finset.mem_filter, Finset.mem_Icc, isUnit_intCast_six_iff]
  push_cast
  constructor
  · rintro ⟨_, hU, hr⟩
    exact ⟨by omega, hU⟩
  · rintro ⟨hr, hU⟩
    refine ⟨⟨?_, ?_⟩, hU, by omega⟩
    · by_contra! h
      have hp := mul_nonneg (show 0 ≤ -(m : ℤ) - 12 - r by omega)
        (show 0 ≤ (m : ℤ) + 12 - r by omega)
      nlinarith [sq_nonneg (m : ℤ)]
    · by_contra! h
      have hp := mul_nonneg (show 0 ≤ r - ((m : ℤ) + 12) by omega)
        (show 0 ≤ r + ((m : ℤ) + 12) by omega)
      nlinarith [sq_nonneg (m : ℤ)]

end NewmanParity
