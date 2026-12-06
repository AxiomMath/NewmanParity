module

public import NewmanParity.JacobiFirstTraceRow
public import NewmanParity.LevelSixFaberTraceProducts
public import NewmanParity.LevelSixUnitTraceGrouping
import all NewmanParity.LevelSixFaberTraceHecke

/-!
# The actual first split trace and the Jacobi coefficient

The ordinary determinant divisor supplies the sum over signed trace
indices; the Jacobi calculation supplies the same sum with opposite sign.
Triangular inversion identifies each actual split trace, including traces
of imprimitive forms.
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- At every positive split discriminant the genuine extended trace of the
first Faber polynomial is the negative of the genuine split Jacobi coefficient. -/
theorem levelSixFaberWeightedTrace_one_eq_neg_jacobi {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) :
    levelSixFaberWeightedTrace hd 1 =
      -zagierJacobiSixActualCoeff (levelSixFirstTraceRow d) 1 := by
  let F (n : ℕ) := levelSixFaberTraceFunction 1 1 ((24*n - 1 : ℕ) : ℤ)
  let f (n : ℕ) := F n + zagierJacobiSixActualCoeff n 1
  have hF {d' : ℕ} (hd' : 0 < d') (hD' : d' ≡ 23 [MOD 24]) :
      F (levelSixFirstTraceRow d') = levelSixFaberWeightedTrace hd' 1 := by
    dsimp only [F]
    rw [show 24 * levelSixFirstTraceRow d' - 1 = d' by rw [mul_levelSixFirstTraceRow hD']; omega,
      levelSixFaberTraceFunction_natCast hd' hD', one_mul]
  have hs : ∀ m > 0, letI := finite_levelSixUnitTraceIndex (6*m)
      letI : Fintype (LevelSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
      (∑ Q : LevelSixUnitTraceIndex (6*m), f (levelSixFirstTraceRow Q.discriminant)) = 0 := by
    intro m hm
    let : Finite (LevelSixUnitTraceIndex (6*m)) := finite_levelSixUnitTraceIndex _
    let : Fintype (LevelSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
    have h6 : 6 ∣ 6*m := dvd_mul_right _ _
    have hsum := (levelSixUnitFixedOrbit_sum_eq_weightedTrace h6).symm.trans
      ((levelSixUnitFixedOrbit_sum_value (Nat.mul_pos (by decide) hm) h6).trans
        (levelSixUnitTraceComparison_index hm))
    have hEq (Q : LevelSixUnitTraceIndex (6*m)) :
        F (levelSixFirstTraceRow Q.discriminant) =
          levelSixOrientedWeightedTrace Q.discriminant_pos 1 id := by
      rw [hF Q.discriminant_pos (Q.split h6),
        levelSixOrientedWeightedTrace_eq_extended Q.discriminant_pos (Q.split h6) _ (.inl rfl),
        levelSixFaberWeightedTrace, levelSixFaber_one]
      simp only [Polynomial.eval_X]
      rfl
    simp only [f, Finset.sum_add_distrib, hEq, ← zagierJacobiSixActualCoeff_eq_firstTraceRow, hsum,
      neg_add_cancel]
  have hpos : 0 < levelSixFirstTraceRow d := by
    have := mul_levelSixFirstTraceRow hD
    omega
  have hz := eq_zero_of_levelSixFirstTraceRow_sum_eq_zero f hs _ hpos
  change F (levelSixFirstTraceRow d) + zagierJacobiSixActualCoeff (levelSixFirstTraceRow d) 1 = 0 at hz
  rw [hF hd hD] at hz
  exact eq_neg_of_add_eq_zero_left hz

end NewmanParity
