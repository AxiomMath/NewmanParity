import NewmanParity.SquarefreeParity
import NewmanParity.EtaExamples
import NewmanParity.CMBinaryClassPolynomials
import NewmanParity.CMClassNumberExamples

/-!
# The discriminant −95 tie in the actual CM formula

The reduction of the classical Hilbert class polynomial determines the
candidate degree and the undilated rational expression. The checked cusp
truncation of this expression together with all nontrivial divisor terms
determines the actual first even occurrence, independently of partition
counting in this example.
-/

open Polynomial
open scoped BigOperators LaurentSeries

namespace NewmanParity

private theorem sqf95 : Squarefree 95 :=
  Nat.squarefree_mul_iff.mpr ⟨(by decide : Nat.Coprime 5 19),
    (show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 19 by norm_num).squarefree⟩

/-- For the actual classical Hilbert class polynomial of discriminant `-95`,
the even candidate is five, tying with the least prime factor. -/
theorem cmEvenDegreeCandidate_95 : cmEvenDegreeCandidate 95 (by decide) sqf95 = 5 := by
  have hg := degreeGaps_example95
  dsimp only at hg
  have hdeg : (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 8 := by
    compute_degree
    all_goals norm_num
  rw [cmEvenDegreeCandidate, cmClassNumber_95, cmHilbertClassPolynomialModTwo_95]
  rw [hdeg] at hg
  exact (Prod.mk.inj hg).2

/-- The full actual CM-derived even series has order thirteen: the degree-five
tie cancels in the actual square-free formula. -/
theorem orderTop_evenLambertSeries_95 :
    (evenLambertSeries 95 : LaurentSeries (ZMod 2)).orderTop = ((13 : ℤ) : WithTop ℤ) := by
  rw [coe_evenLambertSeries_eq_edgeQuotient_add_divisors (D := 95) (by decide) (by decide) sqf95]
  let G := edgePolynomial (cmHilbertClassPolynomialModTwo 95 (by decide) sqf95)
  have hG : G ≠ 0 := (edgePolynomial_C_D_properties (D := 95) (by decide) (by decide) sqf95).1.ne_zero
  have hdivisors : (95 : ℕ).divisors = {1, 5, 19, 95} := by decide
  have hsum :
      (∑ d ∈ (95 : ℕ).divisors, (dilate d admissibilitySeries : LaurentSeries (ZMod 2))) =
        (admissibilitySeries : LaurentSeries (ZMod 2)) + (dilate 5 admissibilitySeries :
          LaurentSeries (ZMod 2)) + (dilate 19 admissibilitySeries : LaurentSeries (ZMod 2)) +
            (dilate 95 admissibilitySeries : LaurentSeries (ZMod 2)) := by
    rw [hdivisors]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, dilate_one]
    ac_rfl
  rw [hsum, ← add_assoc, ← add_assoc, ← add_assoc,
    admissibilitySeries_eq_inv_one_add_levelThreeT, add_comm (1 : LaurentSeries (ZMod 2)),
    odd_quotient_add_inv_eq_even_quotient hG orderTop_levelThreeT_zmod_two]
  dsimp only [G]
  rw [cmHilbertClassPolynomialModTwo_95]
  exact orderTop_evenEdgeQuotient_example95

/-- The actual CM computation exhibits the manuscript's degree-five tie and
gives the first even multiplier thirteen and partition index 669. -/
theorem cmSquarefreeExample95 :
    cmEvenDegreeCandidate 95 (by decide) sqf95 = (95 : ℕ).minFac ∧
      (95 : ℕ).minFac = 5 ∧ IsLeast (ParityMultipliers 95 0) 13 ∧
      progressionIndex 95 13 = 669 := by
  have hmf : (95 : ℕ).minFac = 5 := by norm_num
  refine ⟨cmEvenDegreeCandidate_95.trans hmf.symm, hmf, ?_, by decide⟩
  obtain ⟨_, _, m, hm, ho, _, _⟩ :=
    prescribe_partitionParity_squarefree (D := 95) (by decide) (by decide) sqf95
  rw [← coe_evenLambertSeries_eq_edgeQuotient_add_divisors
    (D := 95) (by decide) (by decide) sqf95, orderTop_evenLambertSeries_95] at ho
  have he : (13 : ℤ) = m := WithTop.coe_injective ho
  have h : m = 13 := by omega
  simpa only [h] using hm

end NewmanParity
