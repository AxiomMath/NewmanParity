import NewmanParity.LZTracePartition
import NewmanParity.PrimeClassBound
import NewmanParity.AdmissibilityEta
import NewmanParity.LaurentOrder

/-!
# Degree selectors from the classical Hilbert class polynomial

The odd multiplier and the candidate even multiplier are polynomial degrees,
without any search through partitions. Through the trace identity, their
orders give the first occurrence of each parity among admissible multipliers.
-/

open scoped ENat LaurentSeries
open Polynomial

namespace NewmanParity

/-- The odd degree gap computed from the classical Hilbert class polynomial. -/
noncomputable def cmOddDegreeMultiplier (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : ℕ :=
  2 * cmClassNumber D -
    (eulerDerivative (edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq))).natDegree

/-- The even degree gap before adding the dilates from the nontrivial divisors. -/
noncomputable def cmEvenDegreeCandidate (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : ℕ :=
  2 * cmClassNumber D + 1 -
    (evenNumerator (edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq))).natDegree

/-- The odd multiplier is positive and at most the class number. -/
theorem cmOddDegreeMultiplier_bounds {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    0 < cmOddDegreeMultiplier D hD hsq ∧
      cmOddDegreeMultiplier D hD hsq ≤ cmClassNumber D := by
  obtain ⟨hG, hrev, _, _⟩ := edgePolynomial_C_D_properties hd hD hsq
  exact odd_degreeGap_bounds (cmClassNumber_pos D) (natDegree_edgePolynomial_C_D hd hD hsq) hrev hG

/-- The undilated even candidate is positive and at most `2h+1`. -/
theorem cmEvenDegreeCandidate_bounds {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    0 < cmEvenDegreeCandidate D hD hsq ∧
      cmEvenDegreeCandidate D hD hsq ≤ 2 * cmClassNumber D + 1 := by
  have h := natDegree_evenNumerator_le (cmClassNumber_pos D)
    (natDegree_edgePolynomial_C_D hd hD hsq)
  unfold cmEvenDegreeCandidate
  omega

private theorem order_powerSeries_of_laurent {f : PowerSeries (ZMod 2)} {m : ℕ}
    (h : (f : LaurentSeries (ZMod 2)).orderTop = ((m : ℤ) : WithTop ℤ)) : f.order = m := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [← LaurentSeries.coeff_coe_powerSeries]
    exact HahnSeries.coeff_orderTop_ne h
  · intro n hn
    rw [← LaurentSeries.coeff_coe_powerSeries]
    apply HahnSeries.coeff_eq_zero_of_lt_orderTop
    rw [h, WithTop.coe_lt_coe]
    exact_mod_cast hn

private theorem orderTop_levelThreeT_two :
    (levelThreeT (ZMod 2)).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
  have hn : levelThreeT (ZMod 2) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (g := -1) (by simp)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hn, order_levelThreeT]

/-- The odd partition Lambert series has the odd polynomial degree gap. -/
theorem order_oddLambertSeries {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (oddLambertSeries D).order = cmOddDegreeMultiplier D hD hsq := by
  obtain ⟨hG, _, _, _⟩ := edgePolynomial_C_D_properties hd hD hsq
  have hdeg := natDegree_edgePolynomial_C_D hd hD hsq
  have hL := natDegree_eulerDerivative_lt (cmClassNumber_pos D) hdeg
  apply order_powerSeries_of_laurent
  rw [coe_oddLambertSeries_eq_edgeQuotient hd hD hsq]
  rw [orderTop_odd_quotient (cmClassNumber_pos D) hdeg hG orderTop_levelThreeT_two]
  apply congrArg (fun n : ℤ ↦ (n : WithTop ℤ))
  rw [cmOddDegreeMultiplier, Nat.cast_sub hL.le]
  push_cast; ring

/-- With only the undilated admissibility series added, the odd Lambert series has the
polynomial candidate even order. -/
theorem order_oddLambertSeries_add_admissibility {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    (oddLambertSeries D + admissibilitySeries).order = cmEvenDegreeCandidate D hD hsq := by
  obtain ⟨hG, _, _, hG1⟩ := edgePolynomial_C_D_properties hd hD hsq
  have hdeg := natDegree_edgePolynomial_C_D hd hD hsq
  have hQ := natDegree_evenNumerator_le (cmClassNumber_pos D) hdeg
  apply order_powerSeries_of_laurent
  rw [PowerSeries.coe_add, coe_oddLambertSeries_eq_edgeQuotient hd hD hsq,
    admissibilitySeries_eq_inv_one_add_levelThreeT, add_comm (1 : LaurentSeries (ZMod 2)),
    odd_quotient_add_inv_eq_even_quotient hG.ne_zero orderTop_levelThreeT_two,
    orderTop_even_quotient hdeg (hG1.trans_ne one_ne_zero) orderTop_levelThreeT_two]
  apply congrArg (fun n : ℤ ↦ (n : WithTop ℤ))
  have hQ' : (evenNumerator (edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq))).natDegree ≤
      2 * cmClassNumber D + 1 := by omega
  rw [cmEvenDegreeCandidate, Nat.cast_sub hQ']
  push_cast; ring

/-- The two candidate degree gaps are strictly smaller than a prime discriminant. -/
theorem cmDegreeMultipliers_lt_of_prime {D : ℕ} (hp : D.Prime) (hD : D % 24 = 23) :
    cmOddDegreeMultiplier D hD hp.squarefree < D ∧
      cmEvenDegreeCandidate D hD hp.squarefree < D := by
  have h := two_mul_cmClassNumber_add_one_lt_of_prime D hD hp
  exact ⟨(cmOddDegreeMultiplier_bounds hp.pos hD hp.squarefree).2.trans_lt (by omega),
    (cmEvenDegreeCandidate_bounds hp.pos hD hp.squarefree).2.trans_lt h⟩

/-- For a prime discriminant the nontrivial divisor term cannot affect the
first exponent of the even partition Lambert series. -/
theorem order_evenLambertSeries_of_prime {D : ℕ} (hp : D.Prime) (hD : D % 24 = 23) :
    (evenLambertSeries D).order =
      cmEvenDegreeCandidate D hD hp.squarefree := by
  have hlt := (cmDegreeMultipliers_lt_of_prime hp hD).2
  have htail : (divisorTail D admissibilitySeries).order = D := by
    rw [order_divisorTail hp.one_lt order_admissibilitySeries, hp.minFac_eq]
  have hfirst := order_oddLambertSeries_add_admissibility hp.pos hD hp.squarefree
  rw [evenLambertSeries_eq_add_sum_dilate hp.squarefree,
    sum_divisors_dilate_eq_add_divisorTail hp.ne_zero, ← add_assoc,
    order_add_of_orders_ne hfirst htail hlt.ne, min_eq_left hlt.le]

/-- For a prime discriminant, the polynomial degree gap gives the least admissible
multiplier with odd partition value. -/
theorem isLeast_oddMultiplier_of_prime {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 1) (cmOddDegreeMultiplier D (show D % 24 = 23 from hD)
      hp.squarefree) :=
  order_oddLambertSeries_eq_iff.mp (order_oddLambertSeries hp.pos hD hp.squarefree)

/-- For a prime discriminant, the polynomial degree gap gives the least admissible
multiplier with even partition value. -/
theorem isLeast_evenMultiplier_of_prime {D : ℕ} (hp : D.Prime) (hD : D ≡ 23 [MOD 24]) :
    IsLeast (ParityMultipliers D 0) (cmEvenDegreeCandidate D (show D % 24 = 23 from hD)
      hp.squarefree) :=
  order_evenLambertSeries_eq_iff.mp (order_evenLambertSeries_of_prime hp hD)

end NewmanParity
