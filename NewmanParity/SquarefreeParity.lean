import NewmanParity.ParityDegreeSelectors
import NewmanParity.CMTraceNonvanishing

/-!
# Least even occurrences for square-free discriminants

The binary comparison series is exactly the even partition Lambert series.
Its nonvanishing and Sturm bound give a finite certificate of the least
multiplier, including when two leading terms cancel.
-/

open PowerSeries
open scoped BigOperators LaurentSeries

namespace NewmanParity

/-- The full square-free even Lambert series, retaining every divisor dilation. -/
theorem coe_evenLambertSeries_eq_edgeQuotient_add_divisors {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let t := levelThreeT (ZMod 2)
    (evenLambertSeries D : LaurentSeries (ZMod 2)) =
      (eulerDerivative G).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t +
        ∑ d ∈ D.divisors, (dilate d admissibilitySeries : LaurentSeries (ZMod 2)) := by
  dsimp only
  rw [evenLambertSeries_eq_add_sum_dilate hsq, PowerSeries.coe_add,
    coe_oddLambertSeries_eq_edgeQuotient hd hD hsq]
  congr 1
  exact map_sum (HahnSeries.ofPowerSeries ℤ (ZMod 2)) _ _

private theorem orderTop_powerSeries {f : PowerSeries (ZMod 2)} {m : ℕ} (hf : f.order = m) :
    (f : LaurentSeries (ZMod 2)).orderTop = ((m : ℤ) : WithTop ℤ) := by
  obtain ⟨hm, hzero⟩ := PowerSeries.order_eq_nat.mp hf
  apply HahnSeries.orderTop_eq_of_le
  · rw [HahnSeries.mem_support, LaurentSeries.coeff_coe_powerSeries]
    exact hm
  · intro d hd
    by_contra! h
    rw [HahnSeries.mem_support, PowerSeries.coeff_coe] at hd
    split at hd
    · exact hd rfl
    · rename_i hneg
      have hdm : d.natAbs < m := by omega
      exact hd (hzero _ hdm)

/-- The corrected, integral CM comparison reduces to the actual indicated
Lambert series for even partition values. -/
theorem map_cmTraceComparisonSeriesInt_eq_evenLambertSeries {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom (ZMod 2))
      (cmTraceComparisonSeriesInt hd hD hsq) = evenLambertSeries D := by
  have ho := map_cmTraceSeriesInt_sub_classNumber_eq_oddLambertSeries hd hD hsq
  rw [cmTraceSeriesInt, map_sub, map_sub, map_natCast, PowerSeries.map_C] at ho
  have hC : PowerSeries.C ((Int.castRingHom (ZMod 2)) (cmClassNumber D : ℤ)) =
      (cmClassNumber D : PowerSeries (ZMod 2)) := by simp
  rw [hC, sub_right_comm, sub_self, zero_sub] at ho
  rw [map_cmTraceComparisonSeriesInt_modTwo hd hD hsq, ho,
    evenLambertSeries_eq_add_sum_dilate hsq]

/-- The least admissible even multiplier exists and lies within the
square-free comparison bound, whether or not the leading terms tie. -/
theorem exists_isLeast_evenParityMultiplier_le {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    ∃ m, IsLeast (ParityMultipliers D 0) m ∧
      m ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1) := by
  obtain ⟨n, hbound, hn⟩ := exists_cmTraceComparisonSeries_nonzero_coeff_bounded hd hD hsq
  rw [map_cmTraceComparisonSeriesInt_eq_evenLambertSeries hd hD hsq] at hn
  let hs : ∃ m : ℕ, (evenLambertSeries D).coeff m ≠ 0 := ⟨n, hn⟩
  refine ⟨Nat.find hs, order_evenLambertSeries_eq_iff.mp ?_, (Nat.find_min' hs hn).trans hbound⟩
  exact order_eq_iff_isLeast_seriesSupport.mpr ⟨Nat.find_spec hs, fun r hr ↦ Nat.find_min' hs hr⟩

/-- For a positive square-free split discriminant, the odd degree gap gives the first
odd value. The full even series gives the first even value. The candidate even degree
gap and the least prime factor either give a surviving minimum, or cancel and leave
a first exponent strictly beyond the least prime factor but within the finite bound. -/
theorem prescribe_partitionParity_squarefree {D : ℕ} (hd : 0 < D) (hD : D ≡ 23 [MOD 24])
    (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let L := eulerDerivative G
    let t := levelThreeT (ZMod 2)
    let r := cmEvenDegreeCandidate D hD hsq
    IsLeast (ParityMultipliers D 1) (2 * cmClassNumber D - L.natDegree) ∧
      2 * cmClassNumber D - L.natDegree ≤ cmClassNumber D ∧
      ∃ m : ℕ, IsLeast (ParityMultipliers D 0) m ∧
        ((L.eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t) +
          ∑ d ∈ D.divisors, (dilate d admissibilitySeries : LaurentSeries (ZMod 2))).orderTop =
          ((m : ℤ) : WithTop ℤ) ∧
        (r ≠ D.minFac → m = min r D.minFac) ∧
        (r = D.minFac → D.minFac < m ∧
          m ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1)) := by
  dsimp only
  have h23 : D % 24 = 23 := hD
  have hlarge : 1 < D := by omega
  obtain ⟨m, hm, hb⟩ := exists_isLeast_evenParityMultiplier_le hd h23 hsq
  have horder := order_evenLambertSeries_eq_iff.mpr hm
  have hodd := order_oddLambertSeries hd h23 hsq
  have hoddBound := (cmOddDegreeMultiplier_bounds hd h23 hsq).2
  have hsplit := order_oddLambertSeries_add_admissibility hd h23 hsq
  have htail := order_divisorTail hlarge order_admissibilitySeries
  have horder' : ((oddLambertSeries D + admissibilitySeries) +
      divisorTail D admissibilitySeries).order = m := by
    simpa only [evenLambertSeries_eq_add_sum_dilate hsq,
      sum_divisors_dilate_eq_add_divisorTail hd.ne' _, ← add_assoc] using horder
  refine ⟨order_oddLambertSeries_eq_iff.mp hodd, hoddBound, m, hm, ?_, ?_, ?_⟩
  · rw [← coe_evenLambertSeries_eq_edgeQuotient_add_divisors hd h23 hsq]
    exact orderTop_powerSeries horder
  · intro hne
    exact WithTop.coe_injective (horder'.symm.trans (order_add_of_orders_ne hsplit htail hne))
  · intro heq
    rw [heq] at hsplit
    exact ⟨lt_of_orders_eq_of_isLeast_add hsplit htail
      (order_eq_iff_isLeast_seriesSupport.mp horder'), hb⟩

end NewmanParity
