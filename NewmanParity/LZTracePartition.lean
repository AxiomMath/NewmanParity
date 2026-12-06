import NewmanParity.CMTraceLevelPrimes
import NewmanParity.JacobiSplitSturm
import NewmanParity.LevelSixDivisorSelectors
import NewmanParity.LevelSixJacobiTrace
import NewmanParity.FirstOccurrence

/-!
# Partition parity from the actual normalized CM trace

The signed Hecke product acts on the integral lift of the first trace
row after multiplication by the fixed odd factor `3^6`. At a square-free
coefficient index the binary product is the complementary-divisor sum;
stripping the two level primes does not change the normalized coefficient.
-/

open PowerSeries
open scoped BigOperators LaurentSeries

namespace NewmanParity

private noncomputable def splitJacobiTraceIntegral (d : ℤ) : ℤ :=
  if 0 < d.toNat ∧ d.toNat ≡ 23 [MOD 24] then
    -zagierJacobiSixOddClearedCoeff (levelSixFirstTraceRow d.toNat) 1 else 0

private theorem cast_splitJacobiTraceIntegral (d : ℤ) :
    (splitJacobiTraceIntegral d : ℂ) = levelSixFaberTraceFunction (3^6) 1 d := by
  unfold splitJacobiTraceIntegral levelSixFaberTraceFunction
  split_ifs with h
  · rw [Int.cast_neg, levelSixFaberWeightedTrace_one_eq_neg_jacobi h.1 h.2,
      mul_neg, zagierJacobiSixActualCoeff_oddCleared]
  · simp

private theorem splitJacobiTraceIntegral_modTwo {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) :
    (splitJacobiTraceIntegral (d : ℤ) : ZMod 2) =
      (partitionNumber (levelSixFirstTraceRow d) : ZMod 2) := by
  simp only [splitJacobiTraceIntegral, Int.toNat_natCast, hd, hD, and_self, ite_true,
    Int.cast_neg, ZMod.neg_eq_self_mod_two]
  have h := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    (zagierJacobiSixOddClearedCoeff_modEq_partitionNumber (levelSixFirstTraceRow d))
  simpa only [Int.cast_natCast] using h

private theorem scaled_coeff_cmTraceSeriesInt_eq_signedHecke {D m : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (hm : m ≠ 0) (hc : m.Coprime 6) :
    (3^6 : ℤ) * (cmTraceSeriesInt hd hD hsq).coeff m =
      signedHeckeProduct m.factorization (m.primeFactors.sort (· ≤ ·))
        (primes_in_sorted_factors m) splitJacobiTraceIntegral D := by
  apply (Int.cast_injective (α := ℂ))
  change _ = Int.castRingHom ℂ (signedHeckeProduct _ _ _ _ _)
  rw [map_signedHeckeProduct]
  have he : (fun d ↦ Int.castRingHom ℂ (splitJacobiTraceIntegral d)) =
      levelSixFaberTraceFunction (3^6) 1 := funext cast_splitJacobiTraceIntegral
  rw [he, signedHeckeProduct_levelSixFaberTraceFunction hm hc,
    levelSixFaberTraceFunction_natCast hd (by simpa [Nat.ModEq] using hD),
    Int.cast_mul, coeff_cmTraceSeriesInt_complex_eq_faberWeightedTrace]
  norm_cast

private theorem coeff_cmTraceSeriesInt_modTwo_good {D m : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (hm : m ≠ 0) (hc : m.Coprime 6) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)).coeff m =
      ∑ u ∈ m.divisors, if (m/u).Coprime D then
        (partitionNumber (progressionIndex D u) : ZMod 2) else 0 := by
  have h := congrArg (Int.castRingHom (ZMod 2))
    (scaled_coeff_cmTraceSeriesInt_eq_signedHecke hd hD hsq hm hc)
  have ho : ∀ p ∈ m.primeFactors.sort (· ≤ ·), Odd p := by
    intro p hp
    have hp6 := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp hp))
    exact Nat.coprime_two_left.mp (hp6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
  rw [map_mul, show (Int.castRingHom (ZMod 2)) (3^6 : ℤ) = 1 by decide, one_mul,
    map_signedHeckeProduct, signedHeckeProduct_zmod_two _ _ _ ho] at h
  rw [PowerSeries.coeff_map, h, ← heckeBeta, heckeBeta_apply hm hsq]
  apply Finset.sum_congr rfl
  intro u hu
  have huv := (Nat.mem_divisors.mp hu).1
  have hu6 := hc.coprime_dvd_left huv
  have hupos := Nat.pos_of_dvd_of_pos huv (Nat.pos_of_ne_zero hm)
  have hD' : D ≡ 23 [MOD 24] := by simpa [Nat.ModEq] using hD
  change (if (m/u).Coprime D then
    (splitJacobiTraceIntegral ((D : ℤ) * (u : ℤ)^2) : ZMod 2) else 0) = _
  rw [show (D : ℤ) * (u : ℤ)^2 = ((D*u^2 : ℕ) : ℤ) by push_cast; rfl,
    splitJacobiTraceIntegral_modTwo (Nat.mul_pos hd (pow_pos hupos 2))
      (levelSix_split_mul_sq hD' hu6)]
  rw [levelSixFirstTraceRow, progressionIndex_def]

/-- Lee–Zamorzaev's partition congruence for the actual normalized integral
Faber trace at square-free `D`, in the manuscript's normalization. -/
theorem coeff_cmTraceSeriesInt_modTwo_eq_partitionDivisorSum {D n : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (hn : 0 < n) :
    (PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceSeriesInt hd hD hsq)).coeff n =
      ∑ u ∈ n.divisors.filter (fun u ↦ u.Coprime 6), if (n/u).Coprime D then
        (partitionNumber (progressionIndex D u) : ZMod 2) else 0 := by
  rw [coeff_cmTraceSeriesInt_modTwo_sixFree,
    coeff_cmTraceSeriesInt_modTwo_good hd hD hsq (sixFree_pos_of_ne_zero hn.ne').ne'
      (coprime_six_sixFree hn.ne'), divisors_filter_coprime_six]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [sixFree_complement_coprime_iff (Nat.mem_divisors.mp hu).1
    (coprime_six_of_split (by simpa [Nat.ModEq] using hD))]

/-- The constant correction gives exactly the Lambert series of actual odd
partition values, without requiring the even series to be nonzero. -/
theorem map_cmTraceSeriesInt_sub_classNumber_eq_oddLambertSeries {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom (ZMod 2))
      (cmTraceSeriesInt hd hD hsq - PowerSeries.C (cmClassNumber D : ℤ)) = oddLambertSeries D := by
  ext n
  rcases n with _ | n
  · rw [oddLambertSeries, coeff_zero_lambert, coeff_map, coeff_zero_eq_constantCoeff_apply,
      cmTraceSeriesInt, regularLogDerivative]
    simp
  · rw [map_sub, map_sub, PowerSeries.map_C, coeff_C, ite_eq_right (Nat.succ_ne_zero _), sub_zero,
      coeff_cmTraceSeriesInt_modTwo_eq_partitionDivisorSum hd hD hsq (Nat.succ_pos _),
      oddLambertSeries, coeff_lambert, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hu).1 (Nat.succ_pos n)
    simp only [oddIndicator, admissible_iff, hpos, true_and]
    split_ifs <;> rfl

/-- The actual odd partition Lambert series is the logarithmic derivative
of the reciprocal gcd formed from the classical Hilbert class polynomial. -/
theorem coe_oddLambertSeries_eq_edgeQuotient {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let t := levelThreeT (ZMod 2)
    (oddLambertSeries D : LaurentSeries (ZMod 2)) =
      (eulerDerivative G).eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t := by
  dsimp only
  rw [← map_cmTraceSeriesInt_sub_classNumber_eq_oddLambertSeries hd hD hsq,
    map_cmTraceSeriesInt_sub_classNumber_eq_edgeLogDerivative hd hD hsq, eulerDerivative_eq]

end NewmanParity
