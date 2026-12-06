module

public import NewmanParity.LevelSixFaberTraceHecke
public import NewmanParity.SignedHeckeCoefficients
import all NewmanParity.LevelSixFaberTraceHecke
import all NewmanParity.LevelSixOrientedTraces
import NewmanParity.LevelSixStabilizers

/-!
# Products on the split Faber trace family

After extension by zero outside the positive split discriminants, the
characteristic-zero recurrence contracts a product on the discriminant
index against the first actual Faber trace. A constant scaling commutes
with this contraction.
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- The scaled complex Faber trace on positive split indices, extended by zero. -/
@[expose] noncomputable def levelSixFaberTraceFunction (c : ℂ) (m : ℕ) (d : ℤ) : ℂ :=
  if h : 0 < d.toNat ∧ d.toNat ≡ 23 [MOD 24] then c * levelSixFaberWeightedTrace h.1 m else 0

theorem levelSixFaberTraceFunction_natCast {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (c : ℂ) (m : ℕ) : levelSixFaberTraceFunction c m d = c * levelSixFaberWeightedTrace hd m := by
  simp [levelSixFaberTraceFunction, hd, hD]

private theorem split_mul_sq_iff {d p : ℕ} (hc : p.Coprime 6) :
    d * p ^ 2 ≡ 23 [MOD 24] ↔ d ≡ 23 [MOD 24] := by
  have hm := (Nat.mod_modEq p 24).of_dvd (show 6 ∣ 24 by decide)
  have hp : (p % 24).Coprime 6 := by
    rwa [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq]
  have hs : ∀ x : ZMod 24, x.val.Coprime 6 → x ^ 2 = 1 := by decide
  have h := hs (p : ZMod 24) (by simpa only [ZMod.val_natCast] using hp)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, h, mul_one,
    ZMod.natCast_eq_natCast_iff]

private theorem split_div_sq_iff {d p : ℕ} (hc : p.Coprime 6) (h : p ^ 2 ∣ d) :
    d / p ^ 2 ≡ 23 [MOD 24] ↔ d ≡ 23 [MOD 24] := by
  rw [← split_mul_sq_iff (d := d / p ^ 2) hc, Nat.div_mul_cancel h]

theorem signedHeckeCoeff_levelSixFaberTraceFunction (p : ℕ) [Fact p.Prime]
    (hc : p.Coprime 6) (c : ℂ) (m : ℕ) :
    signedHeckeCoeff p (levelSixFaberTraceFunction c m) =
      levelSixFaberTraceFunction c (m * p) +
        if p ∣ m then (p : ℂ) • levelSixFaberTraceFunction c (m / p) else 0 := by
  have hp : p.Prime := Fact.out
  funext d
  rw [Pi.add_apply, signedHeckeCoeff, coeffAtQuotient, ite_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  obtain hd | hd := le_or_gt d 0
  · have hm : d * (p : ℤ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)
    have hq : d / (p : ℤ) ^ 2 ≤ 0 := by
      have hs : 0 < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) _
      by_contra! hn
      exact hd.not_gt ((mul_pos hn hs).trans_le (Int.ediv_mul_le _ hs.ne'))
    simp only [levelSixFaberTraceFunction, Int.toNat_of_nonpos hd, Int.toNat_of_nonpos hm,
      Int.toNat_of_nonpos hq, lt_self_iff_false, false_and, dite_false, ite_self, mul_zero,
      add_zero]
  · lift d to ℕ using hd.le
    have hd' : 0 < d := by exact_mod_cast hd
    have hu : (d : ℤ) * (p : ℤ) ^ 2 = ((d * p ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    have hdiv : ((p : ℤ) ^ 2 ∣ (d : ℤ)) ↔ p ^ 2 ∣ d := by exact_mod_cast Iff.rfl
    have hquot : (d : ℤ) / (p : ℤ) ^ 2 = ((d / p ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [hu, hdiv, hquot]
    by_cases hD : d ≡ 23 [MOD 24]
    · have hU := (split_mul_sq_iff hc).mpr hD
      rw [levelSixFaberTraceFunction_natCast (Nat.mul_pos hd' (pow_pos hp.pos 2)) hU,
        levelSixFaberTraceFunction_natCast hd' hD, levelSixFaberTraceFunction_natCast hd' hD]
      have hrec := congrArg (fun x : ℂ ↦ c * x) (levelSixFaberWeightedTrace_prime
        (m := m) hd' hD hc).symm
      by_cases hl : p ^ 2 ∣ d
      · have hL := (split_div_sq_iff hc hl).mpr hD
        rw [ite_eq_left hl,
          levelSixFaberTraceFunction_natCast (levelSixHeckeLowerDiscriminant_pos hd' hp.pos hl) hL]
        rw [dite_eq_left hl] at hrec
        by_cases hpm : p ∣ m
        · simp only [ite_eq_left hpm,
            levelSixFaberTraceFunction_natCast hd' hD] at *
          linear_combination hrec
        · simp only [ite_eq_right hpm, add_zero] at *
          linear_combination hrec
      · rw [ite_eq_right hl, mul_zero, add_zero] at *
        rw [dite_eq_right hl] at hrec
        by_cases hpm : p ∣ m
        · simp only [ite_eq_left hpm,
            levelSixFaberTraceFunction_natCast hd' hD, add_zero] at *
          linear_combination hrec
        · simp only [ite_eq_right hpm, add_zero] at *
          linear_combination hrec
    · have hU : ¬ d * p ^ 2 ≡ 23 [MOD 24] := fun h ↦ hD ((split_mul_sq_iff hc).mp h)
      simp only [levelSixFaberTraceFunction, Int.toNat_natCast, hD, hU, and_false, dite_false,
        mul_zero, zero_add]
      by_cases hl : p ^ 2 ∣ d
      · have hL : ¬ d / p ^ 2 ≡ 23 [MOD 24] := fun h ↦ hD ((split_div_sq_iff hc hl).mp h)
        simp only [hl, hL, and_false, dite_false, mul_zero, ite_self]
      · simp only [hl, ite_false, mul_zero, ite_self]

theorem primes_in_sorted_factors (m : ℕ) :
    ∀ _p ∈ m.primeFactors.sort (· ≤ ·), _p.Prime :=
  fun _p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)

/-- The factorized good-prime action on the first actual Faber row gives the
actual row indexed by `m`. This result does not use a Jacobi comparison. -/
theorem signedHeckeProduct_levelSixFaberTraceFunction {m : ℕ} (hm : m ≠ 0)
    (hc : m.Coprime 6) (c : ℂ) :
    signedHeckeProduct m.factorization (m.primeFactors.sort (· ≤ ·))
      (primes_in_sorted_factors m) (levelSixFaberTraceFunction c 1) =
        levelSixFaberTraceFunction c m := by
  rw [signedHeckeProduct_eq_of_faberRecurrence _ _ _ _ (m.primeFactors.sort_nodup _) (fun p hp ↦ by
      let : Fact p.Prime := ⟨primes_in_sorted_factors m p hp⟩
      exact signedHeckeCoeff_levelSixFaberTraceFunction p
        (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp hp))) c),
    heckePrimePowerIndex_sort hm]

/-- At a split discriminant the extended projective stabilizers are trivial,
so the weighted trace is the ordinary sum over the actual orbit type. -/
theorem levelSixFaberWeightedTrace_eq_sum_of_split {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (n : ℕ) :
    letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
    letI : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
    levelSixFaberWeightedTrace hd n =
      ∑ Q : LevelSixCMOrbit hd, (levelSixFaber ℂ n).eval (levelSixCMOrbitJ hd Q) := by
  unfold levelSixFaberWeightedTrace levelSixWeightedTrace
  apply Finset.sum_congr rfl
  intro Q _
  have hS : levelSixCMOrbitStabilizerCard hd Q = 1 := by
    refine Quotient.inductionOn Q ?_
    intro R
    exact card_levelSixCMStabilizer_split hd hD R
  rw [hS, Nat.cast_one, div_one]

end NewmanParity
