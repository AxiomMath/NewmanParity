module

public import NewmanParity.AdmissibilityForm
public import NewmanParity.Indicators
public import NewmanParity.PowerSeriesAnalyticSum
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.Ring

/-!
# Integral expansions of the admissibility form

The normalized combination of three `E₂` terms has constant term zero and
coefficient `σ₁(n) - 4σ₁(n/2) + 3σ₁(n/3)` with a nonintegral argument omitted.
This is a coefficient identity for the actual holomorphic level-`6D` form.
-/

public section

open UpperHalfPlane EisensteinSeries Function PowerSeries Complex
open scoped ArithmeticFunction.sigma BigOperators MatrixGroups

namespace NewmanParity

/-- The integral divisor-sum series with zero constant term. -/
@[expose] noncomputable def sigmaOneSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (σ 1 n : ℤ)

/-- The integral normalized weight-two quasi-Eisenstein series. -/
noncomputable def E2SeriesInt : PowerSeries ℤ := 1 - C 24 * sigmaOneSeries

/-- The integral width-one expansion of the admissibility lift at base level six. -/
@[expose] noncomputable def admissibilityEisensteinSeries : PowerSeries ℤ :=
  sigmaOneSeries - C 4 * sigmaOneSeries.expand 2 (by decide) +
    C 3 * sigmaOneSeries.expand 3 (by decide)

private theorem divisor_pos {d D : ℕ} (h : d ∈ D.divisors) : 0 < d :=
  Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h) (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)

/-- The integral width-one expansion of the level-`6D` admissibility sum. -/
noncomputable def admissibilityEisensteinSeriesAt (D : ℕ) : PowerSeries ℤ :=
  ∑ d : D.divisors, admissibilityEisensteinSeries.expand d (divisor_pos d.property).ne'

private theorem hasSum_one (q : ℂ) : PowerSeriesHasSum (1 : PowerSeries ℂ) q 1 := by
  refine (hasSum_ite_eq 0 (1 : ℂ) _).congr_fun fun n ↦ ?_
  by_cases hn : n = 0 <;> simp [hn]

/-- The integral quasimodular expansion sums to the actual `E₂` function. -/
theorem hasSum_E2SeriesInt (z : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ) E2SeriesInt)
      (Periodic.qParam 1 z) (E2 z) := by
  refine (hasSum_qExpansion_E2 (z := z)).congr_fun fun n ↦ ?_
  simp only [E2SeriesInt, map_sub, map_mul, map_one, map_ofNat, coeff_one,
    sigmaOneSeries, Periodic.qParam, ofReal_one, div_one, smul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, neg_mul]

/-- The actual analytic divisor-sum series is `(1−E₂)/24` at infinity. -/
theorem hasSum_sigmaOneSeries (z : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ) sigmaOneSeries)
      (Periodic.qParam 1 z) ((1 - E2 z) / 24) := by
  have h := ((hasSum_one (Periodic.qParam 1 z)).sub (hasSum_E2SeriesInt z)).C_mul
    ((24 : ℂ)⁻¹)
  convert h using 1
  · rw [E2SeriesInt, map_sub, map_one, map_mul, PowerSeries.map_C, map_ofNat,
      sub_sub_cancel, ← mul_assoc, ← map_mul]
    norm_num
  · ring

private theorem qParam_scale (d : ℕ) (hd : 0 < d) (z : ℍ) :
    Periodic.qParam 1 (scalePoint d hd z : ℂ) = (Periodic.qParam 1 (z : ℂ)) ^ d := by
  rw [coe_scalePoint, Periodic.qParam, Periodic.qParam, ← exp_natCast_mul]
  congr 1
  ring

/-- The integral expansion of `2E₂(2z) − E₂(z)`. -/
noncomputable def traceConstantEisensteinSeries : PowerSeries ℤ :=
  C 2 * E2SeriesInt.expand 2 (by decide) - E2SeriesInt

/-- The width-one expansion of the actual constant correction. -/
theorem map_traceConstantEisensteinSeries_complex (N : ℕ) [NeZero N] (hN : 2 ∣ N) :
    PowerSeries.map (Int.castRingHom ℂ) traceConstantEisensteinSeries =
      qExpansion 1 (traceConstantEisensteinForm N hN) := by
  have hper : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := traceConstantEisensteinForm N hN)
    (c := fun i ↦ (PowerSeries.map (Int.castRingHom ℂ) traceConstantEisensteinSeries).coeff i)
    one_pos hper ?_ n
  intro z
  have h := hasSum_E2SeriesInt (scalePoint 2 (by decide) z)
  rw [qParam_scale] at h
  have he := ((h.expand (by decide : 2 ≠ 0)).C_mul 2).sub (hasSum_E2SeriesInt z)
  unfold PowerSeriesHasSum at he
  have hz : scalePoint 1 (by decide) z = z := by
    ext
    simp [coe_scalePoint]
  simpa only [traceConstantEisensteinSeries, map_sub, map_mul, PowerSeries.map_C,
    PowerSeries.map_expand, Int.coe_castRingHom, Int.cast_ofNat, traceConstantEisensteinForm_apply,
    scaledE2, Nat.cast_ofNat, Nat.cast_one, one_mul, hz, smul_eq_mul] using he

/-- The integral lift of the constant correction reduces to one. -/
@[simp] theorem map_traceConstantEisensteinSeries_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) traceConstantEisensteinSeries = 1 := by
  have he : PowerSeries.map (Int.castRingHom (ZMod 2)) E2SeriesInt = 1 := by
    simp only [E2SeriesInt, map_sub, map_mul, map_one, PowerSeries.map_C]
    rw [show (Int.castRingHom (ZMod 2)) 24 = 0 by decide, map_zero, zero_mul, sub_zero]
  simp only [traceConstantEisensteinSeries, map_sub, map_mul, PowerSeries.map_C,
    PowerSeries.map_expand, he]
  rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, map_zero, zero_mul, zero_sub]
  ext n
  simp [PowerSeries.coeff_one, apply_ite]

private theorem hasSum_admissibilityEisensteinSeriesAt_term (D : ℕ) [NeZero D]
    (d : ℕ) (hd : 0 < d) (hdiv : d ∣ D) (z : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ)
        (admissibilityEisensteinSeries.expand d hd.ne')) (Periodic.qParam 1 z)
      (admissibilityEisensteinTerm D d hd hdiv z) := by
  let q := Periodic.qParam 1 (z : ℂ)
  have h (j : ℕ) (hj : 0 < j) : PowerSeriesHasSum
      ((PowerSeries.map (Int.castRingHom ℂ) sigmaOneSeries).expand j hj.ne') q
      ((1 - E2 (scalePoint j hj z)) / 24) := by
    have hm := hasSum_sigmaOneSeries (scalePoint j hj z)
    rw [qParam_scale] at hm
    exact hm.expand hj.ne'
  have h₂ (j : ℕ) (hj : 0 < j) : PowerSeriesHasSum
      (((PowerSeries.map (Int.castRingHom ℂ) sigmaOneSeries).expand j hj.ne').expand d hd.ne')
      q ((1 - E2 (scalePoint (j*d) (by positivity) z)) / 24) := by
    rw [← PowerSeries.expand_mul]
    have hh : (scalePoint (j*d) (by positivity) z : ℍ) =
        scalePoint (d*j) (by positivity) z := by
      ext
      simp only [coe_scalePoint, Nat.mul_comm j d]
    rw [hh]
    exact h (d*j) (by positivity)
  have hs := ((h d hd).sub ((h₂ 2 (by decide)).C_mul 4)).add ((h₂ 3 (by decide)).C_mul 3)
  convert hs using 1
  · simp only [admissibilityEisensteinSeries, PowerSeries.map_expand, map_add, map_sub, map_mul,
      map_ofNat]
  · rw [admissibilityEisensteinTerm_apply]
    ring

/-- The integral divisor series gives the actual width-one expansion of `E_D`. -/
theorem map_admissibilityEisensteinSeriesAt_complex (D : ℕ) [NeZero D] :
    PowerSeries.map (Int.castRingHom ℂ) (admissibilityEisensteinSeriesAt D) =
      qExpansion 1 (admissibilityEisensteinForm D) := by
  have hper : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 (6 * D) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := admissibilityEisensteinForm D)
    (c := fun j ↦ (PowerSeries.map (Int.castRingHom ℂ) (admissibilityEisensteinSeriesAt D)).coeff j)
    one_pos hper ?_ n
  intro z
  have hs := PowerSeriesHasSum.sum (ι := D.divisors) Finset.univ (fun d _ ↦
    hasSum_admissibilityEisensteinSeriesAt_term D d (divisor_pos d.property)
      (Nat.dvd_of_mem_divisors d.property) z)
  simpa only [PowerSeriesHasSum, admissibilityEisensteinSeriesAt, map_sum,
    admissibilityEisensteinForm_apply, smul_eq_mul] using hs

private theorem sigma_one_cast_zmod_two (n : ℕ) :
    (σ 1 n : ZMod 2) = ((n.divisors.filter Odd).card : ZMod 2) := by
  rw [ArithmeticFunction.sigma_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pow_one]
  by_cases hm : Odd m
  · simp only [hm, ite_true, Nat.cast_one]
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (ZMod.natCast_ne_zero_iff_odd.mpr hm)
  · simp only [hm, ite_false]
    exact not_ne_iff.mp (mt ZMod.natCast_ne_zero_iff_odd.mp hm)

private theorem card_odd_divisors_three (n : ℕ) :
    ((n.divisors.filter Odd).filter (fun m ↦ 3 ∣ m)).card =
      if 3 ∣ n then ((n / 3).divisors.filter Odd).card else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases h₃ : 3 ∣ n
  · rw [ite_eq_left h₃]
    let e : ℕ ↪ ℕ := ⟨fun m ↦ m * 3, fun _ _ h ↦ by dsimp at h; omega⟩
    have he : ((n / 3).divisors.filter Odd).map e =
        (n.divisors.filter Odd).filter (fun m ↦ 3 ∣ m) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨a, ⟨⟨had, _⟩, ha⟩, rfl⟩
        change ((a * 3 ∣ n ∧ n ≠ 0) ∧ Odd (a * 3)) ∧ 3 ∣ a * 3
        refine ⟨⟨⟨?_, hn⟩, ha.mul (by decide)⟩, ?_⟩
        · simpa only [Nat.mul_comm a] using (Nat.dvd_div_iff_mul_dvd h₃).mp had
        · exact dvd_mul_left _ _
      · rintro ⟨⟨⟨hmd, _⟩, hm⟩, hm₃⟩
        refine ⟨m / 3, ⟨⟨(Nat.dvd_div_iff_mul_dvd h₃).mpr ?_,
            (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h₃) (by decide)).ne'⟩,
          hm.of_dvd_nat (Nat.div_dvd_of_dvd hm₃)⟩, ?_⟩
        · simpa only [Nat.mul_comm 3, Nat.div_mul_cancel hm₃] using hmd
        · exact Nat.div_mul_cancel hm₃
    rw [← he, Finset.card_map]
  · rw [ite_eq_right h₃, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    simp only [Finset.mem_filter, Nat.mem_divisors] at hm
    exact h₃ (hm.2.trans hm.1.1.1)

private theorem odd_divisors_not_three (n : ℕ) :
    (n.divisors.filter Odd).filter (fun m ↦ ¬3 ∣ m) = n.divisors.filter (fun m ↦ m.Coprime 6) := by
  have h (m : ℕ) : m.Coprime 6 ↔ Odd m ∧ ¬3 ∣ m := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := m),
      Nat.coprime_comm (n := m), Nat.prime_two.coprime_iff_not_dvd,
      Nat.prime_three.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
  ext m
  simp only [Finset.mem_filter, h, and_assoc]

/-- Modulo two the normalized `E₂` combination counts divisors coprime to six.
Among the odd divisors the `q³` correction cancels precisely the multiples of three. -/
theorem map_admissibilityEisensteinSeries_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) admissibilityEisensteinSeries =
      admissibilitySeries := by
  have hσ (m : ℕ) :
      (PowerSeries.map (Int.castRingHom (ZMod 2)) sigmaOneSeries).coeff m =
        ((m.divisors.filter Odd).card : ZMod 2) := by
    rw [coeff_map, sigmaOneSeries, coeff_mk]
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using sigma_one_cast_zmod_two m
  ext n
  simp only [admissibilityEisensteinSeries, map_sub, map_add, map_mul, PowerSeries.map_C,
    PowerSeries.map_expand, Int.coe_castRingHom, Int.cast_ofNat, coeff_C_mul, coeff_expand, hσ,
    coeff_admissibilitySeries_eq_card]
  rw [show (4 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide, zero_mul, sub_zero, one_mul]
  have h := Finset.card_filter_add_card_filter_not (s := n.divisors.filter Odd) (p := fun m ↦ 3 ∣ m)
  rw [odd_divisors_not_three, card_odd_divisors_three] at h
  have hz := congrArg (Nat.cast : ℕ → ZMod 2) h
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero] at hz
  rw [← hz]
  exact (by decide : ∀ a b : ZMod 2, a + b + a = b) _ _

/-- The binary reduction of the actual width-one expansion at level `6D`. -/
theorem map_admissibilityEisensteinSeriesAt_modTwo (D : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (admissibilityEisensteinSeriesAt D) =
      ∑ d ∈ D.divisors, dilate d admissibilitySeries := by
  calc
    _ = ∑ d : D.divisors, dilate d admissibilitySeries := by
      rw [admissibilityEisensteinSeriesAt, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [PowerSeries.map_expand, map_admissibilityEisensteinSeries_modTwo,
        dilate_eq_expand (divisor_pos d.property).ne']
    _ = _ := Finset.sum_attach D.divisors (fun d ↦ dilate d admissibilitySeries)

end NewmanParity
