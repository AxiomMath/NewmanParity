module

public import NewmanParity.AdmissibilityFormExpansion
public import NewmanParity.CosetSlashExpansion
public import NewmanParity.CyclotomicCuspRing
import Mathlib.Tactic.FieldSimp

/-!
# Coefficient denominators at the admissibility cusps

At a cusp, an affine determinant factorization puts each normalized `E₂`
term into the common width-`6D` parameter, with a cyclotomic phase and one
rational scalar. Its anomalous term is independent of the scale, hence
cancels in the admissibility combination.
-/

public section

open Function Complex UpperHalfPlane ModularForm ModularGroup EisensteinSeries PowerSeries
open scoped MatrixGroups ModularForm Real BigOperators

namespace NewmanParity

/-- The affine cusp coordinate is a cyclotomic phase times a power of the common parameter. -/
theorem affine_cusp_qParam {N : ℕ} (hN : 0 < N) {a b d : ℤ} {e : ℕ}
    (ha : 0 < a) (hd : 0 < d) (hde : d * (e : ℤ) = N)
    (z w : ℍ) (hw : (w : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ)) :
    Periodic.qParam 1 (w : ℂ) =
      integralCuspPhase N ^ (b * (e : ℤ)) * Periodic.qParam N (z : ℂ) ^ (a.toNat * e) := by
  rw [hw, integralCuspPhase, Periodic.qParam, Periodic.qParam, ← exp_intCast_mul,
    ← exp_natCast_mul, ← exp_add]
  congr 1
  have hac : (a.toNat : ℂ) = (a : ℂ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
  have hprod : (d : ℂ) * (e : ℂ) = (N : ℂ) := by exact_mod_cast hde
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  rw [hac, div_one]
  field_simp [hdc, hNc]
  rw [← hprod]
  ring

/-- Rescaling a power series commutes with extension of coefficients. -/
theorem map_rescale_series {A : Type*} [CommRing A] (c : A →+* ℂ) (u : A)
    (P : PowerSeries A) :
    PowerSeries.map c (PowerSeries.rescale u P) =
      PowerSeries.rescale (c u) (PowerSeries.map c P) := by
  ext n
  simp only [coeff_map, coeff_rescale, map_mul, map_pow]

/-- Extending integer coefficients through a coefficient ring gives their
usual complex values. -/
theorem map_int_series {A : Type*} [CommRing A] (c : A →+* ℂ) (P : PowerSeries ℤ) :
    PowerSeries.map c (PowerSeries.map (Int.castRingHom A) P) =
      PowerSeries.map (Int.castRingHom ℂ) P := by
  change ((PowerSeries.map c).comp (PowerSeries.map (Int.castRingHom A))) P = _
  rw [← PowerSeries.map_comp]
  congr 2
  ext n
  simp

private theorem exists_scaledE2_cusp_series {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) {N : ℕ} (hζ : c (ζ : A) = integralCuspPhase N) (hN : 0 < N)
    (n : ℕ) (hn : 0 < n) (hnN : n ∣ N) (γ : SL(2, ℤ)) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A, ∀ z : ℍ,
      PowerSeriesHasSum (PowerSeries.map c T) (Periodic.qParam N z)
        ((B : ℂ) * ((scaledE2 n hn ∣[(2 : ℤ)] γ) z + scaledE2SlashCorrection γ z)) := by
  obtain ⟨δ, a, b, d, w, ha, hd, had, _, hw, hs, hj, hc⟩ :=
    scalePoint_cusp_factor_affine_with_entry n hn γ
  have had' : a.toNat * d.toNat = n := by
    exact_mod_cast (show (a.toNat : ℤ) * (d.toNat : ℤ) = (n : ℤ) by
      rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le, had])
  have hdN : d.toNat ∣ N := Dvd.dvd.trans ⟨a.toNat, by rw [← had', Nat.mul_comm]⟩ hnN
  let e := N / d.toNat
  have he : d.toNat * e = N := Nat.mul_div_cancel' hdN
  have he' : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at he
    exact hN.ne' he.symm
  have hde : d * (e : ℤ) = N := by
    have h : (d.toNat : ℤ) * (e : ℤ) = (N : ℤ) := by exact_mod_cast he
    rwa [Int.toNat_of_nonneg hd.le] at h
  let u := ζ ^ (b * (e : ℤ))
  have hu : c (u : A) = integralCuspPhase N ^ (b * (e : ℤ)) := by
    change (↑(Units.map c.toMonoidHom (ζ ^ (b * (e : ℤ)))) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    change (c (ζ : A)) ^ (b * (e : ℤ)) = _
    rw [hζ]
  let k := a.toNat * e
  have hk : k ≠ 0 := (Nat.mul_pos (by omega : 0 < a.toNat) he').ne'
  let T := (PowerSeries.rescale (u : A)
    (PowerSeries.map (Int.castRingHom A) E2SeriesInt)).expand k hk
  refine ⟨d.toNat ^ 2, pow_pos (by omega) _, C (n : A) * T, fun z ↦ ?_⟩
  have hq := affine_cusp_qParam hN ha hd hde z (w z) (hw z)
  rw [← hu] at hq
  have h := hasSum_E2SeriesInt (w z)
  rw [hq] at h
  have hT : PowerSeriesHasSum (PowerSeries.map c T) (Periodic.qParam N z) (E2 (w z)) := by
    simpa only [T, PowerSeries.map_expand, map_rescale_series, map_int_series]
      using h.rescale.expand hk
  rw [map_mul, PowerSeries.map_C, map_natCast,
    scaledE2_affine_slash n hn γ δ w hd had hs hj hc, sub_add_cancel]
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcast : (d.toNat : ℂ) = (d : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hd.le
  convert hT.C_mul (n : ℂ) using 1
  rw [Nat.cast_pow, hcast]
  field_simp [hdc]

private theorem exists_admissibilityEisensteinTerm_cusp_series {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) {D : ℕ} [NeZero D] (hζ : c (ζ : A) = integralCuspPhase (6 * D))
    (d : ℕ) (hd : 0 < d) (hdiv : d ∣ D) (γ : SL(2, ℤ)) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A, ∀ z : ℍ,
      PowerSeriesHasSum (PowerSeries.map c T) (Periodic.qParam (6 * D : ℕ) z)
        ((B : ℂ) * ((admissibilityEisensteinTerm D d hd hdiv : ℍ → ℂ) ∣[(2 : ℤ)] γ) z) := by
  have hN : 0 < 6 * D := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne D))
  have hN1 : d ∣ 6 * D := hdiv.trans (dvd_mul_left _ _)
  obtain ⟨B₁, hB₁, T₁, h₁⟩ := exists_scaledE2_cusp_series c ζ hζ hN d hd hN1 γ
  obtain ⟨B₂, hB₂, T₂, h₂⟩ := exists_scaledE2_cusp_series c ζ hζ hN (2*d) (by positivity)
    (Nat.mul_dvd_mul (by decide) hdiv) γ
  obtain ⟨B₃, hB₃, T₃, h₃⟩ := exists_scaledE2_cusp_series c ζ hζ hN (3*d) (by positivity)
    (Nat.mul_dvd_mul (by decide) hdiv) γ
  refine ⟨24 * d * (B₁ * B₂ * B₃), by positivity,
    C (-(B₂ * B₃ : A)) * T₁ + C (2 * B₁ * B₃ : A) * T₂ - C (B₁ * B₂ : A) * T₃,
    fun z ↦ ?_⟩
  simp only [map_add, map_sub, map_mul, map_neg, map_natCast, map_ofNat]
  have h := (((h₁ z).C_mul (-(B₂ * B₃ : ℂ))).add ((h₂ z).C_mul (2 * B₁ * B₃ : ℂ))).sub
    ((h₃ z).C_mul (B₁ * B₂ : ℂ))
  convert h using 1
  · simp only [map_neg, map_mul, map_natCast, map_ofNat]
  · rw [admissibilityEisensteinTerm_slash]
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp [hdc]
    ring

private theorem exists_sum_cusp_series {A ι : Type*} [CommRing A] (c : A →+* ℂ)
    (s : Finset ι) (q : ℍ → ℂ) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A, ∀ z : ℍ,
      PowerSeriesHasSum (PowerSeries.map c T) (q z) ((B : ℂ) * f i z)) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A, ∀ z : ℍ,
      PowerSeriesHasSum (PowerSeries.map c T) (q z) ((B : ℂ) * ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, 0, fun z ↦ ?_⟩
    simp only [map_zero, Finset.sum_empty, mul_zero, PowerSeriesHasSum, zero_mul]
    exact hasSum_zero
  | insert i s hi ih =>
    obtain ⟨b, hb, T, hT⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b', hb', T', hT'⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨b * b', Nat.mul_pos hb hb', C (b' : A) * T + C (b : A) * T', fun z ↦ ?_⟩
    simp only [Finset.sum_insert hi, map_add, map_mul, map_natCast]
    have hz := ((hT z).C_mul (b' : ℂ)).add ((hT' z).C_mul (b : ℂ))
    convert hz using 1
    · simp only [map_natCast]
    · push_cast
      ring

/-- One positive rational integer clears every coefficient of any fixed cusp
translate of the actual admissibility Eisenstein form. The coefficient ring
need only lift the common cyclotomic phase as a unit. -/
theorem exists_admissibilityEisenstein_cuspLift {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) {D : ℕ} [NeZero D] (hζ : c (ζ : A) = integralCuspPhase (6 * D))
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 (6 * D)) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A,
      PowerSeries.map c T = (B : ℂ) • qExpansion (6 * D : ℕ)
        (cosetSlash (CongruenceSubgroup.Gamma0 (6 * D)) (admissibilityEisensteinForm D) q) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  let γ := g⁻¹
  have hN : 0 < 6 * D := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne D))
  let _ : NeZero (6 * D) := ⟨hN.ne'⟩
  let _ := CongruenceSubgroup.Gamma_normal (6 * D)
  let F := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 (6 * D))
    (admissibilityEisensteinForm D) (QuotientGroup.mk g)
  let f (d : D.divisors) : ℍ → ℂ :=
    (admissibilityEisensteinTerm D d
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property)
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2))
      (Nat.dvd_of_mem_divisors d.property) : ℍ → ℂ) ∣[(2 : ℤ)] γ
  have h (d : D.divisors) (_ : d ∈ Finset.univ) := exists_admissibilityEisensteinTerm_cusp_series
    c ζ hζ d
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property)
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2))
      (Nat.dvd_of_mem_divisors d.property) γ
  obtain ⟨B, hB, T, hT⟩ := exists_sum_cusp_series c Finset.univ
    (fun z ↦ Periodic.qParam (6 * D : ℕ) z) f h
  refine ⟨B, hB, T, ?_⟩
  have hN' : 0 < ((6 * D : ℕ) : ℝ) := by exact_mod_cast hN
  have hper : ((6 * D : ℕ) : ℝ) ∈
      (CongruenceSubgroup.Gamma (6 * D) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  change PowerSeries.map c T = (B : ℂ) • qExpansion (6 * D : ℕ) F
  rw [← ModularForm.qExpansion_smul hN' hper]
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := (B : ℂ) • F)
    (c := fun j ↦ (PowerSeries.map c T).coeff j) hN' hper ?_ n
  intro z
  have hz : ((B : ℂ) • F) z = (B : ℂ) * ∑ d : D.divisors, f d z := by
    change (B : ℂ) * cosetSlash _ (admissibilityEisensteinForm D) (QuotientGroup.mk g) z =
      (B : ℂ) * ∑ d : D.divisors, f d z
    rw [cosetSlash_mk, SL_slash_apply, admissibilityEisensteinForm_apply, Finset.sum_mul]
    simp only [f, SL_slash_apply]
    rfl
  rw [hz]
  exact hT z

/-- The actual admissibility form has bounded denominators at every cusp in
the principal cyclotomic coefficient ring above two. -/
theorem exists_admissibilityEisenstein_cuspLift_cyclotomic (D : ℕ) [NeZero D]
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 (6 * D)) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries (CyclotomicCuspRing.A (6 * D)),
      PowerSeries.map (CyclotomicCuspRing.embed (6 * D)) T =
        (B : ℂ) • qExpansion (6 * D : ℕ)
          (cosetSlash (CongruenceSubgroup.Gamma0 (6 * D)) (admissibilityEisensteinForm D) q) :=
  exists_admissibilityEisenstein_cuspLift (CyclotomicCuspRing.embed (6 * D))
    (CyclotomicCuspRing.phase (6 * D)) (CyclotomicCuspRing.embed_phase (6 * D)) q

/-- After a positive denominator is cleared, the constant correction has
coefficients in the common cyclotomic cusp ring. The two `E₂` anomaly
terms cancel before forming its expansion. -/
theorem exists_traceConstantEisenstein_cuspLift {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) {N : ℕ} [NeZero N] (hζ : c (ζ : A) = integralCuspPhase N)
    (h₂N : 2 ∣ N) (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :
    ∃ B : ℕ, 0 < B ∧ ∃ T : PowerSeries A,
      PowerSeries.map c T = (B : ℂ) • qExpansion (N : ℝ)
        (cosetSlash (CongruenceSubgroup.Gamma0 N) (traceConstantEisensteinForm N h₂N) q) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  let γ := g⁻¹
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let _ := CongruenceSubgroup.Gamma_normal N
  let F := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 N)
    (traceConstantEisensteinForm N h₂N) (QuotientGroup.mk g)
  obtain ⟨b₁, hb₁, T₁, h₁⟩ := exists_scaledE2_cusp_series c ζ hζ hN 1 one_pos (one_dvd N) γ
  obtain ⟨b₂, hb₂, T₂, h₂⟩ := exists_scaledE2_cusp_series c ζ hζ hN 2 (by decide) h₂N γ
  let T : PowerSeries A := C (b₁ : A) * T₂ - C (b₂ : A) * T₁
  refine ⟨b₁ * b₂, Nat.mul_pos hb₁ hb₂, T, ?_⟩
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hper : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  change PowerSeries.map c T = ((b₁ * b₂ : ℕ) : ℂ) • qExpansion (N : ℝ) F
  rw [← ModularForm.qExpansion_smul hN' hper]
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := ((b₁ * b₂ : ℕ) : ℂ) • F)
    (c := fun i ↦ (PowerSeries.map c T).coeff i) hN' hper ?_ n
  intro z
  have hs := ((h₂ z).C_mul b₁).sub ((h₁ z).C_mul b₂)
  have hf : (((b₁ * b₂ : ℕ) : ℂ) • F) z =
      ((b₁ * b₂ : ℕ) : ℂ) * (((traceConstantEisensteinForm N h₂N : ℍ → ℂ)
        ∣[(2 : ℤ)] γ) z) := by
    change _ = ((b₁ * b₂ : ℕ) : ℂ) * _
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ * cosetSlash _ _ (QuotientGroup.mk g) z = _
    rw [cosetSlash_mk]
  rw [hf, traceConstantEisensteinForm_slash, Nat.cast_mul]
  have he := show PowerSeriesHasSum (PowerSeries.map c T) (Periodic.qParam (N : ℝ) z)
      ((b₁ : ℂ) * (b₂ : ℂ) *
        ((scaledE2 2 (by decide) ∣[(2 : ℤ)] γ) z -
          (scaledE2 1 (by decide) ∣[(2 : ℤ)] γ) z)) from by
    convert hs using 1
    · simp only [T, map_sub, map_mul, PowerSeries.map_C, map_natCast]
    · ring
  simpa only [PowerSeriesHasSum, smul_eq_mul] using he

end NewmanParity
