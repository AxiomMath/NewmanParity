import NewmanParity.CMTraceCuspArithmetic
import NewmanParity.CongruenceIndex
import NewmanParity.CosetSlashSturm

/-!
# Sturm comparison for the corrected CM trace

The analytic difference is cleared by the classical Hilbert polynomial times
`Δ^h`. Its cusp coefficients all have bounded denominators in one cyclotomic
ring. The monic clearing factor does not change the order modulo two.
-/

open ModularForm UpperHalfPlane PowerSeries
open scoped MatrixGroups ModularForm ENat BigOperators

namespace NewmanParity

private theorem two_dvd_level (D : ℕ) : 2 ∣ 6 * D :=
  (by decide : 2 ∣ 6).trans (dvd_mul_right 6 D)

private noncomputable def restrictedClearingForm (D : ℕ) [NeZero D] :
    ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) (12 * (cmClassNumber D : ℤ)) where
  toFun := cmClearingForm D
  slash_action_eq' _ := by
    rintro ⟨g, _, rfl⟩
    exact SlashInvariantForm.slash_action_eqn (cmClearingForm D).toSlashInvariantForm _ ⟨g, rfl⟩
  holo' := (cmClearingForm D).holo'
  bdd_at_cusps' hc := by
    apply (cmClearingForm D).bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

/-- The actual cleared trace corrected by the admissibility series and by a
weight-two form whose reduction is the class-number constant. -/
noncomputable def cmClearedComparisonForm {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) (12 * (cmClassNumber D : ℤ) + 2) :=
  let _ : NeZero D := ⟨hd.ne'⟩
  cmClearedTraceForm hd hD hsq + (restrictedClearingForm D).mul
    (admissibilityEisensteinForm D -
      (cmClassNumber D : ℂ) • traceConstantEisensteinForm (6 * D) (two_dvd_level D))

/-- The integer series before multiplying by the Hilbert clearing factor. -/
noncomputable def cmTraceComparisonSeriesInt {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) : PowerSeries ℤ :=
  cmTraceSeriesInt hd hD hsq +
    (admissibilityEisensteinSeriesAt D - C (cmClassNumber D : ℤ) * traceConstantEisensteinSeries)

private theorem one_mem_strictPeriods_gamma0 (N : ℕ) [NeZero N] : (1 : ℝ) ∈
    (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples _

/-- The exact width-one expansion of the actual corrected, cleared form. -/
theorem qExpansion_cmClearedComparisonForm {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) : qExpansion 1 (cmClearedComparisonForm hd hD hsq) =
      PowerSeries.map (Int.castRingHom ℂ)
        (cmClearingSeriesInt hD hsq * cmTraceComparisonSeriesInt hd hD hsq) := by
  let _ : NeZero D := ⟨hd.ne'⟩
  have hper := one_mem_strictPeriods_gamma0 (6 * D)
  rw [cmClearedComparisonForm, FunLike.coe_add, ModularForm.qExpansion_add one_pos hper,
    ModularForm.qExpansion_mul one_pos hper, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos hper, qExpansion_cmClearedTraceForm,
    ← map_admissibilityEisensteinSeriesAt_complex, ← map_traceConstantEisensteinSeries_complex]
  change _ + qExpansion 1 (cmClearingForm D) * _ = _
  rw [← map_cmClearingSeriesInt_complex hD hsq, cmTraceComparisonSeriesInt]
  simp only [map_mul, map_add, map_sub, map_natCast,
    PowerSeries.smul_eq_C_mul, mul_add]

private theorem cosetSlash_cmClearedComparisonForm {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) [NeZero D]
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 (6 * D)) :
    cosetSlash _ (cmClearedComparisonForm hd hD hsq) q =
      cosetSlash _ (cmClearedTraceForm hd hD hsq) q + (cmClearingForm D : ℍ → ℂ) *
        (cosetSlash _ (admissibilityEisensteinForm D) q - (cmClassNumber D : ℂ) •
          cosetSlash _ (traceConstantEisensteinForm (6 * D) (two_dvd_level D)) q) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  simp only [cosetSlash_mk, cmClearedComparisonForm, FunLike.coe_add, ModularForm.coe_mul,
    FunLike.coe_sub, FunLike.coe_smul, SlashAction.add_slash, SlashAction.sub_slash,
    mul_slash_SL2, SL_smul_slash]
  have he : (restrictedClearingForm D : ℍ → ℂ) ∣[(12 * (cmClassNumber D : ℤ))] g⁻¹ =
      cmClearingForm D := by
    change (cmClearingForm D : ℍ → ℂ) ∣[(12 * (cmClassNumber D : ℤ))] g⁻¹ = _
    rw [SL_slash]
    exact SlashInvariantForm.slash_action_eqn (cmClearingForm D).toSlashInvariantForm _ ⟨g⁻¹, rfl⟩
  rw [he]

set_option maxHeartbeats 800000 in
-- The three translated modular forms and their coercions require extra elaboration.
/-- The exact corrected, cleared form has bounded denominators at every cusp,
in the common local cyclotomic coefficient ring above two. -/
theorem exists_cmClearedComparisonForm_cuspLift {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D)
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 (6 * D)) :
    ∃ b : ℂ, b ≠ 0 ∧ ∃ T : PowerSeries (CyclotomicCuspRing.A (6 * D)),
      PowerSeries.map (CyclotomicCuspRing.embed (6 * D)) T =
        b • qExpansion (6 * D : ℕ) (cosetSlash _ (cmClearedComparisonForm hd hD hsq) q) := by
  let N := 6 * D
  have hN : 0 < N := Nat.mul_pos (by decide : 0 < 6) hd
  let _ : NeZero D := ⟨hd.ne'⟩
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ := CongruenceSubgroup.Gamma_normal N
  let A := CyclotomicCuspRing.A N
  let c := CyclotomicCuspRing.embed N
  let ζ := CyclotomicCuspRing.phase N
  have hζ : c (ζ : A) = integralCuspPhase N := CyclotomicCuspRing.embed_phase N
  obtain ⟨w, hw, _, P, hP⟩ := exists_cmClearedTraceForm_cuspLift c ζ hd hD hsq hζ q
  obtain ⟨b₁, hb₁, E, hE⟩ := exists_admissibilityEisenstein_cuspLift_cyclotomic D q
  obtain ⟨b₂, hb₂, S, hS⟩ := exists_traceConstantEisenstein_cuspLift c ζ hζ (two_dvd_level D) q
  let Q := (PowerSeries.map (Int.castRingHom A) (cmClearingSeriesInt hD hsq)).expand N hN.ne'
  have hQ : PowerSeries.map c Q = qExpansion N (cmClearingForm D) := by
    dsimp only [Q]
    rw [PowerSeries.map_expand, map_int_series, map_cmClearingSeriesInt_complex hD hsq,
      ← qExpansion_nat_eq_expand one_mem_strictPeriods_SL _ N hN.ne']
  let T : PowerSeries A := C ((b₁ * b₂ : ℕ) : A) * P + Q *
    (C ((w * b₂ : ℕ) : A) * E - C ((w * b₁ * cmClassNumber D : ℕ) : A) * S)
  refine ⟨((w * b₁ * b₂ : ℕ) : ℂ),
    by exact_mod_cast (Nat.mul_pos (Nat.mul_pos hw hb₁) hb₂).ne', T, ?_⟩
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hper : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  let g := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 N)
    (cmClearedTraceForm hd hD hsq) q
  let e := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 N)
    (admissibilityEisensteinForm D) q
  let s := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 N)
    (traceConstantEisensteinForm (6 * D) (two_dvd_level D)) q
  let Q₀ : ModularForm (CongruenceSubgroup.Gamma N) (12 * (cmClassNumber D : ℤ)) :=
    { toFun := cmClearingForm D
      slash_action_eq' := by
        intro _ hg
        obtain ⟨g, _, rfl⟩ := hg
        exact SlashInvariantForm.slash_action_eqn
          (cmClearingForm D).toSlashInvariantForm _ ⟨g, rfl⟩
      holo' := (cmClearingForm D).holo'
      bdd_at_cusps' hc := by
        apply (cmClearingForm D).bdd_at_cusps'
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
        exact hc }
  have heq : cosetSlash _ (cmClearedComparisonForm hd hD hsq) q =
      ⇑(g + Q₀.mul (e - (cmClassNumber D : ℂ) • s)) :=
    cosetSlash_cmClearedComparisonForm hd hD hsq q
  change PowerSeries.map c E = (b₁ : ℂ) • qExpansion N e at hE
  change PowerSeries.map c S = (b₂ : ℂ) • qExpansion N s at hS
  change PowerSeries.map c P = (w : ℂ) • qExpansion N g at hP
  change PowerSeries.map c Q = qExpansion N Q₀ at hQ
  rw [heq, FunLike.coe_add, ModularForm.qExpansion_add hNR hper,
    ModularForm.qExpansion_mul hNR hper, FunLike.coe_sub,
    ModularForm.qExpansion_sub hNR hper, FunLike.coe_smul,
    ModularForm.qExpansion_smul hNR hper]
  change PowerSeries.map c T = _
  dsimp only [T]
  simp only [map_add, map_sub, map_mul, map_natCast, hP, hE, hS, hQ,
    PowerSeries.smul_eq_C_mul, Nat.cast_mul]
  ring

/-- In characteristic two the constant term correction subtracts the integer
class number, and the admissibility term is the actual sum of its dilates. -/
theorem map_cmTraceComparisonSeriesInt_modTwo {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceComparisonSeriesInt hd hD hsq) =
      -PowerSeries.map (Int.castRingHom (ZMod 2))
        (regularLogDerivative (normalizedTraceSeries (cmLevelSixClassPolynomialInt hd hD hsq))) +
        ∑ d ∈ D.divisors, dilate d admissibilitySeries := by
  rw [cmTraceComparisonSeriesInt, cmTraceSeriesInt, map_add, map_sub, map_sub, map_mul,
    map_natCast, PowerSeries.map_C, map_traceConstantEisensteinSeries_modTwo, mul_one,
    map_admissibilityEisensteinSeriesAt_modTwo]
  rw [show C ((Int.castRingHom (ZMod 2)) (cmClassNumber D : ℤ)) =
      (cmClassNumber D : PowerSeries (ZMod 2)) from by simp]
  ring

/-- If all binary coefficients of the actual unmultiplied difference vanish
through Ono's square-free cutoff, the entire difference vanishes. -/
theorem cmTraceComparisonSeries_sturm {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D)
    (hvanish : ∀ n ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1),
      (PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceComparisonSeriesInt hd hD hsq)).coeff n = 0) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceComparisonSeriesInt hd hD hsq) = 0 := by
  let N := 6 * D
  let _ : NeZero N := ⟨(Nat.mul_pos (by decide : 0 < 6) hd).ne'⟩
  let A := CyclotomicCuspRing.A N
  let c := CyclotomicCuspRing.embed N
  let ρ := CyclotomicCuspRing.reduce N
  let ι := CyclotomicCuspRing.fromBinary N
  let P := cmTraceComparisonSeriesInt hd hD hsq
  let T := cmClearingSeriesInt hD hsq
  let F := PowerSeries.map (Int.castRingHom A) (T * P)
  let U := PowerSeries.map (Int.castRingHom (ZMod 2)) P
  let k := 12 * cmClassNumber D + 2
  let B := k * ∏ p ∈ D.primeFactors, (p + 1)
  have hcF : PowerSeries.map c F = qExpansion 1 (cmClearedComparisonForm hd hD hsq) := by
    dsimp only [F, T, P]
    rw [map_int_series, qExpansion_cmClearedComparisonForm]
  have hred : PowerSeries.map ρ F =
      PowerSeries.map ι (U * PowerSeries.map (Int.castRingHom (ZMod 2)) T) := by
    dsimp only [F, U, ρ, ι, A]
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp, CyclotomicCuspRing.reduce_comp_int,
      PowerSeries.map_comp, RingHom.comp_apply, map_mul, mul_comm]
  have hord : (↑(B + 1) : ℕ∞) ≤ U.order := by
    apply PowerSeries.nat_le_order
    exact fun n hn ↦ hvanish n (Nat.lt_succ_iff.mp hn)
  have hcopy : (↑(B + 1) : ℕ∞) ≤ (PowerSeries.map ρ F).order := by
    rw [hred]
    apply le_trans _ (PowerSeries.le_order_map ι)
    rw [show T = polynomialClearingSeriesInt (cmHilbertClassPolynomialInt D hD hsq) from rfl,
      order_mul_map_polynomialClearingSeriesInt_modTwo (monic_cmHilbertClassPolynomialInt D hD hsq)]
    exact hord
  have hindex := gamma0_index_six_mul_le D hD hsq
  have hc : k * (CongruenceSubgroup.Gamma0 N).index / 12 ≤ B := by
    have hm := Nat.mul_le_mul_left k hindex
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 12)]
    calc
      k * (CongruenceSubgroup.Gamma0 N).index ≤ k * (12 * ∏ p ∈ D.primeFactors, (p + 1)) := hm
      _ = B * 12 := by simp only [B]; ring
      _ < (B + 1) * 12 := by omega
  have hw : (k : ℤ) = 12 * (cmClassNumber D : ℤ) + 2 := by simp [k]
  let f := ModularForm.mcast hw.symm (cmClearedComparisonForm hd hD hsq)
  have hF : PowerSeries.map c F = qExpansion 1 f := hcF
  have hbounded (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :
      ∃ b : ℂ, b ≠ 0 ∧ ∃ P : PowerSeries A,
        PowerSeries.map c P = b • qExpansion N (cosetSlash _ f q) := by
    obtain ⟨b, hb, Q, hQ⟩ := exists_cmClearedComparisonForm_cuspLift hd hD hsq q
    refine ⟨b, hb, Q, ?_⟩
    induction q using QuotientGroup.induction_on with | _ γ =>
    rw [cosetSlash_mk] at hQ ⊢
    have hf : (f : ℍ → ℂ) = cmClearedComparisonForm hd hD hsq := by
      funext z
      exact ModularForm.mcast_apply _ _ _ _
    rw [hf, hw]
    exact hQ
  have hlt : (↑(k * (CongruenceSubgroup.Gamma0 N).index / 12) : ℕ∞) < ↑(B + 1) := by
    exact_mod_cast Nat.lt_succ_of_le hc
  have hz := sturm_bound_reduction_Gamma0_of_bounded_denominators c
    (CyclotomicCuspRing.embed_injective N) ρ N f F hF hbounded (hlt.trans_le hcopy)
  rw [hred, ← (PowerSeries.map ι).map_zero] at hz
  have hz := PowerSeries.map_injective ι ι.injective hz
  rw [mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact hz
  · have hT := constantCoeff_polynomialClearingSeriesInt_monic
      (monic_cmHilbertClassPolynomialInt D hD hsq)
    have hv := congrArg PowerSeries.constantCoeff hz
    exfalso
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,
      show T = polynomialClearingSeriesInt (cmHilbertClassPolynomialInt D hD hsq) from rfl,
      hT, map_one] at hv
    simp at hv

/-- A nonzero binary corrected trace has a nonzero coefficient by the
square-free cutoff. This is the Sturm step, separate from nonvanishing. -/
theorem exists_cmTraceComparisonSeries_coeff_ne_zero_le {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D)
    (hne : PowerSeries.map (Int.castRingHom (ZMod 2)) (cmTraceComparisonSeriesInt hd hD hsq) ≠ 0) :
    ∃ n ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1),
      (PowerSeries.map (Int.castRingHom (ZMod 2))
        (cmTraceComparisonSeriesInt hd hD hsq)).coeff n ≠ 0 := by
  classical
  by_contra! hz
  exact hne (cmTraceComparisonSeries_sturm hd hD hsq hz)

end NewmanParity
