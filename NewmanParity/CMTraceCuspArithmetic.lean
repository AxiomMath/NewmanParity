import NewmanParity.CMTraceModular
import NewmanParity.CMLevelSixDescent
import NewmanParity.CMIntegrality
import NewmanParity.ClearingFormIntegral
import NewmanParity.AdmissibilityCuspArithmetic
import NewmanParity.LZJacobiAnalytic
import Mathlib.Tactic.FieldSimp

/-!
# Fourier arithmetic of the actual pole-cleared CM trace

At infinity the expansion is integral, with integer lifts furnished by the
class polynomials themselves. At every other cusp the entire expansion is
integral after multiplying by its ordinary level-six width. The phasing
and power substitution are calculated in a common cyclotomic ring.
-/

open Filter Complex Function ModularForm ModularGroup UpperHalfPlane PowerSeries
open scoped MatrixGroups ModularForm Manifold Topology Real

namespace NewmanParity

/-- The integral infinity expansion of the actual Hilbert clearing factor. -/
noncomputable def cmClearingSeriesInt {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries ℤ :=
  polynomialClearingSeriesInt (cmHilbertClassPolynomialInt D hD hsq)

/-- Extension of the integer coefficients gives the exact clearing form expansion. -/
theorem map_cmClearingSeriesInt_complex {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom ℂ) (cmClearingSeriesInt hD hsq) =
      qExpansion 1 (cmClearingForm D) := by
  rw [cmClearingSeriesInt, map_polynomialClearingSeriesInt_complex,
    map_cmHilbertClassPolynomialInt, cmClearingForm, ModularForm.qExpansion_mcast]

/-- The integral infinity expansion of the uncorrected analytic log derivative. -/
noncomputable def cmTraceSeriesInt {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    PowerSeries ℤ :=
  (cmClassNumber D : PowerSeries ℤ) -
    regularLogDerivative (normalizedTraceSeries (cmLevelSixClassPolynomialInt hd hD hsq))

/-- The integral trace series is the Taylor expansion of the specified analytic
trace germ, rather than an independently chosen lift. -/
theorem map_cmTraceSeriesInt_complex {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    PowerSeries.map (Int.castRingHom ℂ) (cmTraceSeriesInt hd hD hsq) =
      complexTaylor (traceLogGerm (cmLevelSixClassPolynomial hd)) := by
  have h := complexTaylor_traceLogGerm_integer (monic_cmLevelSixClassPolynomialInt hd hD hsq)
  rw [map_cmLevelSixClassPolynomialInt, natDegree_cmLevelSixClassPolynomialInt hd hD hsq] at h
  exact h.symm

/-- Width-one coefficients of the actual cleared trace have their product expansion. -/
theorem qExpansion_cmClearedTraceForm {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    qExpansion 1 (cmClearedTraceForm hd hD hsq) =
      PowerSeries.map (Int.castRingHom ℂ) (cmClearingSeriesInt hD hsq * cmTraceSeriesInt hd hD hsq) := by
  let C := UpperHalfPlane.cuspFunction 1 (cmClearingForm D)
  let L := traceLogGerm (cmLevelSixClassPolynomial hd)
  have hC : AnalyticAt ℂ C 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (cmClearingForm D) one_pos one_mem_strictPeriods_SL
  have hL : AnalyticAt ℂ L 0 := analyticAt_traceLogGerm (cmLevelSixClassPolynomial_monic hd)
  rw [qExpansion_eq_complexTaylor_of_eventually one_pos (hC.fun_mul hL).continuousAt,
    complexTaylor_mul hC hL, map_mul, map_cmClearingSeriesInt_complex, map_cmTraceSeriesInt_complex]
  · exact congrArg (fun A : PowerSeries ℂ ↦ A * complexTaylor L) (complexTaylor_cuspFunction _)
  · filter_upwards [eventually_traceLogGerm (cmLevelSixClassPolynomial_monic hd)] with z hz
    rw [cmClearedTraceForm_apply, cmClearedAnalyticTrace_eq_mul _ _ hz.1]
    change cmClearingForm D z * cmAnalyticTrace hd z =
      C (Periodic.qParam 1 z) * L (Periodic.qParam 1 z)
    rw [show C (Periodic.qParam 1 z) = cmClearingForm D z from
      SlashInvariantFormClass.eq_cuspFunction (cmClearingForm D) z
        one_mem_strictPeriods_SL one_ne_zero]
    exact congrArg (fun b : ℂ ↦ cmClearingForm D z * b) hz.2

private theorem qParam_cuspWidth_translate {w k N : ℕ} (hw : 0 < w) (hk : 0 < k)
    (he : w * k = N) (j : ℤ) (z : ℂ) :
    Periodic.qParam w (z + (j : ℂ)) =
      integralCuspPhase N ^ ((k : ℤ) * j) * Periodic.qParam N z ^ k := by
  rw [Periodic.qParam, Periodic.qParam, integralCuspPhase, ← Complex.exp_intCast_mul,
    ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  subst N
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp [hw', hk']
  ring

private theorem qParam_one_eq_pow {N : ℕ} (hN : 0 < N) (z : ℂ) :
    Periodic.qParam 1 z = Periodic.qParam N z ^ N := by
  simpa only [Nat.cast_one, one_mul, Int.mul_zero, zpow_zero, Int.cast_zero, add_zero]
    using qParam_cuspWidth_translate (w := 1) (k := N) (N := N) one_pos hN (by simp) 0 z

set_option maxHeartbeats 400000 in
-- Elaborating the scalar and cusp-form coercions takes extra heartbeats.
/-- At each level-`6D` cusp, one positive integer (`1`, `2`, `3` or `6`) clears all
coefficients of the actual trace times the classical Hilbert clearing factor. -/
theorem exists_cmClearedTraceForm_cuspLift {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (hζ : c (ζ : A) = integralCuspPhase (6 * D))
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 (6 * D)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ P : PowerSeries A,
      PowerSeries.map c P = (w : ℂ) • qExpansion (6 * D : ℕ)
        (cosetSlash (CongruenceSubgroup.Gamma0 (6 * D)) (cmClearedTraceForm hd hD hsq) q) := by
  induction q using QuotientGroup.induction_on with | _ γ =>
  let N := 6 * D
  let F := cmClearedTraceForm hd hD hsq
  have hN : 0 < N := Nat.mul_pos (by decide : 0 < 6) hd
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ := CongruenceSubgroup.Gamma_normal N
  let g := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 N) F (QuotientGroup.mk γ)
  obtain ⟨w, hw, h₆, j, he⟩ := exists_eventually_cmClearedAnalyticTrace_slash hd γ⁻¹
  have hdiv : w ∣ N := h₆.trans (dvd_mul_right 6 D)
  let k := N / w
  have hek : w * k = N := Nat.mul_div_cancel' hdiv
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hek
    exact hN.ne' hek.symm
  let t := ζ ^ ((k : ℤ) * j)
  let C := UpperHalfPlane.cuspFunction 1 (cmClearingForm D)
  let L := traceLogGerm (cmLevelSixClassPolynomial hd)
  let P := ((PowerSeries.map (Int.castRingHom A) (cmClearingSeriesInt hD hsq)).expand N hN.ne') *
    ((PowerSeries.rescale (t : A)
      (PowerSeries.map (Int.castRingHom A) (cmTraceSeriesInt hd hD hsq))).expand k hk.ne')
  refine ⟨w, hw, h₆, P, ?_⟩
  have hp : c (t : A) = integralCuspPhase N ^ ((k : ℤ) * j) := by
    change (↑(Units.map c.toMonoidHom (ζ ^ ((k : ℤ) * j))) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    change (c (ζ : A)) ^ ((k : ℤ) * j) = _
    rw [hζ]
  have hC : AnalyticAt ℂ C 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (cmClearingForm D) one_pos one_mem_strictPeriods_SL
  have hL : AnalyticAt ℂ L 0 := analyticAt_traceLogGerm (cmLevelSixClassPolynomial_monic hd)
  have hC' : AnalyticAt ℂ (fun q : ℂ ↦ C (q ^ N)) 0 := by
    have h : AnalyticAt ℂ C ((0 : ℂ) ^ N) := by simpa only [zero_pow hN.ne'] using hC
    exact h.comp (f := fun q : ℂ ↦ q ^ N) (x := 0) (analyticAt_id.fun_pow N)
  have hL' : AnalyticAt ℂ (fun q : ℂ ↦ L (c (t : A) * q ^ k)) 0 := by
    have h : AnalyticAt ℂ L (c (t : A) * (0 : ℂ) ^ k) := by
      simpa only [zero_pow hk.ne', mul_zero] using hL
    exact h.comp (f := fun q : ℂ ↦ c (t : A) * q ^ k) (x := 0)
      (analyticAt_const.fun_mul (analyticAt_id.fun_pow k))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hper : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  change PowerSeries.map c P = (w : ℂ) • qExpansion (N : ℝ) g
  rw [← ModularForm.qExpansion_smul hNR hper]
  rw [qExpansion_eq_complexTaylor_of_eventually hNR (hC'.fun_mul hL').continuousAt,
    complexTaylor_mul hC' hL']
  · have hc := complexTaylor_rescale_pow hC 1 hN.ne'
    simp only [one_mul, PowerSeries.rescale_one, RingHom.id_apply] at hc
    rw [hc, complexTaylor_rescale_pow hL _ hk.ne', complexTaylor_cuspFunction,
      ← map_cmClearingSeriesInt_complex hD hsq, ← map_cmTraceSeriesInt_complex hd hD hsq]
    simp only [P, map_mul, PowerSeries.map_expand, map_rescale_series, map_int_series]
  · filter_upwards [he] with z hz
    have hg : g z = (cmClearedAnalyticTrace hd ∣[(12 * (cmClassNumber D : ℤ) + 2)] γ⁻¹) z := by
      rw [cosetSlashAsForm_apply, cosetSlash_mk]
      rfl
    change (w : ℂ) * g z = C (Periodic.qParam N z ^ N) * L (c (t : A) * Periodic.qParam N z ^ k)
    rw [hg, hz, ← qParam_one_eq_pow hN, hp, ← qParam_cuspWidth_translate hw hk hek]
    rw [show C (Periodic.qParam 1 z) = cmClearingForm D z from
      SlashInvariantFormClass.eq_cuspFunction (cmClearingForm D) z
        one_mem_strictPeriods_SL one_ne_zero]

end NewmanParity
