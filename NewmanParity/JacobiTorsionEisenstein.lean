module

public import NewmanParity.JacobiTorsionCusps
public import NewmanParity.AdmissibilityFormExpansion
import all NewmanParity.AdmissibilityForm
import all NewmanParity.AdmissibilityFormExpansion
import NewmanParity.CongruenceIndex
import NewmanParity.CosetSlashSturm
import NewmanParity.LZJacobiActualFourier
import all NewmanParity.LZJacobiWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An actual level-six Eisenstein identity at real torsion points

A linear combination of Zagier's sixth torsion evaluations projects onto
elliptic indices coprime to six. The comparison is in characteristic zero
and genuine weight two on `Γ₀(6)`. The ordinary index bound is twelve, so
only the constant, linear and quadratic terms at infinity are required.
-/

public section

open Complex EisensteinSeries ModularForm ModularGroup PowerSeries UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators MatrixGroups ModularForm Real

namespace NewmanParity

private theorem strictPeriod_one_Gamma0_six :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples _

private noncomputable def torsionQExpansion :
    ModularForm (CongruenceSubgroup.Gamma0 6) 2 →ₗ[ℂ] PowerSeries ℂ where
  toFun f := qExpansion 1 f
  map_add' f g := by
    rw [FunLike.coe_add]
    exact ModularForm.qExpansion_add one_pos strictPeriod_one_Gamma0_six f g
  map_smul' a f := by
    rw [FunLike.coe_smul, RingHom.id_apply]
    exact ModularForm.qExpansion_smul one_pos strictPeriod_one_Gamma0_six a f

private theorem torsionQExpansion_apply (f : ModularForm (CongruenceSubgroup.Gamma0 6) 2) :
    torsionQExpansion f = qExpansion 1 f := rfl

private theorem scaledE2_difference_slash (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ)) (z : ℍ) :
    ((fun z ↦ scaledE2 n hn z - scaledE2 1 one_pos z) ∣[(2 : ℤ)] γ) z =
      (scaledE2 n hn ∣[(2 : ℤ)] γ) z - (scaledE2 1 one_pos ∣[(2 : ℤ)] γ) z := by
  simp only [SL_slash_apply, sub_mul]

private noncomputable def scaledE2DifferenceForm (n : ℕ) (hn : 0 < n) (hn6 : n ∣ 6) :
    ModularForm (CongruenceSubgroup.Gamma0 6) 2 where
  toFun z := scaledE2 n hn z - scaledE2 1 one_pos z
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    ext z
    change ((fun z ↦ scaledE2 n hn z - scaledE2 1 one_pos z) ∣[(2 : ℤ)] γ) z = _
    have hγ' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    rw [scaledE2_difference_slash, scaledE2_slash_of_dvd n hn γ
      ((Int.natCast_dvd_natCast.mpr hn6).trans hγ'), scaledE2_slash_of_dvd 1 one_pos γ (one_dvd _)]
    change _ = scaledE2 n hn z - scaledE2 1 one_pos z
    ring
  holo' := (scaledE2_mdifferentiable n hn).sub (scaledE2_mdifferentiable 1 one_pos)
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro γ _
    apply ((bounded_scaledE2_add_anomaly n hn γ).sub
      (bounded_scaledE2_add_anomaly 1 one_pos γ)).congr_left
    intro z
    simp only [scaledE2_difference_slash]
    ring

private theorem scaledE2DifferenceForm_apply (n : ℕ) (hn : 0 < n) (hn6 : n ∣ 6) (z : ℍ) :
    scaledE2DifferenceForm n hn hn6 z = scaledE2 n hn z - E2 z := by
  have hz : scalePoint 1 one_pos z = z := by ext; simp [coe_scalePoint]
  change scaledE2 n hn z - scaledE2 1 one_pos z = _
  simp [scaledE2, hz]

private theorem qExpansion_scaledE2DifferenceForm (n : ℕ) (hn : 0 < n) (hn6 : n ∣ 6) :
    qExpansion 1 (scaledE2DifferenceForm n hn hn6) =
      C (n : ℂ) * (PowerSeries.map (Int.castRingHom ℂ) E2SeriesInt).expand n hn.ne' -
        PowerSeries.map (Int.castRingHom ℂ) E2SeriesInt := by
  ext m
  refine (ModularFormClass.qExpansion_coeff_unique (f := scaledE2DifferenceForm n hn hn6)
    (c := fun i ↦ (C (n : ℂ) * (PowerSeries.map (Int.castRingHom ℂ) E2SeriesInt).expand n hn.ne' -
      PowerSeries.map (Int.castRingHom ℂ) E2SeriesInt).coeff i)
    one_pos strictPeriod_one_Gamma0_six ?_ m).symm
  intro z
  have h := hasSum_E2SeriesInt (scalePoint n hn z)
  rw [qParam_scale] at h
  have he := ((h.expand hn.ne').C_mul (n : ℂ)).sub (hasSum_E2SeriesInt z)
  simpa only [PowerSeriesHasSum, smul_eq_mul, scaledE2DifferenceForm_apply, scaledE2] using he

/-- The actual weight-two modular form supported on unit elliptic frequencies. -/
noncomputable def zagierJacobiSixUnitTorsionForm : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
  ((3 : ℂ)⁻¹) • (zagierJacobiSixTorsionForm 0 - zagierJacobiSixTorsionForm 3 -
    zagierJacobiSixTorsionForm 2 + zagierJacobiSixTorsionForm 1)

/-- The actual Eisenstein combination with constant term two. -/
noncomputable def zagierJacobiSixUnitEisensteinForm : ModularForm (CongruenceSubgroup.Gamma0 6) 2 :=
  ((6 : ℂ)⁻¹) • (((5 : ℂ) • scaledE2DifferenceForm 2 (by decide) (by decide)) +
    scaledE2DifferenceForm 3 (by decide) (by decide) +
    scaledE2DifferenceForm 6 (by decide) (by decide))

/-- The Eisenstein combination in terms of the actual quasi-Eisenstein function. -/
theorem zagierJacobiSixUnitEisensteinForm_apply (z : ℍ) :
    zagierJacobiSixUnitEisensteinForm z =
      (-7 * E2 z + 10 * E2 (scalePoint 2 (by decide) z) +
        3 * E2 (scalePoint 3 (by decide) z) + 6 * E2 (scalePoint 6 (by decide) z)) / 6 := by
  unfold zagierJacobiSixUnitEisensteinForm
  simp only [smul_apply, add_apply, smul_eq_mul,
    scaledE2DifferenceForm_apply, scaledE2, Nat.cast_ofNat]
  ring

/-- The integral divisor-sum coefficients of the weight-two Eisenstein combination. -/
noncomputable def zagierJacobiSixUnitEisensteinSeries : PowerSeries ℤ :=
  C 2 + C 28 * sigmaOneSeries - C 40 * sigmaOneSeries.expand 2 (by decide) -
    C 12 * sigmaOneSeries.expand 3 (by decide) - C 24 * sigmaOneSeries.expand 6 (by decide)

/-- The genuine Eisenstein expansion, including its precise constant. -/
theorem qExpansion_zagierJacobiSixUnitEisensteinForm :
    qExpansion 1 zagierJacobiSixUnitEisensteinForm =
      PowerSeries.map (Int.castRingHom ℂ) zagierJacobiSixUnitEisensteinSeries := by
  rw [← torsionQExpansion_apply]
  unfold zagierJacobiSixUnitEisensteinForm
  simp only [map_smul, map_add, torsionQExpansion_apply]
  simp only [qExpansion_scaledE2DifferenceForm, PowerSeries.smul_eq_C_mul, Nat.cast_ofNat,
    zagierJacobiSixUnitEisensteinSeries, E2SeriesInt, map_sub, map_add, map_one, map_mul,
    map_ofNat, PowerSeries.map_expand]
  let S := PowerSeries.map (Int.castRingHom ℂ) sigmaOneSeries
  have h6 : C ((6 : ℂ)⁻¹) * (6 : PowerSeries ℂ) = 1 := by
    rw [← map_ofNat C, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  convert congrArg (fun v : PowerSeries ℂ ↦ v * (2 + 28 * S - 40 * S.expand 2 (by decide) -
    12 * S.expand 3 (by decide) - 24 * S.expand 6 (by decide))) h6 using 1
  · dsimp only [S]
    ring
  · simp [S]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
-- Normalize the integral Jacobi polynomial symbolically in the cubic jet.
private theorem cubic_jet {R : Type*} [CommRing R] {q z w : R} (hq : q ^ 3 = 0)
    (hzw : z * w = 1) :
    let s := z + w - 2
    zagierJacobiSixIntegral4 q z w = 3*s +
      q*(3*s^5 + 60*s^4 + 375*s^3 + 894*s^2 + 720*s) +
      q^2*(3*s^7 + 126*s^6 + 1278*s^5 + 5730*s^4 + 13053*s^3 + 14742*s^2 + 6480*s) := by
  let s := z + w - 2
  change _ = 3*s + q*(3*s^5 + 60*s^4 + 375*s^3 + 894*s^2 + 720*s) +
    q^2*(3*s^7 + 126*s^6 + 1278*s^5 + 5730*s^4 + 13053*s^3 + 14742*s^2 + 6480*s)
  have hz (n : ℕ) (h : 3 ≤ n) : q ^ n = 0 := pow_eq_zero_of_le h hq
  have hp1 : jacobiProductFactor4 q z w = 1 - 2*s*q + (s^2 - 4*s)*q^2 := by
    unfold jacobiProductFactor4 jacobiFourthDenominator
    rw [show (1 - q*z)^2 * (1 - q*w)^2 = (1 - q*(s+2) + q^2)^2 by
      rw [← mul_pow]; congr 1; dsimp only [s]; linear_combination q^2 * hzw]
    simp only [hq, hz 4 (by decide), mul_zero, add_zero]
    ring_nf
    simp (discharger := decide) only [hz, zero_mul, add_zero, sub_zero]
  have hp2 : jacobiProductFactor4 (q^2) z w = 1 - 2*s*q^2 := by
    have hq2 : (q^2)^2 = 0 := by rw [← pow_mul]; exact hz 4 (by decide)
    unfold jacobiProductFactor4 jacobiFourthDenominator
    rw [show (1 - q^2*z)^2 * (1 - q^2*w)^2 = (1 - q^2*(s+2))^2 by
      rw [← mul_pow]; congr 1; dsimp only [s]; linear_combination z*w*hq2]
    rw [hq2, pow_eq_zero_of_le (by decide : 2 ≤ 3) hq2,
      pow_eq_zero_of_le (by decide : 2 ≤ 4) hq2]
    ring_nf
    simp (discharger := decide) only [hz, zero_mul, add_zero, sub_zero]
  have hp : jacobiProduct4 q z w = 1 - 2*s*q + (s^2 - 6*s)*q^2 := by
    unfold jacobiProduct4
    rw [hp1, hp2]
    simp only [hq, hz 4 (by decide), jacobiProductFactor4,
      jacobiFourthDenominator, zero_mul, sub_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), one_mul, mul_one]
    ring_nf
    simp (discharger := decide) only [hz, zero_mul, mul_zero, add_zero, sub_zero]
  have ht : jacobiWeierstrassTail4 q z w = q*s + q^2*(2*s^2 + 9*s) := by
    simp only [jacobiWeierstrassTail4, hq, hz 4 (by decide), mul_zero, zero_mul, add_zero]
    dsimp only [s]
    linear_combination -(4*q^2) * hzw
  unfold zagierJacobiSixIntegral4
  simp only [hp, ht, hq, hz 4 (by decide), mul_zero, add_zero]
  change zagierJacobiSixIntegral (s * (1 - 2*s*q + (s^2-6*s)*q^2))
    ((1 - 2*s*q + (s^2-6*s)*q^2) + s * (1 - 2*s*q + (s^2-6*s)*q^2) *
      (q*s + q^2*(2*s^2 + 9*s))) (q+9*q^2) (q+33*q^2) (q+23*q^2) = _
  unfold zagierJacobiSixIntegral
  ring_nf
  simp (discharger := decide) only [hz, zero_mul, mul_zero, add_zero, sub_zero]

private noncomputable def torsionJet3 : PowerSeries ℂ →+*
    PowerSeries ℂ ⧸ Ideal.span {(X : PowerSeries ℂ) ^ 3} := Ideal.Quotient.mk _

private theorem torsionJet3_eq_iff (f g : PowerSeries ℂ) :
    torsionJet3 f = torsionJet3 g ↔ ∀ n < 3, f.coeff n = g.coeff n := by
  rw [torsionJet3, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem torsionJet3_X_pow_three : torsionJet3 (X : PowerSeries ℂ) ^ 3 = 0 := by
  rw [← map_pow, torsionJet3, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private noncomputable def torsionJetRestriction :
    PowerSeries ℂ ⧸ Ideal.span {(X : PowerSeries ℂ) ^ 5} →+*
      PowerSeries ℂ ⧸ Ideal.span {(X : PowerSeries ℂ) ^ 3} :=
  Ideal.Quotient.lift _ torsionJet3 (by
    intro f hf
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hf
    rw [hg, map_mul, map_pow, pow_eq_zero_of_le (by decide : 3 ≤ 5) torsionJet3_X_pow_three,
      zero_mul])

private theorem torsionJetRestriction_apply (f : PowerSeries ℂ) :
    torsionJetRestriction (jacobiJet5 ℂ f) = torsionJet3 f := by
  unfold torsionJetRestriction jacobiJet5
  rfl

private theorem real_torsion_jet (x : ℝ) :
    let ζ := exp (2 * π * I * (x : ℂ))
    let q := torsionJet3 X
    let s := torsionJet3 (C (ζ + ζ⁻¹ - 2))
    torsionJet3 (C 3 * qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))) = 3*s +
      q*(3*s^5 + 60*s^4 + 375*s^3 + 894*s^2 + 720*s) +
      q^2*(3*s^7 + 126*s^6 + 1278*s^5 + 5730*s^4 + 13053*s^3 + 14742*s^2 + 6480*s) := by
  let ζ := exp (2 * π * I * (x : ℂ))
  have hζ : ζ ≠ 0 := exp_ne_zero _
  have hu : ‖ζ‖ = 1 := by
    norm_num [ζ, norm_exp, mul_re, mul_im]
  have h := congrArg torsionJetRestriction (zagierJacobiSix_cusp_jet5 hu)
  dsimp only at h ⊢
  rw [torsionJetRestriction_apply, map_zagierJacobiSixIntegral4,
    torsionJetRestriction_apply, torsionJetRestriction_apply, torsionJetRestriction_apply] at h
  rw [complexTaylor_mul (analyticAt_const (v := (3 : ℂ))) (analyticAt_zagierJacobiSixCusp hu),
    show complexTaylor (fun _ ↦ (3 : ℂ)) = PowerSeries.C 3 by
      simpa using complexTaylor_eval (Polynomial.C (3 : ℂ)), complexTaylor_cuspFunction] at h
  rw [h, cubic_jet torsionJet3_X_pow_three (by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hζ, map_one, map_one])]
  simp only [map_sub, map_add, map_ofNat]

private theorem exp_add_inv_eq_two_cos (x : ℝ) :
    exp (2 * π * I * (x : ℂ)) + (exp (2 * π * I * (x : ℂ)))⁻¹ =
      (2 : ℂ) * (Real.cos (2 * π * x) : ℂ) := by
  rw [ofReal_cos, Complex.two_cos, ← exp_neg]
  push_cast
  congr 2 <;> ring

private theorem qExpansion_torsionForm_low (j : ℤ) (x : ℝ) (hx : (x : ℂ) = (j : ℂ) / 6)
    (s : ℂ) (hs : s = 2 * (Real.cos (2 * π * x) : ℂ) - 2) {n : ℕ} (hn : n < 3) :
    (qExpansion 1 (zagierJacobiSixTorsionForm j)).coeff n =
      (C s + X * C (s^5 + 20*s^4 + 125*s^3 + 298*s^2 + 240*s) +
        X^2 * C (s^7 + 42*s^6 + 426*s^5 + 1910*s^4 + 4351*s^3 + 4914*s^2 + 2160*s)).coeff n := by
  have h := real_torsion_jet x
  dsimp only at h
  rw [exp_add_inv_eq_two_cos, ← hs] at h
  have hf : (fun τ ↦ zagierJacobiSix τ (x : ℂ)) = (zagierJacobiSixTorsionForm j : ℍ → ℂ) := by
    ext τ
    rw [zagierJacobiSixTorsionForm_apply, hx]
  rw [hf] at h
  let P : PowerSeries ℂ := C s + X * C (s^5 + 20*s^4 + 125*s^3 + 298*s^2 + 240*s) +
      X^2 * C (s^7 + 42*s^6 + 426*s^5 + 1910*s^4 + 4351*s^3 + 4914*s^2 + 2160*s)
  have hP : torsionJet3 (C 3 * qExpansion 1 (zagierJacobiSixTorsionForm j)) =
      torsionJet3 (C 3 * P) := by
    rw [h]
    simp only [P, map_mul, map_add, map_pow, map_ofNat]
    ring
  have he := (torsionJet3_eq_iff _ _).mp hP n hn
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at he
  exact mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) he

private theorem gamma0_six_index_le : (CongruenceSubgroup.Gamma0 6).index ≤ 12 := by
  have hsq : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (show Nat.Coprime 2 3 by decide)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  refine (gamma0_index_le_primeFactors _ hsq).trans ?_
  have h6 : (6 : ℕ).primeFactors = {2, 3} := by
    change (2 * 3 : ℕ).primeFactors = _
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 : ℕ) ≠ 0),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  rw [h6]
  norm_num

private theorem qExpansion_torsionForms_low (n : ℕ) (hn : n < 3) :
    (qExpansion 1 zagierJacobiSixUnitTorsionForm).coeff n =
      (qExpansion 1 zagierJacobiSixUnitEisensteinForm).coeff n := by
  have h0 := qExpansion_torsionForm_low 0 0 (by norm_num) 0 (by norm_num) hn
  have h3 := qExpansion_torsionForm_low 3 (1/2) (by norm_num) (-4) (by
    rw [show 2 * π * (1/2 : ℝ) = π by ring, Real.cos_pi]; norm_num) hn
  have h2 := qExpansion_torsionForm_low 2 (1/3) (by norm_num) (-3) (by
    rw [show 2 * π * (1/3 : ℝ) = 2 * (π/3) by ring, Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num) hn
  have h1 := qExpansion_torsionForm_low 1 (1/6) (by norm_num) (-1) (by
    rw [show 2 * π * (1/6 : ℝ) = π/3 by ring, Real.cos_pi_div_three]; norm_num) hn
  rw [← torsionQExpansion_apply]
  unfold zagierJacobiSixUnitTorsionForm
  simp only [map_smul, map_sub, map_add, torsionQExpansion_apply,
    PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, h0, h3, h2, h1]
  rw [qExpansion_zagierJacobiSixUnitEisensteinForm, PowerSeries.coeff_map]
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide +kernel
  simp only [mul_comm (X : PowerSeries ℂ), mul_comm ((X : PowerSeries ℂ)^2),
    PowerSeries.coeff_C]
  simp only [zagierJacobiSixUnitEisensteinSeries, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C]
  interval_cases n <;>
    norm_num [zagierJacobiSixUnitEisensteinSeries, sigmaOneSeries, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_expand, ArithmeticFunction.sigma_apply, hdiv2] <;>
    norm_num [mul_comm _ ((X : PowerSeries ℂ)^2), PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_C_mul]

/-- The genuine level-six weight-two equality. Its finite certificate is
through exponent two, inclusive. -/
theorem zagierJacobiSixUnitTorsionForm_eq_Eisenstein :
    zagierJacobiSixUnitTorsionForm = zagierJacobiSixUnitEisensteinForm := by
  let f := zagierJacobiSixUnitTorsionForm - zagierJacobiSixUnitEisensteinForm
  let P := qExpansion 1 f
  have hP : (3 : ℕ∞) ≤ P.order := by
    change ((3 : ℕ) : ℕ∞) ≤ P.order
    rw [PowerSeries.nat_le_order_iff]
    intro n hn
    dsimp only [P, f]
    rw [← torsionQExpansion_apply, map_sub, torsionQExpansion_apply, torsionQExpansion_apply,
      map_sub, qExpansion_torsionForms_low n hn, sub_self]
  have hb : 2 * (CongruenceSubgroup.Gamma0 6).index / 12 ≤ 2 :=
    Nat.div_le_of_le_mul (by have h := gamma0_six_index_le; omega)
  have hz : P = 0 := by
    simpa only [PowerSeries.map_id, id_eq] using
      sturm_bound_reduction_Gamma0_of_bounded_denominators (RingHom.id ℂ) Function.injective_id
        (RingHom.id ℂ) 6 (k := 2) f P (by simp [P]) (fun q ↦
          ⟨1, one_ne_zero, qExpansion 6 (cosetSlash _ f q), by simp⟩) (by
          rw [PowerSeries.map_id]
          exact (lt_of_le_of_lt (by exact_mod_cast hb) (by decide : (2 : ℕ∞) < 3)).trans_le hP)
  exact sub_eq_zero.mp
    ((ModularForm.qExpansion_eq_zero_iff one_pos strictPeriod_one_Gamma0_six f).mp hz)

/-- The width-one expansion of the actual Jacobi unit-torsion combination. -/
theorem qExpansion_zagierJacobiSixUnitTorsionForm :
    qExpansion 1 zagierJacobiSixUnitTorsionForm =
      PowerSeries.map (Int.castRingHom ℂ) zagierJacobiSixUnitEisensteinSeries := by
  rw [zagierJacobiSixUnitTorsionForm_eq_Eisenstein, qExpansion_zagierJacobiSixUnitEisensteinForm]

/-- Pointwise torsion identity for Zagier's actual Jacobi function and the
four genuine `E₂` values. -/
theorem zagierJacobiSix_unitTorsion_eq_E2 (z : ℍ) :
    (zagierJacobiSix z 0 - zagierJacobiSix z (1/2) - zagierJacobiSix z (1/3) +
      zagierJacobiSix z (1/6)) / 3 =
      (-7 * E2 z + 10 * E2 (scalePoint 2 (by decide) z) +
        3 * E2 (scalePoint 3 (by decide) z) + 6 * E2 (scalePoint 6 (by decide) z)) / 6 := by
  rw [← zagierJacobiSixUnitEisensteinForm_apply, ← zagierJacobiSixUnitTorsionForm_eq_Eisenstein]
  unfold zagierJacobiSixUnitTorsionForm
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, zagierJacobiSixTorsionForm_apply]
  norm_num
  ring

/-- Each positive coefficient in the genuine torsion projection is the
stated integral linear combination of divisor sums. -/
theorem coeff_zagierJacobiSixUnitEisensteinSeries {m : ℕ} (hm : 0 < m) :
    zagierJacobiSixUnitEisensteinSeries.coeff m =
      28 * (σ 1 m : ℤ) - 40 * (if 2 ∣ m then (σ 1 (m/2) : ℤ) else 0) -
        12 * (if 3 ∣ m then (σ 1 (m/3) : ℤ) else 0) -
        24 * (if 6 ∣ m then (σ 1 (m/6) : ℤ) else 0) := by
  simp only [zagierJacobiSixUnitEisensteinSeries, map_add, map_sub, PowerSeries.coeff_C,
    hm.ne', ite_false, zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand, sigmaOneSeries,
    PowerSeries.coeff_mk]

end NewmanParity
