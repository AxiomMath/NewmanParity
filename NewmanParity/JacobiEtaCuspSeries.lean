module

public import NewmanParity.JacobiEtaCuspMatrices
public import NewmanParity.JacobiComponentGrowth
public import NewmanParity.LZJacobiBinarySeries
public import NewmanParity.JacobiSplitResidues
public import NewmanParity.PowerSeriesAnalyticSum
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integral series for the eta-cleared Jacobi vector

The actual elliptic coefficients determine the series before eta is
multiplied in. Reindexing past the finitely many exactly vanishing terms
leaves an ordinary power series in the width-24 cusp parameter.
-/

public section

open Complex UpperHalfPlane ModularForm Function PowerSeries
open scoped Real

namespace NewmanParity

private def etaThetaStart (r : ℤ) : ℕ := ((r ^ 2 + 22) / 24).toNat

private def etaThetaOffset (r : ℤ) : ℕ := (24 * (etaThetaStart r : ℤ) + 1 - r ^ 2).toNat

private theorem start_spec (r : ℤ) : r ^ 2 ≤ 24 * (etaThetaStart r : ℤ) + 1 := by
  have h : 0 ≤ (r ^ 2 + 22) / 24 := Int.ediv_nonneg (by positivity) (by decide)
  unfold etaThetaStart
  rw [Int.toNat_of_nonneg h]
  omega

private theorem start_min (r : ℤ) {n : ℕ} (hn : n < etaThetaStart r) :
    24 * (n : ℤ) + 1 < r ^ 2 := by
  have h : 0 ≤ (r ^ 2 + 22) / 24 := Int.ediv_nonneg (by positivity) (by decide)
  have hs : (etaThetaStart r : ℤ) = (r ^ 2 + 22) / 24 := Int.toNat_of_nonneg h
  omega

private theorem etaThetaOffset_spec (r : ℤ) :
    (etaThetaOffset r : ℤ) = 24 * (etaThetaStart r : ℤ) + 1 - r ^ 2 :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (start_spec r))

private noncomputable def etaThetaTail (r : ℤ) : PowerSeries ℤ :=
  etaProduct ℤ * PowerSeries.mk (fun n ↦ zagierJacobiSixOddClearedCoeff (n + etaThetaStart r) r)

private theorem hasSum_etaProductAnalytic {q : ℂ} (hq : ‖q‖ < 1) :
    PowerSeriesHasSum (etaProduct ℂ) q (etaProductAnalytic q) := by
  rw [← complexTaylor_etaProductAnalytic]
  have hh := hasSum_taylorSeries_on_ball differentiableOn_etaProductAnalytic
    (by simpa using hq : q ∈ Metric.ball (0 : ℂ) 1)
  refine hh.congr_fun fun n ↦ ?_
  simp only [coeff_complexTaylor, div_eq_mul_inv, smul_eq_mul, sub_zero]
  ring

private theorem hasSum_etaThetaTail {r : ℤ} (hr₁ : -6 ≤ r) (hr₂ : r ≤ 6) (τ : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ) (etaThetaTail r))
      (Periodic.qParam 1 τ) (etaProductAnalytic (Periodic.qParam 1 τ) *
        ((3 : ℂ)^6 * zagierJacobiSixEllipticCoeff τ r / (Periodic.qParam 1 τ)^etaThetaStart r)) := by
  let q := Periodic.qParam 1 (τ : ℂ)
  let m := etaThetaStart r
  have hq : q ≠ 0 := Periodic.qParam_ne_zero (τ : ℂ)
  have h := UpperHalfPlane.hasSum_qExpansion (f := fun z ↦ zagierJacobiSixEllipticCoeff z r)
    one_pos (periodic_zagierJacobiSixEllipticCoeff r) (mdifferentiable_zagierJacobiSixEllipticCoeff r)
    (bdd_zagierJacobiSixEllipticCoeff r) τ
  simp only [qExpansion_zagierJacobiSixEllipticCoeff, smul_eq_mul] at h
  have hz : ∑ n ∈ Finset.range m, zagierJacobiSixActualCoeff n r * q^n = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [zagierJacobiSixActualCoeff_polar_zero hr₁ hr₂ (start_min r (Finset.mem_range.mp hi)),
      zero_mul]
  have hs := (hasSum_nat_add_iff' (f := fun n ↦ zagierJacobiSixActualCoeff n r * q^n) m).mpr h
  rw [hz, sub_zero] at hs
  have ht := (hs.mul_left ((3 : ℂ)^6)).mul_right (q^m)⁻¹
  have ht' : PowerSeriesHasSum
      (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk fun n ↦
        zagierJacobiSixOddClearedCoeff (n + etaThetaStart r) r)) q
        ((3 : ℂ)^6 * zagierJacobiSixEllipticCoeff τ r / q^m) := by
    refine ht.congr_fun fun n ↦ ?_
    rw [coeff_map, coeff_mk]
    change (zagierJacobiSixOddClearedCoeff (n + m) r : ℂ) * q^n =
      (3 : ℂ)^6 * (zagierJacobiSixActualCoeff (n + m) r * q^(n + m)) * _
    rw [← zagierJacobiSixActualCoeff_oddCleared, pow_add]
    field_simp [hq]
  rw [etaThetaTail, map_mul, map_etaProduct]
  exact (hasSum_etaProductAnalytic (Periodic.norm_qParam_lt_one one_pos τ.im_pos)).mul ht'

private theorem qParam24_pow (τ : ℍ) : Periodic.qParam 24 (τ : ℂ) ^ (24 : ℕ) =
    Periodic.qParam 1 (τ : ℂ) := by
  rw [Periodic.qParam, Periodic.qParam, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem etaThetaOffset_value (r : ℤ) (τ : ℍ) :
    Periodic.qParam 24 (τ : ℂ) ^ etaThetaOffset r = Periodic.qParam 24 (τ : ℂ) *
      exp (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24) *
      Periodic.qParam 1 (τ : ℂ) ^ etaThetaStart r := by
  simp only [Periodic.qParam, ← exp_natCast_mul, ← exp_add]
  congr 1
  push_cast
  have h : (etaThetaOffset r : ℂ) = 24 * (etaThetaStart r : ℂ) + 1 - (r : ℂ)^2 := by
    exact_mod_cast etaThetaOffset_spec r
  rw [h]
  ring

private theorem eta_eq_q24_euler (τ : ℍ) : η (τ : ℂ) = Periodic.qParam 24 (τ : ℂ) *
    etaProductAnalytic (Periodic.qParam 1 (τ : ℂ)) := by
  simp [ModularForm.eta, ModularForm.eta_q, etaProductAnalytic]

private def cuspResidue (r : Fin 12) : ℤ := ((r.val : ℤ) + 6) % 12 - 6

private theorem componentAtRepresentative (τ : ℍ) (r : Fin 12) :
    etaThetaComponent τ r = η (τ : ℂ) * zagierJacobiSixThetaComponent τ (cuspResidue r) := by
  let k := ((r.val : ℤ) + 6) / 12
  have hr : (r.val : ℤ) = cuspResidue r + 12 * k := by dsimp [cuspResidue, k]; omega
  unfold etaThetaComponent
  rw [hr, zagierJacobiSixThetaComponent_shift]

/-- The integral width-24 series of the actual component multiplied by eta
and by `3^6`. The monomial exponent accounts for the elliptic residue. -/
noncomputable def etaThetaIntegralSeries (r : Fin 12) : PowerSeries ℤ :=
  X ^ etaThetaOffset (cuspResidue r) * (etaThetaTail (cuspResidue r)).expand 24 (by decide)

/-- Convergence of the formal integral expansion to the actual eta-cleared
Jacobi component everywhere on the upper half plane. -/
theorem hasSum_etaThetaIntegralSeries (r : Fin 12) (τ : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ) (etaThetaIntegralSeries r))
      (Periodic.qParam 24 τ) ((3 : ℂ)^6 * etaThetaComponent τ r) := by
  let s := cuspResidue r
  have hs₁ : -6 ≤ s := by dsimp [s, cuspResidue]; omega
  have hs₂ : s ≤ 6 := by dsimp [s, cuspResidue]; omega
  have h : PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ) (etaThetaTail s))
      ((Periodic.qParam 24 (τ : ℂ))^24) (etaProductAnalytic (Periodic.qParam 1 τ) *
        ((3 : ℂ)^6 * zagierJacobiSixEllipticCoeff τ s / (Periodic.qParam 1 τ)^etaThetaStart s)) := by
    rw [qParam24_pow]
    exact hasSum_etaThetaTail hs₁ hs₂ τ
  have hv := (h.expand (by decide : (24 : ℕ) ≠ 0)).X_pow_mul (etaThetaOffset s)
  rw [etaThetaIntegralSeries, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_expand]
  convert hv using 1
  rw [etaThetaOffset_value, componentAtRepresentative, eta_eq_q24_euler,
    zagierJacobiSixThetaComponent]
  change _ = _ * (_ * (_ / (Periodic.qParam 1 (τ : ℂ)) ^ etaThetaStart s))
  dsimp only [s]
  field_simp [Periodic.qParam_ne_zero (h := 1) (τ : ℂ)]

/-- For the residue `1`, no leading shift remains after multiplying by eta. -/
theorem etaThetaIntegralSeries_one :
    etaThetaIntegralSeries 1 = splitJacobiOddClearedSeries.expand 24 (by decide) := by
  rw [etaThetaIntegralSeries, show cuspResidue 1 = 1 by decide,
    show etaThetaOffset 1 = 0 by decide, pow_zero, one_mul]
  have h : etaThetaTail 1 = splitJacobiOddClearedSeries := by
    simp only [etaThetaTail, show etaThetaStart 1 = 0 by decide, Nat.add_zero,
      splitJacobiOddClearedSeries]
  rw [h]

/-- The width-one expansion of the odd-cleared split scalar, before taking
its fourth power. Ordinary indices are multiplied by 24. -/
theorem hasSum_splitJacobiOddClearedSeries (z : ℍ) :
    PowerSeriesHasSum (PowerSeries.map (Int.castRingHom ℂ)
      (splitJacobiOddClearedSeries.expand 24 (by decide))) (Periodic.qParam 1 z)
      ((3 : ℂ)^6 * splitJacobiEta z) := by
  let τ := scalePoint 24 (by decide) z
  have h := hasSum_etaThetaIntegralSeries 1 τ
  have hq : Periodic.qParam 24 (τ : ℂ) = Periodic.qParam 1 (z : ℂ) := by
    unfold Periodic.qParam
    dsimp only [τ]
    rw [coe_scalePoint]
    congr 1
    push_cast
    ring
  have ht : etaThetaComponent τ 1 = splitJacobiEta z := by
    rw [splitJacobiEta, splitJacobiScalar_eq_one, etaThetaComponent, mul_comm]
    rfl
  rwa [hq, ht, etaThetaIntegralSeries_one] at h

end NewmanParity
