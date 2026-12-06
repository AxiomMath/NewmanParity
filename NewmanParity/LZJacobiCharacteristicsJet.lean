module

public import NewmanParity.JacobiCharacteristics
public import NewmanParity.LZJacobiAnalytic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Integer- and half-integer characteristic sums at the cusp

We use `t = exp(πiτ)` so that the characteristic sums, after removing the
explicit exponential prefactor for first characteristic `1/2`, are analytic
in the single variable `t`.
-/

public section

open Complex UpperHalfPlane Filter
open scoped Topology Real

namespace NewmanParity

private noncomputable def sparseTaylor (e : ℕ → ℕ) (c : ℕ → ℂ) : ℕ → ℂ :=
  Function.extend e c 0

private theorem sparseTaylor_sum {e : ℕ → ℕ} (he : Function.Injective e) (c : ℕ → ℂ) (t : ℂ) :
    FormalMultilinearSeries.ofScalarsSum (sparseTaylor e c) t = ∑' m, c m * t ^ (e m) := by
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum, ← tsum_extend_zero he]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hn
    simp [sparseTaylor, Function.Injective.extend_apply he, smul_eq_mul]
  · simp [sparseTaylor, Function.extend_apply' _ _ _ hn, smul_eq_mul]

private theorem sparseTaylor_hasFPowerSeries {e : ℕ → ℕ} (c : ℕ → ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ k, ‖c k‖ ≤ B) :
    HasFPowerSeriesAt (FormalMultilinearSeries.ofScalarsSum (sparseTaylor e c))
      (FormalMultilinearSeries.ofScalars ℂ (sparseTaylor e c)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (sparseTaylor e c)
  let r : NNReal := ⟨1 / 2, by norm_num⟩
  have hr' : (r : ℝ) = 1 / 2 := rfl
  have hr0 : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < (r : ℝ) by rw [hr']; norm_num)
  have hr : 0 < (r : ENNReal) := ENNReal.coe_pos.mpr hr0
  have hrad : (r : ENNReal) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have hsum := (summable_geometric_of_lt_one (r := (r : ℝ)) (by rw [hr']; norm_num)
      (by rw [hr']; norm_num)).mul_left B
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
    rw [FormalMultilinearSeries.ofScalars_norm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases he : n ∈ Set.range e
    · obtain ⟨k, hk⟩ := he
      unfold sparseTaylor Function.extend
      simp only [dite_eq_left (show ∃ x, e x = n from ⟨k, hk⟩)]
      apply hc
    · simp [sparseTaylor, Function.extend_apply' _ _ _ he, hB]
  exact (p.hasFPowerSeriesOnBall (hr.trans_le hrad)).hasFPowerSeriesAt

private theorem integralCharacteristic_power_inj : Function.Injective (fun n : ℕ ↦ (n + 1)^2) :=
  ((strictMono_nat_of_lt_succ fun n ↦ by
    exact Nat.pow_lt_pow_left (by omega) (by decide)).injective)

private theorem halfCharacteristic_power_inj : Function.Injective (fun n : ℕ ↦ n * (n + 1)) :=
  ((strictMono_nat_of_lt_succ fun n ↦ by nlinarith).injective)

private noncomputable def integralCharacteristicCoeff (ζ : ℂ) (n : ℕ) : ℂ :=
  ζ ^ (n + 1) + ζ⁻¹ ^ (n + 1)

private noncomputable def halfCharacteristicCoeff (ζ : ℂ) (n : ℕ) : ℂ :=
  ζ ^ n + ζ⁻¹ ^ (n + 1)

private theorem norm_integralCharacteristicCoeff_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) :
    ‖integralCharacteristicCoeff ζ n‖ ≤ 2 := by
  simpa [integralCharacteristicCoeff, norm_pow, norm_inv, hζ,
    show (1 : ℝ) + 1 = 2 by norm_num] using
    norm_add_le (ζ ^ (n + 1)) (ζ⁻¹ ^ (n + 1))

private theorem norm_halfCharacteristicCoeff_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) (n : ℕ) :
    ‖halfCharacteristicCoeff ζ n‖ ≤ 2 := by
  simpa [halfCharacteristicCoeff, norm_pow, norm_inv, hζ, show (1 : ℝ) + 1 = 2 by norm_num] using
    norm_add_le (ζ ^ n) (ζ⁻¹ ^ (n + 1))

/-- The integer first-characteristic sum as a function of the cusp parameter `t`. -/
noncomputable def integralCharacteristicAnalytic (ζ t : ℂ) : ℂ :=
  1 + FormalMultilinearSeries.ofScalarsSum
    (sparseTaylor (fun m ↦ (m + 1)^2) (integralCharacteristicCoeff ζ)) t

/-- The half-integer first-characteristic sum with its exponential prefactor removed. -/
noncomputable def halfCharacteristicAnalytic (ζ : ℂ) : ℂ → ℂ :=
  FormalMultilinearSeries.ofScalarsSum
    (sparseTaylor (fun m ↦ m * (m + 1)) (halfCharacteristicCoeff ζ))

/-- The integer first-characteristic sum is holomorphic in `t` at the cusp. -/
theorem analyticAt_integralCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    AnalyticAt ℂ (integralCharacteristicAnalytic ζ) 0 := by
  exact (analyticAt_const (v := (1 : ℂ))).fun_add <|
    (sparseTaylor_hasFPowerSeries (integralCharacteristicCoeff ζ) (by norm_num)
      (norm_integralCharacteristicCoeff_le hζ)).analyticAt

/-- The normalized half-integer first-characteristic sum is holomorphic at the cusp. -/
theorem analyticAt_halfCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    AnalyticAt ℂ (halfCharacteristicAnalytic ζ) 0 :=
  (sparseTaylor_hasFPowerSeries (halfCharacteristicCoeff ζ) (by norm_num)
    (norm_halfCharacteristicCoeff_le hζ)).analyticAt

private theorem complexTaylor_sparse {e : ℕ → ℕ} {c : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ k, ‖c k‖ ≤ B) :
    complexTaylor (FormalMultilinearSeries.ofScalarsSum (sparseTaylor e c)) =
      PowerSeries.mk (sparseTaylor e c) := by
  have h := sparseTaylor_hasFPowerSeries (e := e) c hB hc
  have he := h.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries h
  ext n
  simpa only [coeff_complexTaylor, PowerSeries.coeff_mk, FormalMultilinearSeries.coeff_ofScalars]
    using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) he

/-- The exact `t`-Taylor expansion of the integer first-characteristic sum. -/
private theorem complexTaylor_integralCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (integralCharacteristicAnalytic ζ) =
      1 + PowerSeries.mk (sparseTaylor (fun m ↦ (m + 1)^2) (integralCharacteristicCoeff ζ)) := by
  unfold integralCharacteristicAnalytic
  have hS := (sparseTaylor_hasFPowerSeries (e := fun m ↦ (m + 1)^2)
    _ (by norm_num) (norm_integralCharacteristicCoeff_le hζ)).analyticAt
  rw [complexTaylor_add (analyticAt_const (v := (1 : ℂ))) hS,
    complexTaylor_sparse (by norm_num) (norm_integralCharacteristicCoeff_le hζ)]
  congr 1
  simpa using complexTaylor_eval (1 : Polynomial ℂ)

/-- The exact `t`-Taylor expansion of the normalized half-integer first-characteristic sum. -/
private theorem complexTaylor_halfCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (halfCharacteristicAnalytic ζ) =
      PowerSeries.mk (sparseTaylor (fun m ↦ m * (m + 1)) (halfCharacteristicCoeff ζ)) :=
  complexTaylor_sparse (by norm_num) (norm_halfCharacteristicCoeff_le hζ)

/-- A coefficient at degree `n` obtained by placing `c m` at degree `e m`,
when the degrees are at least their indices. -/
@[expose] def jacobiSparseSeries {R : Type*} [AddCommMonoid R] (e : ℕ → ℕ) (c : ℕ → R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), if e m = n then c m else 0

private theorem jacobiSparseSeries_eq {e : ℕ → ℕ} (he : Function.Injective e)
    (hle : ∀ m, m ≤ e m) (c : ℕ → ℂ) :
    jacobiSparseSeries e c = PowerSeries.mk (sparseTaylor e c) := by
  ext n
  simp only [jacobiSparseSeries, PowerSeries.coeff_mk]
  by_cases hn : n ∈ Set.range e
  · obtain ⟨m, rfl⟩ := hn
    rw [sparseTaylor, Function.Injective.extend_apply he, Finset.sum_eq_single m]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun h ↦ hb (he h))
    · exact fun hn ↦ (hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (hle m)))).elim
  · rw [sparseTaylor, Function.extend_apply' _ _ _ hn]
    exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right (fun h ↦ hn ⟨m, h⟩)

/-- The formal integer-characteristic expansion as a series in `t`. The
arguments stand for `ζ` and `ζ⁻¹`, respectively. -/
@[expose] noncomputable def jacobiIntegralSeries {R : Type*} [Semiring R] (z zi : R) : PowerSeries R :=
  1 + jacobiSparseSeries (fun m ↦ (m + 1)^2) (fun m ↦ z^(m+1) + zi^(m+1))

/-- The formal normalized half-integer characteristic expansion in `t`. -/
@[expose] def jacobiHalfSeries {R : Type*} [Semiring R] (z zi : R) : PowerSeries R :=
  jacobiSparseSeries (fun m ↦ m * (m + 1)) (fun m ↦ z^m + zi^(m+1))

/-- Change of coefficient ring in a sparse characteristic series. -/
@[simp] theorem map_jacobiSparseSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (e : ℕ → ℕ) (c : ℕ → R) :
    PowerSeries.map f (jacobiSparseSeries e c) = jacobiSparseSeries e (f ∘ c) := by
  ext n
  simp only [PowerSeries.coeff_map, jacobiSparseSeries, PowerSeries.coeff_mk, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  split <;> simp

/-- Change of coefficient ring in the integer characteristic. -/
@[simp] theorem map_jacobiIntegralSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (z zi : R) :
    PowerSeries.map f (jacobiIntegralSeries z zi) = jacobiIntegralSeries (f z) (f zi) := by
  simp [jacobiIntegralSeries, Function.comp_def]

/-- Change of coefficient ring in the half-integer characteristic. -/
@[simp] theorem map_jacobiHalfSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (z zi : R) :
    PowerSeries.map f (jacobiHalfSeries z zi) = jacobiHalfSeries (f z) (f zi) := by
  simp [jacobiHalfSeries, Function.comp_def]

/-- The integer characteristic's exact Taylor expansion in the formal series
used to evaluate the Jacobi coefficients. -/
theorem complexTaylor_integralCharacteristicSeries {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (integralCharacteristicAnalytic ζ) = jacobiIntegralSeries ζ ζ⁻¹ := by
  rw [complexTaylor_integralCharacteristicAnalytic hζ, jacobiIntegralSeries,
    jacobiSparseSeries_eq integralCharacteristic_power_inj (fun m ↦ by nlinarith)]
  rfl

/-- The half-integer characteristic's exact Taylor expansion in the formal
series used to evaluate the Jacobi coefficients. -/
theorem complexTaylor_halfCharacteristicSeries {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    complexTaylor (halfCharacteristicAnalytic ζ) = jacobiHalfSeries ζ ζ⁻¹ := by
  rw [complexTaylor_halfCharacteristicAnalytic hζ, jacobiHalfSeries,
    jacobiSparseSeries_eq halfCharacteristic_power_inj (fun m ↦ by nlinarith)]
  rfl

private theorem jacobiCharacteristic_tsum (a b τ u : ℂ) :
    jacobiCharacteristic a b τ u =
      ∑' n : ℤ, exp (π * I * ((n + a) ^ 2 * τ + 2 * (n + a) * (u + b))) := by
  rw [jacobiCharacteristic, jacobiTheta₂, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term, ← exp_add]
  congr 1
  ring

private theorem jacobiCharacteristic_half_term (n : ℤ) (τ v : ℂ) :
    exp (π * I * (((n : ℂ) + 1 / 2)^2 * τ + 2 * ((n : ℂ) + 1 / 2) * v)) =
      exp (π * I * (τ / 4 + v)) *
        (exp (2 * π * I * v) ^ n * exp (π * I * τ) ^ (n * (n + 1))) := by
  rw [← exp_intCast_mul, ← exp_intCast_mul, ← exp_add, ← exp_add]
  congr 1
  push_cast
  ring

/-- The half-integral characteristic differs from its ordinary `t`-power
series only by the displayed prefactor. Here `t = exp(πiτ)`. -/
theorem jacobiCharacteristic_half_eq (τ : ℍ) (u b : ℂ) :
    jacobiCharacteristic (1 / 2) b τ u =
      exp (π * I * ((τ : ℂ) / 4 + (u + b))) *
        halfCharacteristicAnalytic (exp (2 * π * I * (u + b))) (exp (π * I * (τ : ℂ))) := by
  let f := fun n : ℤ ↦ exp (π * I * (((n : ℂ) + 1 / 2)^2 * τ + 2 * ((n : ℂ) + 1 / 2) * (u+b)))
  have hf : Summable f := by
    refine (((summable_jacobiTheta₂_term_iff (u + (1 / 2) * τ + b) τ).2 τ.coe_im_pos).mul_left
      (exp (π * I * ((1 / 2 : ℂ)^2 * τ + 2 * (1 / 2) * (u+b))))).congr ?_
    intro n
    rw [jacobiTheta₂_term, ← exp_add]
    dsimp only [f]
    congr 1
    ring
  rw [jacobiCharacteristic_tsum]
  change (∑' n : ℤ, f n) = _
  rw [← tsum_nat_add_neg_add_one hf, halfCharacteristicAnalytic,
    sparseTaylor_sum halfCharacteristic_power_inj, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [f, jacobiCharacteristic_half_term, halfCharacteristicCoeff]
  have hp : (-(↑n + 1 : ℤ)) * (-(↑n + 1 : ℤ) + 1) = (↑(n * (n + 1)) : ℤ) := by
    push_cast
    ring
  have pp : (↑n : ℤ) * (↑n + 1) = (↑(n * (n + 1)) : ℤ) := by push_cast; rfl
  rw [hp, pp]
  simp only [← Nat.cast_succ, zpow_neg, zpow_natCast, inv_pow, Nat.succ_eq_add_one]
  ring

private theorem jacobiCharacteristic_zero_term (n : ℤ) (τ v : ℂ) :
    jacobiTheta₂_term n v τ = exp (2 * π * I * v) ^ n * exp (π * I * τ) ^ (n ^ 2) := by
  rw [jacobiTheta₂_term, ← exp_intCast_mul, ← exp_intCast_mul, ← exp_add]
  congr 1
  push_cast
  ring

/-- The integer characteristic is the ordinary `t`-power series, with
`t = exp(πiτ)` and `ζ = exp(2πi(u+b))`. -/
theorem jacobiCharacteristic_zero_eq (τ : ℍ) (u b : ℂ) :
    jacobiCharacteristic 0 b τ u =
      integralCharacteristicAnalytic (exp (2 * π * I * (u + b))) (exp (π * I * (τ : ℂ))) := by
  let f := fun n : ℤ ↦ jacobiTheta₂_term n (u + b) τ
  have hf : Summable f := (summable_jacobiTheta₂_term_iff _ _).mpr τ.coe_im_pos
  have hpos : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ f (-(n + 1 : ℤ))) :=
    hf.comp_injective (by
      intro n m h
      change -((n : ℤ) + 1) = -((m : ℤ) + 1) at h
      omega)
  have hpos' : Summable (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr hpos
  rw [jacobiCharacteristic]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, exp_zero, one_mul]
  rw [jacobiTheta₂]
  change (∑' n : ℤ, f n) = _
  rw [← tsum_nat_add_neg_add_one hf, hpos.tsum_add hneg, hpos.tsum_eq_zero_add,
    add_assoc, ← hpos'.tsum_add hneg, integralCharacteristicAnalytic,
    sparseTaylor_sum integralCharacteristic_power_inj]
  have h0 : f ((0 : ℕ) : ℤ) = 1 := by simp [f, jacobiTheta₂_term]
  rw [h0]
  congr 1
  apply tsum_congr
  intro n
  have hp : (-(↑n + 1 : ℤ)) ^ 2 = (↑((n + 1)^2 : ℕ) : ℤ) := by push_cast; ring
  have pp : ((↑n : ℤ) + 1) ^ 2 = (↑((n + 1)^2 : ℕ) : ℤ) := by push_cast; rfl
  dsimp only [f]
  simp only [jacobiCharacteristic_zero_term, integralCharacteristicCoeff]
  rw [hp, Nat.cast_add, Nat.cast_one, pp]
  simp only [← Nat.cast_succ, zpow_neg, zpow_natCast, inv_pow, Nat.succ_eq_add_one]
  ring

private theorem characteristicCoeff_term (c : ℂ) (n k : ℕ) :
    (PowerSeries.C c * PowerSeries.X ^ k).coeff n = if n = k then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split <;> simp

/-- The integer first-characteristic `t`-expansion through degree eight. -/
theorem coeff_integralCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) {n : ℕ} (hn : n < 9) :
    (complexTaylor (integralCharacteristicAnalytic ζ)).coeff n =
      (1 + PowerSeries.C (ζ + ζ⁻¹) * PowerSeries.X ^ 1 +
        PowerSeries.C (ζ^2 + ζ⁻¹^2) * PowerSeries.X ^ 4).coeff n := by
  rw [complexTaylor_integralCharacteristicAnalytic hζ]
  simp only [map_add (PowerSeries.coeff n), PowerSeries.coeff_mk, characteristicCoeff_term,
    add_assoc]
  congr 1
  let e := fun m : ℕ ↦ (m + 1)^2
  change sparseTaylor e (integralCharacteristicCoeff ζ) n = _
  by_cases h : n ∈ Set.range e
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 2 := by
      by_contra! hm
      have hh : 3^2 ≤ (m + 1)^2 := Nat.pow_le_pow_left (by omega) 2
      change (m + 1)^2 < 9 at hn
      omega
    rw [sparseTaylor, Function.Injective.extend_apply integralCharacteristic_power_inj]
    interval_cases m <;> simp [e, integralCharacteristicCoeff]
  · have h1 : n ≠ 1 := fun hn ↦ h ⟨0, by simpa [e] using hn.symm⟩
    have h4 : n ≠ 4 := fun hn ↦ h ⟨1, by simpa [e] using hn.symm⟩
    simp [sparseTaylor, Function.extend_apply' _ _ _ h, h1, h4]

/-- The normalized half-integer first-characteristic `t`-expansion through degree eight. -/
theorem coeff_halfCharacteristicAnalytic {ζ : ℂ} (hζ : ‖ζ‖ = 1) {n : ℕ} (hn : n < 9) :
    (complexTaylor (halfCharacteristicAnalytic ζ)).coeff n =
      (PowerSeries.C (1 + ζ⁻¹) * PowerSeries.X ^ 0 +
        PowerSeries.C (ζ + ζ⁻¹^2) * PowerSeries.X ^ 2 +
        PowerSeries.C (ζ^2 + ζ⁻¹^3) * PowerSeries.X ^ 6).coeff n := by
  rw [complexTaylor_halfCharacteristicAnalytic hζ]
  simp only [map_add (PowerSeries.coeff n), PowerSeries.coeff_mk, characteristicCoeff_term]
  let e := fun m : ℕ ↦ m * (m + 1)
  change sparseTaylor e (halfCharacteristicCoeff ζ) n = _
  by_cases h : n ∈ Set.range e
  · obtain ⟨m, rfl⟩ := h
    have hm : m < 3 := by
      by_contra! hm
      have hh : 3 * 4 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
      change m * (m + 1) < 9 at hn
      omega
    rw [sparseTaylor, Function.Injective.extend_apply halfCharacteristic_power_inj]
    interval_cases m <;> simp [e, halfCharacteristicCoeff]
  · have h0 : n ≠ 0 := fun hn ↦ h ⟨0, by simpa [e] using hn.symm⟩
    have h2 : n ≠ 2 := fun hn ↦ h ⟨1, by simpa [e] using hn.symm⟩
    have h6 : n ≠ 6 := fun hn ↦ h ⟨2, by simpa [e] using hn.symm⟩
    simp [sparseTaylor, Function.extend_apply' _ _ _ h, h0, h2, h6]

end NewmanParity
