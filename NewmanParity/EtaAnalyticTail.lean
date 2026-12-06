module

public import NewmanParity.EtaAnalytic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A dyadic error estimate for the analytic eta product

Finite Euler products converge at a known rate on the closed disk of radius
one half. The estimate uses the difference of successive finite products and
sums a geometric majorant, with no numerical approximation of an exponential.
-/

public section

open Filter
open scoped BigOperators Topology

namespace NewmanParity

/-- On `‖q‖ ≤ 1/2`, truncating the Euler product for eta after `n` factors
has absolute error at most `3 * (1/2)^n`. -/
theorem norm_etaProductAnalytic_sub_partial_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (n : ℕ) :
    ‖etaProductAnalytic q - ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))‖ ≤
      3 * (1 / 2 : ℝ) ^ n := by
  let p (m : ℕ) : ℂ := ∏ k ∈ Finset.range m, (1 - q ^ (k + 1))
  let r : ℝ := 1 / 2
  have hr : 0 ≤ r := by norm_num [r]
  have hr1 : r = 1 / 2 := rfl
  have hp (m : ℕ) : p (m + 1) = p m * (1 - q ^ (m + 1)) :=
    Finset.prod_range_succ _ _
  have hpow (m : ℕ) : ‖q ^ m‖ ≤ r ^ m := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq _
  have hfactor (m : ℕ) : ‖(1 : ℂ) - q ^ m‖ ≤ 1 + r ^ m := by
    calc
      ‖(1 : ℂ) - q ^ m‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m‖ := norm_sub_le _ _
      _ ≤ 1 + r ^ m := by rw [norm_one]; exact add_le_add_right (hpow _) _
  have hdouble (m : ℕ) : r ^ m = 2 * r ^ (m + 1) := by
    rw [pow_succ, hr1]
    ring
  have hstrong (m : ℕ) : ‖p (m + 1)‖ ≤ 3 * (1 - r ^ (m + 1)) := by
    induction m with
    | zero =>
      simpa only [p, Finset.prod_range_one, Nat.zero_add, pow_one, hr1,
        show (3 : ℝ) * (1 - 1 / 2) = 1 + 1 / 2 by norm_num] using hfactor 1
    | succ m ih =>
      rw [hp (m + 1), norm_mul]
      calc
        ‖p (m + 1)‖ * ‖(1 : ℂ) - q ^ (m + 1 + 1)‖ ≤
            ‖p (m + 1)‖ * (1 + r ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_left (hfactor _) (norm_nonneg _)
        _ ≤ (3 * (1 - r ^ (m + 1))) * (1 + r ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ 3 * (1 - r ^ (m + 1 + 1)) := by
          rw [hdouble (m + 1)]
          nlinarith [sq_nonneg (r ^ (m + 1 + 1))]
  have hbound (m : ℕ) : ‖p m‖ ≤ 3 := by
    cases m with
    | zero => norm_num [p]
    | succ m => exact (hstrong m).trans (by nlinarith [pow_nonneg hr (m + 1)])
  have hstep (m : ℕ) : ‖p (m + 1) - p m‖ ≤ 3 * r ^ (m + 1) := by
    have heq : p (m + 1) - p m = -(p m * q ^ (m + 1)) := by rw [hp]; ring
    rw [heq, norm_neg, norm_mul]
    exact mul_le_mul (hbound _) (hpow _) (norm_nonneg _) (by norm_num)
  have hdiff (m : ℕ) (hm : n ≤ m) : ‖p m - p n‖ ≤ 3 * (r ^ n - r ^ m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      calc
        ‖p (m + 1) - p n‖ ≤ ‖p (m + 1) - p m‖ + ‖p m - p n‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ 3 * r ^ (m + 1) + 3 * (r ^ n - r ^ m) := add_le_add (hstep m) ih
        _ = 3 * (r ^ n - r ^ (m + 1)) := by rw [hdouble m]; ring
  have hsum : Summable (fun m : ℕ ↦ -(q ^ (m + 1))) := by
    have hgeom : Summable (fun m : ℕ ↦ q ^ m) :=
      summable_geometric_of_norm_lt_one (hq.trans_lt (by norm_num))
    simpa only [pow_succ] using (hgeom.mul_right q).neg
  have hprod : Multipliable (fun m : ℕ ↦ 1 - q ^ (m + 1)) := by
    simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hsum
  have hlim : Tendsto p atTop (𝓝 (etaProductAnalytic q)) := hprod.tendsto_prod_tprod_nat
  have hlim' : Tendsto (fun m ↦ ‖p m - p n‖) atTop (𝓝 ‖etaProductAnalytic q - p n‖) :=
    (hlim.sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim' <| (eventually_ge_atTop n).mono fun m hm ↦
    (hdiff m hm).trans (by nlinarith [pow_nonneg hr m])

end NewmanParity
