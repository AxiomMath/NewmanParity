module

public import NewmanParity.JacobiTorsionEisenstein
public import NewmanParity.LZJacobiIntegralLedger
import all NewmanParity.JacobiTorsionEisenstein
import all NewmanParity.JacobiComponentGrowth
import NewmanParity.PowerSeriesAnalyticSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact extraction of the unit elliptic frequencies

The ordinary width-one coefficient is a finite Laurent row. Averaging the
elliptic arguments `u` and `−u` uses the evenness of the actual Jacobi
function; the real sixth roots of unity then project onto frequencies
prime to six with no residual multiplicity.
-/

public section

open Complex Function PowerSeries UpperHalfPlane
open scoped ArithmeticFunction.sigma BigOperators Real

namespace NewmanParity

/-- Both signs of an elliptic frequency contribute equally. -/
theorem zagierJacobiSixActualCoeff_neg (m : ℕ) (r : ℤ) :
    zagierJacobiSixActualCoeff m (-r) = zagierJacobiSixActualCoeff m r := by
  rw [← qExpansion_zagierJacobiSixEllipticCoeff, ← qExpansion_zagierJacobiSixEllipticCoeff]
  simp only [zagierJacobiSixEllipticCoeff_neg]

private theorem qExpansion_zagierJacobiSixEllipticCoeff_shift (r k : ℤ)
    (h : 0 ≤ 6 * k ^ 2 + r * k) :
    qExpansion 1 (fun z ↦ zagierJacobiSixEllipticCoeff z (r + 12 * k)) =
      X ^ (6 * k ^ 2 + r * k).toNat * qExpansion 1 (fun z ↦ zagierJacobiSixEllipticCoeff z r) := by
  let e := (6 * k ^ 2 + r * k).toNat
  let f (r : ℤ) := fun z : ℍ ↦ zagierJacobiSixEllipticCoeff z r
  ext m
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := f (r + 12 * k))
    (c := fun n ↦ (X ^ e * qExpansion 1 (f r)).coeff n) one_pos
    (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (periodic_zagierJacobiSixEllipticCoeff _) (mdifferentiable_zagierJacobiSixEllipticCoeff _)
      (bdd_zagierJacobiSixEllipticCoeff _)) ?_ m
  intro z
  have hz : PowerSeriesHasSum (qExpansion 1 (f r)) (Periodic.qParam 1 (z : ℂ)) (f r z) := by
    simpa only [PowerSeriesHasSum, smul_eq_mul] using UpperHalfPlane.hasSum_qExpansion
      one_pos (periodic_zagierJacobiSixEllipticCoeff r)
      (mdifferentiable_zagierJacobiSixEllipticCoeff r) (bdd_zagierJacobiSixEllipticCoeff r) z
  have he := hz.X_pow_mul e
  have hf : f (r + 12 * k) z = Periodic.qParam 1 (z : ℂ) ^ e * f r z := by
    dsimp only [f]
    rw [zagierJacobiSixEllipticCoeff_shift, Periodic.qParam, ← exp_natCast_mul]
    congr 2
    have he : (e : ℤ) = 6 * k ^ 2 + r * k := Int.toNat_of_nonneg h
    rw [← Int.cast_natCast, he]
    push_cast
    ring
  simpa only [hf, PowerSeriesHasSum, smul_eq_mul] using he

/-- The global support of the actual index-six coefficient is bounded by
`r² ≤ 24m + 1`. This extends the checked polar jet by elliptic translation. -/
theorem zagierJacobiSixActualCoeff_zero_of_polar {m : ℕ} {r : ℤ}
    (hpolar : 24 * (m : ℤ) + 1 < r ^ 2) : zagierJacobiSixActualCoeff m r = 0 := by
  let j := (r + 6) % 12 - 6
  let k := (r + 6) / 12
  let h : ℤ := 6 * k ^ 2 + j * k
  have hj₁ : -6 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 6 := by dsimp [j]; omega
  have hr : r = j + 12 * k := by dsimp [j,k]; omega
  have h₀ : 0 ≤ h := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hz : 6 * k + j ≤ 0 := by omega
      calc
        0 ≤ k * (6 * k + j) := mul_nonneg_of_nonpos_of_nonpos hk.le hz
        _ = h := by dsimp [h]; ring
    · simp [h, hk]
    · have hz : 0 ≤ 6 * k + j := by omega
      calc
        0 ≤ k * (6 * k + j) := mul_nonneg hk.le hz
        _ = h := by dsimp [h]; ring
  have hsq : r ^ 2 = j ^ 2 + 24 * h := by rw [hr]; dsimp [h]; ring
  rw [← qExpansion_zagierJacobiSixEllipticCoeff, hr,
    qExpansion_zagierJacobiSixEllipticCoeff_shift j k h₀, PowerSeries.coeff_X_pow_mul']
  by_cases hm : h.toNat ≤ m
  · rw [ite_eq_left hm, qExpansion_zagierJacobiSixEllipticCoeff]
    apply zagierJacobiSixActualCoeff_polar_zero hj₁ hj₂
    have ht : (h.toNat : ℤ) = h := Int.toNat_of_nonneg h₀
    rw [Nat.cast_sub hm, ht]
    omega
  · rw [ite_eq_right hm]

private theorem exp_pair_cos (x : ℝ) (r : ℤ) :
    exp (2 * π * I * (r : ℂ) * (x : ℂ)) + exp (2 * π * I * (r : ℂ) * ((-x : ℝ) : ℂ)) =
      2 * (Real.cos (2 * π * (r : ℝ) * x) : ℂ) := by
  rw [ofReal_cos, Complex.two_cos]
  push_cast
  congr 2 <;> ring

private theorem qExpansion_zagierJacobiSix_eq_cos_sum (m : ℕ) (x : ℝ) :
    (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff m =
      ∑ r ∈ zagierJacobiSixEllipticSupport m,
        zagierJacobiSixActualCoeff m r * (Real.cos (2 * π * (r : ℝ) * x) : ℂ) := by
  let A (x : ℝ) := (qExpansion 1 (fun τ ↦ zagierJacobiSix τ (x : ℂ))).coeff m
  have hA : A (-x) = A x := by simp [A, zagierJacobiSix_neg_elliptic]
  change A x = _
  calc
    A x = (A x + A (-x)) / 2 := by rw [hA]; ring
    _ = _ := by
      rw [show A x = _ from qExpansion_zagierJacobiSix_eq_elliptic_sum m x,
        show A (-x) = _ from qExpansion_zagierJacobiSix_eq_elliptic_sum m (-x),
        ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro r _
      rw [← mul_add, exp_pair_cos]
      ring

private noncomputable def cosineSix (r j : ℤ) : ℝ := Real.cos (2 * π * (r : ℝ) * (j : ℝ)/6)

private theorem cosineSix_reduce (r j : ℤ) :
    cosineSix r j = Real.cos (π * (((r * j) % 6 : ℤ) : ℝ) / 3) := by
  have hr : r * j = (r * j)%6 + 6 * ((r * j)/6) := (Int.emod_add_mul_ediv _ _).symm
  have h : (2 * π * (r : ℝ) * (j : ℝ) / 6) =
      π * (((r * j)%6 : ℤ) : ℝ) / 3 + (((r * j)/6 : ℤ) : ℝ) * (2 * π) := by
    have hc := congrArg (fun t : ℤ ↦ (t : ℝ)) hr
    push_cast at hc
    linear_combination (π / 3) * hc
  rw [cosineSix, h, Real.cos_add_int_mul_two_pi]

private theorem cosineSix_indicator (r : ℤ) :
    (1 - cosineSix r 3 - cosineSix r 2 + cosineSix r 1) / 3 =
      if Nat.Coprime r.natAbs 6 then 1 else 0 := by
  have hra : 0 ≤ r % 6 := Int.emod_nonneg _ (by decide)
  have hrb : r % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  have hg : r.gcd 6 = Nat.gcd r.natAbs 6 := rfl
  have h4 : Real.cos (π * 4 / 3) = -(1/2 : ℝ) := by
    rw [show π * 4 / 3 = π/3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have h5 : Real.cos (π * 5 / 3) = (1/2 : ℝ) := by
    rw [show π * 5 / 3 = 2 * π - π/3 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have h2 : Real.cos (π * 2 / 3) = -(1/2 : ℝ) := by
    rw [show π * 2 / 3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  simp only [cosineSix_reduce, Nat.Coprime, ← hg, ← Int.gcd_emod r 6, Int.mul_emod r]
  generalize hr : r % 6 = s at *
  interval_cases s <;> norm_num [h2, h4, h5, Real.cos_pi_div_three, Real.cos_pi]

private theorem coeff_torsionForm_cos (m : ℕ) (j : ℤ) :
    (qExpansion 1 (zagierJacobiSixTorsionForm j)).coeff m =
      ∑ r ∈ zagierJacobiSixEllipticSupport m,
        zagierJacobiSixActualCoeff m r * (cosineSix r j : ℂ) := by
  let x : ℝ := (j : ℝ) / 6
  have he : (zagierJacobiSixTorsionForm j : ℍ → ℂ) =
      (fun τ ↦ zagierJacobiSix τ (x : ℂ)) := by
    funext τ
    rw [zagierJacobiSixTorsionForm_apply]
    congr 1
    push_cast [x]
    rfl
  rw [he, qExpansion_zagierJacobiSix_eq_cos_sum]
  apply Finset.sum_congr rfl
  intro r _
  congr 3
  dsimp [cosineSix, x]
  ring

/-- The genuine torsion combination extracts exactly the unit frequencies
of the actual Jacobi form, including both signs. -/
theorem coeff_zagierJacobiSixUnitTorsionForm_eq_sum_support (m : ℕ) :
    (qExpansion 1 zagierJacobiSixUnitTorsionForm).coeff m =
      ∑ r ∈ (zagierJacobiSixEllipticSupport m).filter (fun r ↦ Nat.Coprime r.natAbs 6),
        zagierJacobiSixActualCoeff m r := by
  rw [← torsionQExpansion_apply, zagierJacobiSixUnitTorsionForm]
  simp only [map_smul, map_sub, map_add, torsionQExpansion_apply, PowerSeries.smul_eq_C_mul,
    PowerSeries.coeff_C_mul, coeff_torsionForm_cos]
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have hc := congrArg (fun z : ℝ ↦ (z : ℂ)) (cosineSix_indicator r)
  push_cast at hc
  have h0 : cosineSix r 0 = 1 := by simp [cosineSix]
  rw [h0, ofReal_one]
  simp only [← mul_sub, ← mul_add]
  calc
    _ = zagierJacobiSixActualCoeff m r *
        ((1 - (cosineSix r 3 : ℂ) - (cosineSix r 2 : ℂ) + (cosineSix r 1 : ℂ)) / 3) := by ring
    _ = _ := by rw [hc]; split <;> simp

/-- The exact Jacobi sum over the finite quadratic support and unit
elliptic frequencies. No nonpositive discriminants have been removed yet. -/
theorem sum_zagierJacobiSixActualCoeff_units (m : ℕ) :
    ∑ r ∈ (Finset.Icc (-(m : ℤ) - 12) ((m : ℤ) + 12)).filter
      (fun r ↦ Nat.Coprime r.natAbs 6 ∧ r ^ 2 ≤ 24 * (m : ℤ) + 1),
      zagierJacobiSixActualCoeff m r = (zagierJacobiSixUnitEisensteinSeries.coeff m : ℂ) := by
  have h := congrArg (PowerSeries.coeff m) qExpansion_zagierJacobiSixUnitTorsionForm
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at h
  rw [← h, coeff_zagierJacobiSixUnitTorsionForm_eq_sum_support]
  symm
  apply Finset.sum_subset
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    have hz : r ^ 2 ≤ 24 * (m : ℤ) + 1 := by
      by_contra! h
      exact (mem_zagierJacobiSixEllipticSupport m r).mp hr.1
        (zagierJacobiSixActualCoeff_zero_of_polar h)
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hr.2, hz⟩
    · by_contra! h
      have hp := mul_nonneg (show 0 ≤ -(m : ℤ) - 12-r by omega)
        (show 0 ≤ (m : ℤ) + 12-r by omega)
      nlinarith [sq_nonneg (m : ℤ)]
    · by_contra! h
      have hp := mul_nonneg (show 0 ≤ r-((m : ℤ) + 12) by omega)
        (show 0 ≤ r + ((m : ℤ) + 12) by omega)
      nlinarith [sq_nonneg (m : ℤ)]
  · intro r hr hr'
    have hc := (Finset.mem_filter.mp hr).2.1
    by_contra hn
    exact hr' (Finset.mem_filter.mpr ⟨(mem_zagierJacobiSixEllipticSupport m r).mpr hn, hc⟩)

/-- An elliptic frequency is prime to six precisely when its square is one
modulo six. Both signs are allowed. -/
theorem jacobiUnit_iff_square_mod_six (r : ℤ) :
    Nat.Coprime r.natAbs 6 ↔ r ^ 2 % 6 = 1 := by
  have hg : r.gcd 6 = Nat.gcd r.natAbs 6 := rfl
  have ha := Int.emod_nonneg r (by decide : (6 : ℤ) ≠ 0)
  have hb := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 6)
  rw [Nat.Coprime, ← hg, ← Int.gcd_emod r 6, pow_two, Int.mul_emod r r 6]
  generalize h : r % 6 = j at *
  interval_cases j <;> decide

private theorem zagierJacobiSixActualCoeff_boundary_base_one :
    zagierJacobiSixActualCoeff 0 1 = 1 := by
  have h := three_mul_zagierJacobiSixActualCoeff (n := 0) (by decide) 1
  rw [polar_jet_coeff 0 1 (by decide)] at h
  norm_num at h
  exact h

private theorem zagierJacobiSixActualCoeff_boundary_base_five :
    zagierJacobiSixActualCoeff 1 5 = 1 := by
  have h := three_mul_zagierJacobiSixActualCoeff (n := 1) (by decide) 5
  rw [polar_jet_coeff 1 5 (by decide)] at h
  norm_num at h
  exact h

/-- Every boundary term with discriminant `−1` has actual Jacobi coefficient
one, including indices outside the standard residue window. -/
theorem zagierJacobiSixActualCoeff_boundary {m : ℕ} {r : ℤ}
    (hboundary : r ^ 2 = 24 * (m : ℤ) + 1) : zagierJacobiSixActualCoeff m r = 1 := by
  let j := (r + 6) % 12 - 6
  let k := (r + 6) / 12
  let h : ℤ := 6 * k ^ 2 + j * k
  have hj₁ : -6 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 5 := by dsimp [j]; omega
  have hr : r = j + 12 * k := by dsimp [j, k]; omega
  have h₀ : 0 ≤ h := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hz : 6 * k + j ≤ 0 := by omega
      calc
        0 ≤ k * (6 * k + j) := mul_nonneg_of_nonpos_of_nonpos hk.le hz
        _ = h := by dsimp [h]; ring
    · simp [h, hk]
    · have hz : 0 ≤ 6 * k + j := by omega
      calc
        0 ≤ k * (6 * k + j) := mul_nonneg hk.le hz
        _ = h := by dsimp [h]; ring
  have hsq : r ^ 2 = j ^ 2 + 24 * h := by rw [hr]; dsimp [h]; ring
  have hc : Nat.Coprime j.natAbs 6 := (jacobiUnit_iff_square_mod_six j).mpr (by omega)
  have hj : j = -5 ∨ j = -1 ∨ j = 1 ∨ j = 5 := by
    interval_cases j <;> norm_num [Nat.Coprime] at *
  have ht : (h.toNat : ℤ) = h := Int.toNat_of_nonneg h₀
  have hjq : 1 ≤ j ^ 2 := by rcases hj with (hle | hle | hle | hle) <;> rw [hle] <;> decide
  have hm : h.toNat ≤ m := by omega
  rw [← qExpansion_zagierJacobiSixEllipticCoeff, hr,
    qExpansion_zagierJacobiSixEllipticCoeff_shift j k h₀, PowerSeries.coeff_X_pow_mul',
    ite_eq_left hm, qExpansion_zagierJacobiSixEllipticCoeff]
  have hdiff : j ^ 2 = 24 * ((m - h.toNat : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_sub hm, ht]
    omega
  rcases hj with (hj | hj | hj | hj)
  · have h1 : m - h.toNat = 1 := by rw [hj] at hdiff; norm_num at hdiff; omega
    rw [h1, hj, zagierJacobiSixActualCoeff_neg, zagierJacobiSixActualCoeff_boundary_base_five]
  · have h0 : m - h.toNat = 0 := by rw [hj] at hdiff; norm_num at hdiff; omega
    rw [h0, hj, zagierJacobiSixActualCoeff_neg, zagierJacobiSixActualCoeff_boundary_base_one]
  · have h0 : m - h.toNat = 0 := by rw [hj] at hdiff; norm_num at hdiff; omega
    rw [h0, hj, zagierJacobiSixActualCoeff_boundary_base_one]
  · have h1 : m - h.toNat = 1 := by rw [hj] at hdiff; norm_num at hdiff; omega
    rw [h1, hj, zagierJacobiSixActualCoeff_boundary_base_five]

end NewmanParity
