module

public import NewmanParity.CMRationalApprox
public import NewmanParity.CMRationalConstants
public import NewmanParity.EtaAnalyticTail
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Certified truncations for the analytic CM invariant

The exponential is evaluated by rescaling to a disk of radius one half and
then taking a natural power. The eta factor uses finite Euler products. In
both cases, arithmetic precision is refined separately from truncation depth.
-/

public section

open Filter
open scoped Topology BigOperators

namespace NewmanParity.CMRationalApprox

variable {z w : ℂ}

private theorem realSeq_contains {x : ℝ} (f r : ℕ → ℚ)
    (h : ∀ n, |x - (f n : ℝ)| ≤ (r n : ℝ)) (n : ℕ) :
    (⟨⟨f n, 0⟩, r n⟩ : CMRationalBall).Contains (x : ℂ) := by
  change ‖(x : ℂ) - CMRationalComplex.embed ⟨f n, 0⟩‖ ≤ (r n : ℝ)
  simpa only [CMRationalComplex.embed_eq, Rat.cast_zero, zero_mul, add_zero,
    ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h n

/-- Lift rational approximations to a real constant to complex disk approximations. -/
@[expose] def ofRealSeq (f r : ℕ → ℚ)
    (h : ∃ x : ℝ, ∀ n, |x - (f n : ℝ)| ≤ (r n : ℝ))
    (ht : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 0)) : CMRationalApprox where
  ball n := ⟨⟨f n, 0⟩, r n⟩
  encloses := by
    obtain ⟨x, hx⟩ := h
    exact ⟨(x : ℂ), realSeq_contains f r hx⟩
  radius_tendsto := ht

theorem ofRealSeq_approximates {x : ℝ} {f r : ℕ → ℚ}
    (hx : ∀ n, |x - (f n : ℝ)| ≤ (r n : ℝ)) (h) (ht) :
    (ofRealSeq f r h ht).Approximates (x : ℂ) := realSeq_contains f r hx

/-- The rational dyadic square-root approximation as a sequence of disks. -/
@[expose] def sqrt (D : ℕ) : CMRationalApprox :=
  ofRealSeq (cmRationalSqrt D) (fun n ↦ (1 / 2)^n)
    ⟨Real.sqrt D, fun n ↦ by simpa using (abs_sqrt_sub_cmRationalSqrt_lt D n).le⟩
    (by simpa using dyadic_tendsto)

theorem sqrt_approximates (D : ℕ) : (sqrt D).Approximates (Real.sqrt D : ℂ) :=
  ofRealSeq_approximates (fun n ↦ by simpa using (abs_sqrt_sub_cmRationalSqrt_lt D n).le) _ _

/-- The rational arctangent approximations to π as disks. -/
@[expose] def pi : CMRationalApprox :=
  ofRealSeq cmRationalPi (fun n ↦ 16 * (1 / 2)^n)
    ⟨Real.pi, fun n ↦ by simpa using abs_pi_sub_cmRationalPi_le n⟩
    (by simpa using dyadic_tendsto.const_mul (16 : ℝ))

theorem pi_approximates : pi.Approximates (Real.pi : ℂ) :=
  ofRealSeq_approximates (fun n ↦ by simpa using abs_pi_sub_cmRationalPi_le n) _ _

/-- The finite Taylor polynomial for the complex exponential. -/
@[expose] def expPartial (A : CMRationalApprox) : ℕ → CMRationalApprox
  | 0 => ofRat 0
  | k + 1 => (expPartial A k).add ((A.pow k).mul (ofRat (1 / (k.factorial : ℚ))))

theorem expPartial_approximates {A : CMRationalApprox} (ha : A.Approximates z) (n : ℕ) :
    (expPartial A n).Approximates (∑ k ∈ Finset.range n, z ^ k / k.factorial) := by
  induction n with
  | zero => simpa only [expPartial, Finset.range_zero, Finset.sum_empty, Rat.cast_zero] using
      ofRat_approximates 0
  | succ k ih =>
    simpa [expPartial, Finset.sum_range_succ, div_eq_mul_inv] using
      ih.add ((ha.pow k).mul (ofRat_approximates (1 / (k.factorial : ℚ))))

private theorem exp_tail {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (n : ℕ) :
    ‖Complex.exp z - ∑ k ∈ Finset.range n, z ^ k / k.factorial‖ ≤
      2 * (1 / 2 : ℝ)^n := by
  have hn : (1 : ℝ) ≤ n.succ := by exact_mod_cast Nat.succ_pos n
  have hh : ‖z‖ / n.succ ≤ 1 / 2 := (div_le_self (norm_nonneg _) hn).trans hz
  refine (Complex.exp_bound' hh).trans ?_
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  calc
    ‖z‖ ^ n / (n.factorial : ℝ) * 2 ≤ ‖z‖ ^ n * 2 := by
      gcongr
      exact div_le_self (by positivity) hf
    _ ≤ 2 * (1 / 2 : ℝ)^n := by
      rw [mul_comm 2]
      gcongr

/-- Compute the complex exponential on `‖z‖ ≤ 1/2`. -/
@[expose] def expSmall (A : CMRationalApprox)
    (h : ∃ z : ℂ, A.Approximates z ∧ ‖z‖ ≤ 1 / 2) : CMRationalApprox :=
  ofTruncation (expPartial A) (fun n ↦ 2 * (1 / 2)^n)
    (by obtain ⟨z, hz, hsmall⟩ := h
        exact ⟨Complex.exp z, fun n ↦ ⟨_, expPartial_approximates hz n, by
          simpa using exp_tail hsmall n⟩⟩)
    (by simpa using dyadic_tendsto.const_mul (2 : ℝ))

theorem expSmall_approximates {A : CMRationalApprox} (ha : A.Approximates z)
    (hz : ‖z‖ ≤ 1 / 2) (h) : (A.expSmall h).Approximates (Complex.exp z) :=
  ofTruncation_approximates (expPartial_approximates ha)
    (fun n ↦ by simpa using exp_tail hz n) _ _

/-- A computable rescaling from any input disk to the Taylor disk. -/
@[expose] def expScale (A : CMRationalApprox) : ℕ :=
  2 * (⌈(A.ball 0).center.size + (A.ball 0).radius⌉₊ + 1)

private theorem expScale_pos (A : CMRationalApprox) : 0 < A.expScale := by
  simp only [expScale]
  positivity

private theorem norm_expScaled_le {A : CMRationalApprox} (ha : A.Approximates z) :
    ‖z * (↑(1 / (A.expScale : ℚ)) : ℂ)‖ ≤ 1 / 2 := by
  have hk : (0 : ℝ) < A.expScale := by exact_mod_cast expScale_pos A
  have hceil := Nat.le_ceil ((A.ball 0).center.size + (A.ball 0).radius)
  have hceil' : ((A.ball 0).center.size : ℝ) + ((A.ball 0).radius : ℝ) ≤
      (⌈(A.ball 0).center.size + (A.ball 0).radius⌉₊ : ℝ) := by
    exact_mod_cast hceil
  have hnorm := (ha 0).norm_le.trans hceil'
  have hk' : (A.expScale : ℝ) =
      2 * ((⌈(A.ball 0).center.size + (A.ball 0).radius⌉₊ : ℝ) + 1) := by
    simp [expScale]
  rw [Complex.norm_mul, Complex.norm_ratCast]
  push_cast
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (A.expScale : ℝ)),
    mul_one_div, div_le_iff₀ hk, hk']
  linarith

/-- The complex exponential on an arbitrary certified input, by a finite rescaling. -/
@[expose] def exp (A : CMRationalApprox) : CMRationalApprox :=
  ((A.mul (ofRat (1 / (A.expScale : ℚ)))).expSmall (by
    obtain ⟨z, hz⟩ := A.encloses
    exact ⟨_, Approximates.mul (z := z) hz (ofRat_approximates _), norm_expScaled_le hz⟩)).pow
    A.expScale

theorem exp_approximates {A : CMRationalApprox} (ha : A.Approximates z) :
    A.exp.Approximates (Complex.exp z) := by
  have hsmall := norm_expScaled_le ha
  have hscaled := ha.mul (ofRat_approximates (1 / (A.expScale : ℚ)))
  have h := (expSmall_approximates hscaled hsmall ⟨_, hscaled, hsmall⟩).pow A.expScale
  change A.exp.Approximates _ at h
  convert h using 2
  rw [← Complex.exp_natCast_mul]
  congr 1
  have hk : (A.expScale : ℂ) ≠ 0 := by exact_mod_cast (expScale_pos A).ne'
  push_cast
  field_simp

/-- Finite Euler products for the analytic eta factor. -/
@[expose] def etaPartial (A : CMRationalApprox) : ℕ → CMRationalApprox
  | 0 => ofRat 1
  | k + 1 => (etaPartial A k).mul ((ofRat 1).sub (A.pow (k + 1)))

theorem etaPartial_approximates {A : CMRationalApprox} (ha : A.Approximates z) (n : ℕ) :
    (etaPartial A n).Approximates (∏ k ∈ Finset.range n, (1 - z ^ (k + 1))) := by
  induction n with
  | zero => simpa only [etaPartial, Finset.range_zero, Finset.prod_empty, Rat.cast_one] using
      ofRat_approximates 1
  | succ k ih =>
    simpa only [etaPartial, Finset.prod_range_succ, Rat.cast_one] using
      ih.mul ((ofRat_approximates 1).sub (ha.pow (k + 1)))

/-- Compute the actual analytic eta product on `‖q‖ ≤ 1/2`. -/
@[expose] def eta (A : CMRationalApprox) (h : ∃ z : ℂ, A.Approximates z ∧ ‖z‖ ≤ 1 / 2) :
    CMRationalApprox :=
  ofTruncation (etaPartial A) (fun n ↦ 3 * (1 / 2)^n)
    (by obtain ⟨z, hz, hsmall⟩ := h
        exact ⟨etaProductAnalytic z, fun n ↦ ⟨_, etaPartial_approximates hz n, by
          simpa using norm_etaProductAnalytic_sub_partial_le hsmall n⟩⟩)
    (by simpa using dyadic_tendsto.const_mul (3 : ℝ))

theorem eta_approximates {A : CMRationalApprox} (ha : A.Approximates z)
    (hz : ‖z‖ ≤ 1 / 2) (h) : (A.eta h).Approximates (etaProductAnalytic z) :=
  ofTruncation_approximates (etaPartial_approximates ha)
    (fun n ↦ by simpa using norm_etaProductAnalytic_sub_partial_le hz n) _ _

end NewmanParity.CMRationalApprox
