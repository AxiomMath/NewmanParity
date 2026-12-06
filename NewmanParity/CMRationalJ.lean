module

public import NewmanParity.CMRationalAnalytic
public import NewmanParity.PositiveCMForms
public import NewmanParity.LevelThreeJ
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Computing genuine singular moduli by rational disks

The analytic coordinate is the checked level-three eta coordinate. The q
parameter lies in the disk of convergence by reduction of the quadratic form.
-/

public section

open Complex Function UpperHalfPlane

namespace NewmanParity

open CMRationalApprox

/-- Compute the CM point from the rational part and a dyadic square root. -/
@[expose] def cmPointApprox (D : ℕ) (a b : ℤ) : CMRationalApprox :=
  (ofRat (-(b : ℚ) / (2 * (a : ℚ)))).add
    ((CMRationalApprox.sqrt D).mul (exact ⟨0, 1 / (2 * (a : ℚ))⟩))

/-- The rational approximation is to the specified upper-half-plane root. -/
theorem cmPointApprox_approximates {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D) :
    (cmPointApprox D Q.a Q.b).Approximates (Q.point hd : ℂ) := by
  have h := (ofRat_approximates (-(Q.b : ℚ) / (2 * (Q.a : ℚ)))).add
    ((sqrt_approximates D).mul (exact_approximates ⟨0, 1 / (2 * (Q.a : ℚ))⟩))
  unfold cmPointApprox
  convert h using 1
  apply Complex.ext
  · rw [show ((Q.point hd : ℍ) : ℂ).re = (Q.point hd).re from rfl, Q.point_re hd]
    rw [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.ofReal_im,
      CMRationalComplex.embed_re]
    push_cast
    ring
  · rw [show ((Q.point hd : ℍ) : ℂ).im = (Q.point hd).im from rfl, Q.point_im hd]
    rw [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, CMRationalComplex.embed_im]
    push_cast
    ring

/-- Exponentiating the CM point in the width-one cusp coordinate. -/
@[expose] def cmQParamApprox (D : ℕ) (a b : ℤ) : CMRationalApprox :=
  (((ofRat 2).mul pi).mul (exact ⟨0, 1⟩) |>.mul (cmPointApprox D a b)).exp

theorem cmQParamApprox_approximates {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D) :
    (cmQParamApprox D Q.a Q.b).Approximates (Periodic.qParam 1 (Q.point hd : ℂ)) := by
  have hi : (exact ⟨0, 1⟩).Approximates I := by
    simpa using exact_approximates ⟨0, 1⟩
  simpa only [cmQParamApprox, Periodic.qParam, Complex.ofReal_one, div_one, Rat.cast_ofNat] using
    exp_approximates ((((ofRat_approximates 2).mul pi_approximates).mul hi).mul
      (cmPointApprox_approximates Q hd))

/-- Reduced points lie in the uniform disk for the analytic eta approximation. -/
theorem norm_qParam_cmPoint_le_half {D : ℕ} {Q : PositiveCMForm D} (hd : 0 < D)
    (hQ : 3 * Q.a ^ 2 ≤ (D : ℤ)) : ‖Periodic.qParam 1 (Q.point hd : ℂ)‖ ≤ 1 / 2 := by
  have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hD : (3 : ℝ) * (Q.a : ℝ)^2 ≤ D := by exact_mod_cast hQ
  have hs : (Q.a : ℝ) ≤ Real.sqrt D := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg D)]
    nlinarith [sq_nonneg (Q.a : ℝ)]
  have him : (1 / 2 : ℝ) ≤ (Q.point hd).im := by
    rw [Q.point_im hd, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q.a)]
    linarith only [hs]
  refine (Periodic.norm_qParam_le_of_one_half_le_im him).trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num
  exact (show (2 : ℝ) ≤ Real.pi + 1 by linarith [Real.pi_gt_three]).trans
    (Real.add_one_le_exp Real.pi)

/-- The Euler product does not vanish in the uniform truncation disk. -/
theorem eta_ne_zero_of_norm_le_half {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    etaProductAnalytic q ≠ 0 := by
  have hlt : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have hsum : Summable (fun n : ℕ ↦ -(q ^ (n + 1))) := by
    simpa only [pow_succ] using (summable_geometric_of_norm_lt_one hlt).mul_right q |>.neg
  unfold etaProductAnalytic
  simp only [sub_eq_add_neg]
  refine tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -(q ^ (n + 1))) ?_
    (by simpa only [summable_norm_iff] using hsum)
  intro n hn
  have hh : q ^ (n + 1) = 1 := by linear_combination -hn
  have hnorm : ‖q ^ (n + 1)‖ < 1 := by
    rw [Complex.norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  simp [hh] at hnorm

/-- Compute the actual level-three analytic eta coordinate of a reduced CM form. -/
@[expose] def cmLevelThreeTApprox {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D)
    (hQ : 3 * Q.a ^ 2 ≤ (D : ℤ)) :
    {A : CMRationalApprox // A.Approximates (levelThreeAnalyticT (Q.point hd))} := by
  let A := cmQParamApprox D Q.a Q.b
  have ha : A.Approximates (Periodic.qParam 1 (Q.point hd : ℂ)) :=
    cmQParamApprox_approximates Q hd
  have hq : Periodic.qParam 1 (Q.point hd : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hsmall : ‖Periodic.qParam 1 (Q.point hd : ℂ)‖ ≤ 1 / 2 := norm_qParam_cmPoint_le_half hd hQ
  have hsmall3 : ‖Periodic.qParam 1 (Q.point hd : ℂ) ^ 3‖ ≤ 1 / 2 := by
    rw [Complex.norm_pow]
    calc
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hsmall _
      _ ≤ 1 / 2 := by norm_num
  let B := A.eta ⟨_, ha, hsmall⟩
  let C := (A.pow 3).eta ⟨_, ha.pow 3, hsmall3⟩
  have hb : B.Approximates (etaProductAnalytic (Periodic.qParam 1 (Q.point hd : ℂ))) :=
    eta_approximates ha hsmall _
  have hc : C.Approximates (etaProductAnalytic (Periodic.qParam 1 (Q.point hd : ℂ) ^ 3)) :=
    eta_approximates (ha.pow 3) hsmall3 _
  have hn : C.EnclosesNonzero := ⟨_, eta_ne_zero_of_norm_le_half hsmall3, hc⟩
  refine ⟨((B.div C hn).pow 12).div A ⟨_, hq, ha⟩, ?_⟩
  let q := Periodic.qParam 1 (Q.point hd : ℂ)
  have heq : levelThreeAnalyticT (Q.point hd) =
      (etaProductAnalytic q / etaProductAnalytic (q ^ 3)) ^ 12 / q := by
    apply (eq_div_iff hq).mpr
    simpa only [q, etaRatioAnalytic, pow_one, Nat.one_mul, mul_comm] using
      qParam_mul_levelThreeAnalyticT (Q.point hd)
  rw [heq]
  exact ((hb.div hc hn).pow 12).div ha _

/-- Compute the classical modular `j` of a reduced CM form, not a surrogate invariant. -/
@[expose] def cmJApprox {D : ℕ} (Q : PositiveCMForm D) (hd : 0 < D) (hQ : 3 * Q.a ^ 2 ≤ (D : ℤ)) :
    {A : CMRationalApprox // A.Approximates (modularJ (Q.point hd))} := by
  let T := cmLevelThreeTApprox Q hd hQ
  have ht := T.property
  have hn : (T.val.pow 3).EnclosesNonzero :=
    ⟨_, pow_ne_zero 3 (levelThreeAnalyticT_ne_zero (Q.point hd)), ht.pow 3⟩
  let U := (T.val.add (ofRat 27)).mul ((T.val.add (ofRat 243)).pow 3)
  refine ⟨U.div (T.val.pow 3) hn, ?_⟩
  rw [modularJ_eq_levelThreeSourceJ, levelThreeSourceJ]
  simpa only [Rat.cast_ofNat] using
    (((ht.add (ofRat_approximates 27)).mul ((ht.add (ofRat_approximates 243)).pow 3)).div
      (ht.pow 3) hn)

end NewmanParity
