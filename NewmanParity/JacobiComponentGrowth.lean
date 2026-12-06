module

public import NewmanParity.JacobiCuspInterchange
import all NewmanParity.LZJacobiWindow
import all NewmanParity.LZJacobiNormalization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.NormNum

/-!
# Growth of the theta coefficients

The finite polar range is tested over the integers, not just modulo two.
The resulting exact zeros bound the product of each normalized theta
component with the Dedekind eta function at infinity.
-/

public section

open Complex UpperHalfPlane ModularForm Filter
open scoped Real Topology

namespace NewmanParity

private def firstAllowedIndex (r : ℤ) : ℕ :=
  if r.natAbs ≤ 1 then 0 else if r.natAbs ≤ 5 then 1 else 2

private theorem polar_jet {R : Type*} [CommRing R] {q z w : R} (hq : q ^ 2 = 0)
    (hzw : z * w = 1) :
    zagierJacobiSixIntegral4 q z w =
      3 * (z + w - 2) + q * (3 * (z^5 + w^5) + 30 * (z^4 + w^4) +
        30 * (z^3 + w^3) - 36 * (z^2 + w^2) + 39 * (z + w) - 132) := by
  have hz (n : ℕ) (h : 2 ≤ n) : q ^ n = 0 := pow_eq_zero_of_le h hq
  have hp : jacobiProduct4 q z w = 1 - 2 * q * (z + w - 2) := by
    unfold jacobiProduct4
    simp only [hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), jacobiProductFactor4,
      jacobiFourthDenominator, zero_mul, sub_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), one_mul, mul_one]
    ring_nf
    simp [hz _ (by decide : 2 ≤ 3), hz _ (by decide : 2 ≤ 4), hz _ (by decide : 2 ≤ 5), hq]
  unfold zagierJacobiSixIntegral4
  simp only [hp, jacobiWeierstrassTail4, hz 2 (by decide), hz 3 (by decide), hz 4 (by decide),
    mul_zero, zero_mul, add_zero]
  let s := z + w - 2
  let P := 3 * (z^5 + w^5) + 30 * (z^4 + w^4) + 30 * (z^3 + w^3) -
    36 * (z^2 + w^2) + 39 * (z + w) - 132
  change zagierJacobiSixIntegral (s * (1 - 2 * q * s))
    (1 - 2 * q * s + s * (1 - 2 * q * s) * (q * s)) q q q = 3 * s + q * P
  have ht : (1 - 2 * q * s) * q = q := by linear_combination -2 * s * hq
  have hv : 1 - 2 * q * s + s * (1 - 2 * q * s) * (q * s) = 1 + q * (s^2 - 2*s) := by
    rw [mul_assoc s, ← mul_assoc (1 - 2 * q * s), ht]
    ring
  have hl : 3 * s^5 + 60 * s^4 + 375 * s^3 + 894 * s^2 + 720 * s = P := by
    dsimp only [s, P]
    linear_combination (15*(z+w)^3 + 120*(z+w)^2 - 15*(z+w)*(z*w) + 75*(z+w) -
      60*(z*w) - 132) * hzw
  have hpow (a b : R) (n : ℕ) : (a + q * b)^n = a^n + q * (n : R) * a^(n-1) * b := by
    cases n with
    | zero => simp
    | succ n =>
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (a + q * b), ih, pow_succ a, pow_succ a]
        simp only [Nat.succ_sub_one, Nat.cast_succ]
        linear_combination ((n : R) + 1) * a^n * b^2 * hq
  rw [hv, show s * (1 - 2 * q * s) = s + q * (-2*s^2) by ring]
  have hjet : ∀ s : R,
      zagierJacobiSixIntegral (s + q * (-2*s^2)) (1 + q * (s^2-2*s)) q q q =
        3*s + q*(3*s^5 + 60*s^4 + 375*s^3 + 894*s^2 + 720*s) := by
    intro x
    unfold zagierJacobiSixIntegral
    simp only [hq, hz 3 (by decide), mul_zero, zero_mul, add_zero, zero_add, hpow,
      Nat.reduceSub, one_pow, mul_one]
    ring_nf
    simp [hq, hz _ (by decide : 2 ≤ 3), hz _ (by decide : 2 ≤ 4)]
  have hh := hjet s
  rw [hl] at hh
  exact hh

set_option maxHeartbeats 800000 in
-- The exact two-row Laurent calculation distributes integer coefficients in a quotient.
private theorem polar_jet_coeff (n : ℕ) (r : ℤ) (hn₂ : n < 2) :
    (zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial ℤ)
      (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, r) =

      3 * (if n = 0 ∧ r = 1 then 1 else 0) +
      3 * (if n = 0 ∧ r = -1 then 1 else 0) -
      6 * (if n = 0 ∧ r = 0 then 1 else 0) +
      3 * (if n = 1 ∧ r = 5 then 1 else 0) +
      3 * (if n = 1 ∧ r = -5 then 1 else 0) +
      30 * (if n = 1 ∧ r = 4 then 1 else 0) +
      30 * (if n = 1 ∧ r = -4 then 1 else 0) +
      30 * (if n = 1 ∧ r = 3 then 1 else 0) +
      30 * (if n = 1 ∧ r = -3 then 1 else 0) -
      36 * (if n = 1 ∧ r = 2 then 1 else 0) -
      36 * (if n = 1 ∧ r = -2 then 1 else 0) +
      39 * (if n = 1 ∧ r = 1 then 1 else 0) +
      39 * (if n = 1 ∧ r = -1 then 1 else 0) -
      132 * (if n = 1 ∧ r = 0 then 1 else 0) := by
  let A := JacobiPolynomial ℤ
  let I : Ideal A := Ideal.span {jacobiMonomial 2 0}
  let proj := Ideal.Quotient.mk I
  let q : A := jacobiMonomial 1 0
  let z : A := jacobiMonomial 0 1
  let w : A := jacobiMonomial 0 (-1)
  let P := 3 * (z + w - 2) + q * (3 * (z^5 + w^5) + 30 * (z^4 + w^4) +
    30 * (z^3 + w^3) - 36 * (z^2 + w^2) + 39 * (z + w) - 132)
  have hq : (proj q)^2 = 0 := by
    dsimp only [q]
    rw [← map_pow, jacobiMonomial_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hzw : proj z * proj w = 1 := by
    dsimp only [z, w]
    rw [← map_mul, jacobiMonomial_mul, show (1 : ℤ) + (-1) = 0 by decide,
      add_zero, jacobiMonomial_zero_eq_one, map_one]
  have hm : zagierJacobiSixIntegral4 q z w - P ∈ I := by
    apply Ideal.Quotient.eq.mp
    simpa only [map_zagierJacobiSixIntegral4, P, map_add, map_mul, map_sub, map_pow, map_ofNat]
      using polar_jet hq hzw
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hm
  have hzero : (jacobiMonomial 2 0 * v).coeff (n,r) = 0 := by
    apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
    intro d hd
    have hd' := congrArg Prod.fst hd
    change 2 + d.1 = n at hd'
    omega
  rw [← hv, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at hzero
  change (zagierJacobiSixIntegral4 q z w).coeff (n,r) = _
  rw [hzero]
  have heval (k : ℤ) (m : ℕ) (j : ℤ) :
      ((k : JacobiPolynomial ℤ) * jacobiMonomial m j).coeff (n, r) =
        k * ((jacobiMonomial m j : A).coeff (n, r)) := by
    let ev : A →+ ℤ := (Finsupp.lapply (R := ℤ) (M := ℤ) (n, r)).toAddMonoidHom.comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
    rw [← zsmul_eq_mul]
    exact (ev.map_zsmul _ _).trans (zsmul_eq_mul _ _)
  have heval' (k : ℤ) : ((k : JacobiPolynomial ℤ)).coeff (n, r) =
      k * ((jacobiMonomial 0 0 : A).coeff (n, r)) := by
    simpa only [jacobiMonomial_zero_eq_one, mul_one] using heval k 0 0
  have hp : P.coeff (n, r) =
      3 * (if n = 0 ∧ r = 1 then 1 else 0) +
      3 * (if n = 0 ∧ r = -1 then 1 else 0) -
      6 * (if n = 0 ∧ r = 0 then 1 else 0) +
      3 * (if n = 1 ∧ r = 5 then 1 else 0) +
      3 * (if n = 1 ∧ r = -5 then 1 else 0) +
      30 * (if n = 1 ∧ r = 4 then 1 else 0) +
      30 * (if n = 1 ∧ r = -4 then 1 else 0) +
      30 * (if n = 1 ∧ r = 3 then 1 else 0) +
      30 * (if n = 1 ∧ r = -3 then 1 else 0) -
      36 * (if n = 1 ∧ r = 2 then 1 else 0) -
      36 * (if n = 1 ∧ r = -2 then 1 else 0) +
      39 * (if n = 1 ∧ r = 1 then 1 else 0) +
      39 * (if n = 1 ∧ r = -1 then 1 else 0) -
      132 * (if n = 1 ∧ r = 0 then 1 else 0) := by
    have hc : ∀ m s, (jacobiMonomial m s : A).coeff (n,r) =
        if n = m ∧ r = s then 1 else 0 := by
      intro m s
      simp only [jacobiMonomial_coeff, eq_comm]
    have hP : P = 3*z + 3*w - 6 + 3*(q*z^5) + 3*(q*w^5) +
        30*(q*z^4) + 30*(q*w^4) + 30*(q*z^3) + 30*(q*w^3) -
        36*(q*z^2) - 36*(q*w^2) + 39*(q*z) + 39*(q*w) - 132*q := by
      dsimp only [P]
      ring
    rw [hP]
    dsimp only [z, w, q, A] at *
    simp only [jacobiMonomial_pow, jacobiMonomial_mul, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_sub, Finsupp.add_apply, Finsupp.sub_apply]
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Int.reduceAdd, Int.reduceMul, Int.mul_neg,
      Int.mul_one, Int.zero_add]
    have h3 (m : ℕ) (j : ℤ) := heval 3 m j
    have h30 (m : ℕ) (j : ℤ) := heval 30 m j
    have h36 (m : ℕ) (j : ℤ) := heval 36 m j
    have h39 (m : ℕ) (j : ℤ) := heval 39 m j
    have h132 (m : ℕ) (j : ℤ) := heval 132 m j
    have h6 := heval' 6
    simp only [Int.cast_ofNat] at h3 h30 h36 h39 h132 h6
    simp only [h3, h30, h36, h39, h132, h6, hc]
  exact hp

/-- The first two unit-residue theta components have leading coefficient one. -/
theorem zagierJacobiSixActualCoeff_zero_one_and_one_five :
    zagierJacobiSixActualCoeff 0 1 = 1 ∧ zagierJacobiSixActualCoeff 1 5 = 1 := by
  have h₁ := three_mul_zagierJacobiSixActualCoeff (n := 0) (by decide) 1
  have h₅ := three_mul_zagierJacobiSixActualCoeff (n := 1) (by decide) 5
  rw [polar_jet_coeff _ _ (by decide)] at h₁ h₅
  norm_num at h₁ h₅
  exact ⟨h₁, h₅⟩

private theorem polar_jet_zero (n : ℕ) (r : ℤ) (hn : n < firstAllowedIndex r)
    (hn₂ : n < 2) :
    (zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial ℤ)
      (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, r) = 0 := by
  rw [polar_jet_coeff n r hn₂]
  have hn01 : n = 0 ∨ n = 1 := by omega
  rcases hn01 with rfl | rfl
  · have hr : r.natAbs > 1 := by unfold firstAllowedIndex at hn; split at hn <;> omega
    have h₀ : r ≠ 0 := by omega
    have h₁ : r ≠ 1 := by omega
    have hm₁ : r ≠ -1 := by omega
    simp [h₀, h₁, hm₁]
  · have hr : r.natAbs > 5 := by
      unfold firstAllowedIndex at hn
      split at hn <;> [omega; split at hn <;> omega]
    have hlo : r < -5 ∨ 5 < r := by omega
    have H (s : ℤ) (hs₁ : -5 ≤ s) (hs₂ : s ≤ 5) : r ≠ s := by omega
    simp only [Nat.one_ne_zero, false_and, ite_false, mul_zero, zero_add, sub_zero, true_and,
      H 0 (by decide) (by decide), H 1 (by decide) (by decide),
      H (-1) (by decide) (by decide), H 2 (by decide) (by decide),
      H (-2) (by decide) (by decide), H 3 (by decide) (by decide),
      H (-3) (by decide) (by decide), H 4 (by decide) (by decide),
      H (-4) (by decide) (by decide), H 5 (by decide) (by decide),
      H (-5) (by decide) (by decide)]


private theorem coeff_zero_below_firstAllowedIndex (r : ℤ) {n : ℕ}
    (hn : n < firstAllowedIndex r) : zagierJacobiSixActualCoeff n r = 0 := by
  have hn₂ : n < 2 := by
    unfold firstAllowedIndex at hn
    split at hn <;> [omega; split at hn <;> omega]
  have h := three_mul_zagierJacobiSixActualCoeff (n := n) (by omega) r
  rw [polar_jet_zero n r hn hn₂, Int.cast_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The actual Jacobi coefficients below the eta-compensated polar cutoff
vanish exactly, for the standard elliptic representatives. -/
theorem zagierJacobiSixActualCoeff_polar_zero {r : ℤ} (hr₁ : -6 ≤ r) (hr₂ : r ≤ 6)
    {n : ℕ} (hn : 24 * (n : ℤ) + 1 < r ^ 2) : zagierJacobiSixActualCoeff n r = 0 := by
  have h : ∀ j : Fin 13, ∀ n : Fin 3, let r := (j.val : ℤ) - 6
      24 * (n.val : ℤ) + 1 < r ^ 2 → n.val < firstAllowedIndex r := by decide +kernel
  have hprod : 0 ≤ (r + 6) * (6 - r) := mul_nonneg (by omega) (by omega)
  have hr2 : r ^ 2 ≤ 36 := by nlinarith [hprod]
  let j : Fin 13 := ⟨(r + 6).toNat, by omega⟩
  have hj : (j.val : ℤ) - 6 = r := by dsimp [j]; omega
  have h0 := h j ⟨n, by omega⟩
  simp only [hj] at h0
  exact coeff_zero_below_firstAllowedIndex r (h0 hn)

private theorem firstAllowedIndex_spec {r : ℤ} (hr₁ : -6 ≤ r) (hr₂ : r ≤ 6) :
    r ^ 2 ≤ 24 * (firstAllowedIndex r : ℤ) + 1 := by
  have h : ∀ j : Fin 13, let r := (j.val : ℤ) - 6
      r ^ 2 ≤ 24 * (firstAllowedIndex r : ℤ) + 1 := by decide +kernel
  let j : Fin 13 := ⟨(r + 6).toNat, by omega⟩
  have hj : (j.val : ℤ) - 6 = r := by dsimp [j]; omega
  simpa only [hj] using h j

private theorem exists_analytic_factor_ellipticCoeff (r : ℤ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ τ in atImInfty,
      zagierJacobiSixEllipticCoeff τ r =
        Function.Periodic.qParam 1 (τ : ℂ) ^ firstAllowedIndex r *
          g (Function.Periodic.qParam 1 (τ : ℂ)) := by
  let f := fun τ : ℍ ↦ zagierJacobiSixEllipticCoeff τ r
  have hper := periodic_zagierJacobiSixEllipticCoeff r
  have hhol := mdifferentiable_zagierJacobiSixEllipticCoeff r
  have hb := bdd_zagierJacobiSixEllipticCoeff r
  have hA := analyticAt_cuspFunction_zero one_pos hper hhol hb
  have ho : (firstAllowedIndex r : ENat) ≤ analyticOrderAt (cuspFunction 1 f) 0 := by
    rw [analyticOrderAt_eq_qExpansion_order one_pos hper hhol hb, PowerSeries.nat_le_order_iff]
    intro n hn
    rw [qExpansion_zagierJacobiSixEllipticCoeff]
    exact coeff_zero_below_firstAllowedIndex r hn
  obtain ⟨g, hg, h⟩ := (natCast_le_analyticOrderAt hA).mp ho
  refine ⟨g, hg, ?_⟩
  filter_upwards [(qParam_tendsto_atImInfty one_pos).eventually h] with τ hτ
  simpa only [eq_cuspFunction τ one_ne_zero hper, sub_zero, smul_eq_mul] using hτ

private theorem eventually_norm_le_const {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ ‖g 0‖ + 1 :=
  (hg.norm.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h ↦ h.le

private theorem eta_eq_euler_times_q (τ : ℍ) :
    η (τ : ℂ) = Function.Periodic.qParam 24 (τ : ℂ) *
      etaProductAnalytic (Function.Periodic.qParam 1 (τ : ℂ)) := by
  simp [ModularForm.eta, ModularForm.eta_q, etaProductAnalytic]

private theorem bdd_eta_mul_thetaComponent_of_representative {r : ℤ} (hr₁ : -6 ≤ r) (hr₂ : r ≤ 6) :
    IsBoundedAtImInfty (fun τ ↦ η (τ : ℂ) * zagierJacobiSixThetaComponent τ r) := by
  obtain ⟨g, hg, h⟩ := exists_analytic_factor_ellipticCoeff r
  have hq := qParam_tendsto_atImInfty one_pos
  have heta : ContinuousAt etaProductAnalytic 0 := by
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    exact differentiableOn_etaProductAnalytic.differentiableAt (Metric.ball_mem_nhds 0 one_pos)
  have hg' := hq.eventually (eventually_norm_le_const hg.continuousAt)
  have he' := hq.eventually (eventually_norm_le_const heta)
  let C := ‖etaProductAnalytic 0‖ + 1
  let B := ‖g 0‖ + 1
  have hbound : ∀ᶠ τ : ℍ in atImInfty, ‖η (τ : ℂ) * zagierJacobiSixThetaComponent τ r‖ ≤ C * B := by
    filter_upwards [h, hg', he'] with τ hτ hgτ heτ
    let q := Function.Periodic.qParam 1 (τ : ℂ)
    let m := firstAllowedIndex r
    have hreal : (r : ℝ) ^ 2 ≤ 24 * (m : ℝ) + 1 := by
      exact_mod_cast firstAllowedIndex_spec hr₁ hr₂
    have hp : ‖Function.Periodic.qParam 24 (τ : ℂ)‖ *
        ‖exp (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24)‖ * ‖q‖ ^ m ≤ 1 := by
      rw [Function.Periodic.norm_qParam, norm_exp, show ‖q‖ =
        Real.exp (-2 * π * τ.im) by simp [q, Function.Periodic.norm_qParam], ← Real.exp_natCast_mul,
        ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      have hRe : (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24).re =
          2 * π * τ.im * (r : ℝ)^2 / 24 := by
        norm_num [pow_two, div_re, mul_re, mul_im]
        ring
      rw [hRe, show (τ : ℂ).im = τ.im from rfl]
      calc
        _ = (2 * π * τ.im) * ((r : ℝ)^2 - (24 * m + 1)) / 24 := by ring
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hreal)) (by norm_num)
    rw [eta_eq_euler_times_q, zagierJacobiSixThetaComponent, hτ]
    simp only [norm_mul, norm_pow]
    change ‖Function.Periodic.qParam 24 (τ : ℂ)‖ * ‖etaProductAnalytic q‖ *
      (‖exp (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24)‖ * (‖q‖^m * ‖g q‖)) ≤ C * B
    calc
      _ = (‖Function.Periodic.qParam 24 (τ : ℂ)‖ *
          ‖exp (-(2 : ℂ) * π * I * (r : ℂ)^2 * τ / 24)‖ * ‖q‖^m) *
          (‖etaProductAnalytic q‖ * ‖g q‖) := by ring
      _ ≤ 1 * (C * B) := mul_le_mul hp (mul_le_mul heτ hgτ (norm_nonneg _) (by positivity))
        (by positivity) zero_le_one
      _ = C * B := one_mul _
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp hbound
  exact isBoundedAtImInfty_iff.mpr ⟨C * B, A, hA⟩

/-- The Dedekind eta factor cancels the polar growth of every actual theta
component of Zagier's index-six Jacobi function. -/
theorem bdd_eta_mul_zagierJacobiSixThetaComponent (r : ℤ) :
    IsBoundedAtImInfty (fun τ ↦ η (τ : ℂ) * zagierJacobiSixThetaComponent τ r) := by
  let j := (r + 6) % 12 - 6
  let k := (r + 6) / 12
  have hj₁ : -6 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 6 := by dsimp [j]; omega
  have hr : r = j + 12 * k := by dsimp [j, k]; omega
  rw [hr]
  simpa only [zagierJacobiSixThetaComponent_shift] using
    bdd_eta_mul_thetaComponent_of_representative hj₁ hj₂

end NewmanParity
