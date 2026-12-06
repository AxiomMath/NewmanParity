module

public import NewmanParity.JacobiSplitSymmetry
public import NewmanParity.JacobiSplitHolomorphy
import all NewmanParity.JacobiComponentGrowth
import Mathlib.NumberTheory.ModularForms.NormTrace
import all NewmanParity.EtaMultiplier
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.Ring

/-!
# The antisymmetric split component

The difference of the two split coefficients is an eigenvector of the
finite Fourier transform governing modular inversion.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm Filter Asymptotics
open Matrix.SpecialLinearGroup
open scoped MatrixGroups Real ModularForm Topology Manifold

namespace NewmanParity

private noncomputable def splitPhase : ℂ := exp (2 * π * I / 12)

private theorem splitPhase_pow_six : splitPhase ^ 6 = -1 := by
  rw [splitPhase, ← exp_natCast_mul, show ((6 : ℕ) : ℂ) * (2 * π * I / 12) = π * I by
    norm_num; ring, exp_pi_mul_I]

private theorem splitPhase_pow_twelve : splitPhase ^ 12 = 1 := by
  rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul, splitPhase_pow_six, neg_one_sq]

private theorem splitPhase_pow_mod (n : ℕ) : splitPhase ^ n = splitPhase ^ (n % 12) := by
  conv_lhs => rw [← Nat.mod_add_div n 12]
  rw [pow_add, pow_mul, splitPhase_pow_twelve, one_pow, mul_one]

private theorem exp_split_phase (r s : Fin 12) :
    exp (2 * π * I * r.val * s.val / 12) = splitPhase ^ (r.val * s.val % 12) := by
  rw [← splitPhase_pow_mod, splitPhase, ← exp_natCast_mul]
  congr 1
  push_cast
  ring

private theorem splitPhase_sq_ne_neg_one : splitPhase ^ 2 ≠ -1 := by
  intro h
  have heq : exp (2 * π * I / 3 - 0) = 1 := by
    rw [sub_zero, show (2 * π * I / 3 : ℂ) = ((2 : ℕ) : ℂ) * (2 * (2 * π * I / 12)) by
      norm_num; ring, exp_natCast_mul,
      show exp (2 * (2 * π * I / 12)) = splitPhase ^ 2 by
        rw [splitPhase, ← exp_natCast_mul]; norm_num,
      h, neg_one_sq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
  have hK : (2 * π * I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hk' : (1 / 3 : ℂ) = (k : ℂ) := by
    apply mul_right_cancel₀ hK
    simpa only [sub_zero, div_eq_mul_inv, one_mul, mul_comm] using hk
  norm_cast at hk'
  have hk'' : (1 : ℂ) = 3 * (k : ℂ) := by linear_combination 3 * hk'
  have hkInt : (1 : ℤ) = 3 * k := by exact_mod_cast hk''
  omega

private theorem splitPhase_difference_pow_four : (2 * (splitPhase - splitPhase ^ 5)) ^ 4 = 144 := by
  let x := splitPhase ^ 2
  have hx : x ^ 3 = -1 := by rw [show x ^ 3 = splitPhase ^ 6 by rw [← pow_mul],
    splitPhase_pow_six]
  have hne : x + 1 ≠ 0 := fun hz ↦ splitPhase_sq_ne_neg_one (eq_neg_of_add_eq_zero_left hz)
  have hp : (x + 1) * (x ^ 2 - x + 1) = 0 := by linear_combination hx
  have hp' := (mul_eq_zero.mp hp).resolve_left hne
  have hd : (splitPhase - splitPhase ^ 5) ^ 2 = 3 := by
    have h₁ : splitPhase ^ 10 = -(x ^ 2) := by
      rw [show (10 : ℕ) = 6 + 2 * 2 by decide, pow_add, pow_mul, splitPhase_pow_six, neg_one_mul]
    calc
      _ = x - 2 * splitPhase ^ 6 + splitPhase ^ 10 := by dsimp [x]; ring
      _ = 3 := by rw [splitPhase_pow_six, h₁]; linear_combination -hp'
  rw [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul (splitPhase - splitPhase ^ 5), hd]
  norm_num

private theorem split_fourier_difference (a : Fin 12 → ℂ)
    (h₂ : a 10 = a 2) (h₄ : a 8 = a 4) (h₅ : a 7 = a 5) (h₁ : a 11 = a 1) :
    (∑ s : Fin 12, a s * (exp (2 * π * I * (1 : Fin 12).val * s.val / 12) -
        exp (2 * π * I * (5 : Fin 12).val * s.val / 12))) =
      (2 * (splitPhase - splitPhase ^ 5)) * (a 1 - a 5) := by
  simp only [exp_split_phase, Fin.sum_univ_succ]
  change a 0 * (splitPhase ^ 0 - splitPhase ^ 0) +
    (a 1 * (splitPhase ^ 1 - splitPhase ^ 5) +
    (a 2 * (splitPhase ^ 2 - splitPhase ^ 10) +
    (a 3 * (splitPhase ^ 3 - splitPhase ^ 3) +
    (a 4 * (splitPhase ^ 4 - splitPhase ^ 8) +
    (a 5 * (splitPhase ^ 5 - splitPhase ^ 1) +
    (a 6 * (splitPhase ^ 6 - splitPhase ^ 6) +
    (a 7 * (splitPhase ^ 7 - splitPhase ^ 11) +
    (a 8 * (splitPhase ^ 8 - splitPhase ^ 4) +
    (a 9 * (splitPhase ^ 9 - splitPhase ^ 9) +
    (a 10 * (splitPhase ^ 10 - splitPhase ^ 2) +
    (a 11 * (splitPhase ^ 11 - splitPhase ^ 7) + 0))))))))))) = _
  have h7 : splitPhase ^ 7 = -splitPhase := by
    rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, splitPhase_pow_six, pow_one, neg_one_mul]
  have h11 : splitPhase ^ 11 = -(splitPhase ^ 5) := by
    rw [show (11 : ℕ) = 6 + 5 by decide, pow_add, splitPhase_pow_six, neg_one_mul]
  rw [h₂, h₄, h₅, h₁, h7, h11]
  ring

/-- The eta-cleared antisymmetric split component. -/
@[expose] noncomputable def splitJacobiEtaDifference (τ : ℍ) : ℂ :=
  etaThetaComponent τ 1 - etaThetaComponent τ 5

private theorem splitJacobiEtaDifference_inversion (τ : ℍ) :
    splitJacobiEtaDifference (S • τ) ^ (4 : ℕ) = (τ : ℂ) ^ 8 * splitJacobiEtaDifference τ ^ 4 := by
  let h (s : Fin 12) := zagierJacobiSixThetaComponent τ (s.val : ℤ)
  have hsym (r : ℤ) : zagierJacobiSixThetaComponent τ (12 - r) =
      zagierJacobiSixThetaComponent τ r := by
    rw [show 12 - r = -r + 12 * 1 by ring, zagierJacobiSixThetaComponent_shift,
      zagierJacobiSixThetaComponent_neg]
  have hsum := split_fourier_difference h (hsym 2) (hsym 4) (hsym 5) (hsym 1)
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  let L : ℂ := 2 * (splitPhase - splitPhase ^ 5)
  have hP : P ^ 4 = -(τ : ℂ) ^ 2 / 144 := by
    dsimp only [P]
    rw [← cpow_mul_nat, show (1 / 2 : ℂ) * ((4 : ℕ) : ℂ) = 2 by norm_num,
      cpow_ofNat, mul_pow, neg_sq, I_sq, div_pow]
    ring
  have hη := congrFun etaFourth_slash_S τ
  rw [SL_slash_apply, denom_S] at hη
  change η (S • τ : ℍ) ^ 4 * (τ : ℂ) ^ (-(2 : ℤ)) = -1 * η (τ : ℍ) ^ 4 at hη
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ τ.ne_zero)] at hη
  have hdiff : splitJacobiEtaDifference (S • τ) =
      η (S • τ : ℍ) * ((τ : ℂ) ^ 2 / (12 * P)) * L * (h 1 - h 5) := by
    simp only [splitJacobiEtaDifference, etaThetaComponent]
    rw [zagierJacobiSixThetaComponent_inversion τ 1,
      zagierJacobiSixThetaComponent_inversion τ 5, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [hsum]
    ring
  rw [hdiff, mul_pow, mul_pow, mul_pow, div_pow, mul_pow, hP, hη,
    show L ^ 4 = 144 from splitPhase_difference_pow_four]
  change _ = (τ : ℂ) ^ 8 * (η (τ : ℍ) * h 1 - η (τ : ℍ) * h 5) ^ (4 : ℕ)
  rw [← mul_sub, mul_pow]
  field_simp [τ.ne_zero]
  ring

private theorem etaThetaComponent_translate_split (τ : ℍ) (r : Fin 12)
    (hr : r.val = 1 ∨ r.val = 5) : etaThetaComponent (T • τ) r = etaThetaComponent τ r := by
  have hη : η (T • τ : ℍ) = exp (2 * π * I / 24) * η (τ : ℍ) := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd, ofReal_one, add_comm]
    exact eta_translate_one τ
  rw [etaThetaComponent, etaThetaComponent, hη, zagierJacobiSixThetaComponent_translate]
  let A : ℂ := 2 * π * I / 24
  let B : ℂ := -(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24
  let H : ℂ := zagierJacobiSixThetaComponent τ (r.val : ℤ)
  change (exp A * η (τ : ℍ)) * (exp B * H) = _
  rw [show (exp A * η (τ : ℍ)) * (exp B * H) =
    exp A * exp B * (η (τ : ℍ) * H) by ring, ← exp_add]
  have h : exp (2 * π * I / 24 + -(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24) = 1 := by
    rcases hr with hr | hr
    · rw [hr, show (2 * π * I / 24 + -(2 : ℂ) * π * I * ((1 : ℕ) : ℂ) ^ 2 / 24) = 0 by
        norm_num; ring, exp_zero]
    · rw [hr, show (2 * π * I / 24 + -(2 : ℂ) * π * I * ((5 : ℕ) : ℂ) ^ 2 / 24) =
        -(2 * π * I) by norm_num; ring, exp_neg, exp_two_pi_mul_I, inv_one]
  change exp (2 * π * I / 24 + -(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24) * _ = _
  rw [h, one_mul]

/-- Fourth powering eliminates the inversion scalar of the antisymmetric component;
its fourth power is invariant under the full group in weight eight. -/
theorem splitJacobiEtaDifference_fourth_slash (γ : SL(2, ℤ)) :
    (fun τ ↦ splitJacobiEtaDifference τ ^ (4 : ℕ)) ∣[(8 : ℤ)] γ =
      (fun τ ↦ splitJacobiEtaDifference τ ^ (4 : ℕ)) := by
  let F (τ : ℍ) := splitJacobiEtaDifference τ ^ (4 : ℕ)
  change F ∣[(8 : ℤ)] γ = F
  have hS : F ∣[(8 : ℤ)] S = F := by
    funext τ
    rw [SL_slash_apply, denom_S]
    change splitJacobiEtaDifference (S • τ) ^ (4 : ℕ) * (τ : ℂ) ^ (-(8 : ℤ)) = _
    rw [splitJacobiEtaDifference_inversion, mul_right_comm, zpow_neg, zpow_ofNat,
      mul_inv_cancel₀ (pow_ne_zero _ τ.ne_zero), one_mul]
  have hT : F ∣[(8 : ℤ)] T = F := by
    funext τ
    rw [SL_slash_apply, show denom T τ = 1 by simp [ModularGroup.denom_apply], one_zpow, mul_one]
    simp only [F, splitJacobiEtaDifference, etaThetaComponent_translate_split τ 1 (Or.inl rfl),
      etaThetaComponent_translate_split τ 5 (Or.inr rfl)]
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd => rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one]
  | hS A ih =>
    let δ : SL(2, ℤ) := A
    change F ∣[(8 : ℤ)] δ = F at ih
    change F ∣[(8 : ℤ)] (S * δ) = F
    rw [SlashAction.slash_mul, hS, ih]
  | hT A ih =>
    let δ : SL(2, ℤ) := A
    change F ∣[(8 : ℤ)] δ = F at ih
    change F ∣[(8 : ℤ)] (T * δ) = F
    rw [SlashAction.slash_mul, hT, ih]

private theorem splitJacobiEtaDifference_zero_of_tendsto
    (hZero : IsZeroAtImInfty splitJacobiEtaDifference) (τ : ℍ) :
    splitJacobiEtaDifference τ = 0 := by
  let F (z : ℍ) := splitJacobiEtaDifference z ^ (4 : ℕ)
  have hHol : MDiff F := ((mdifferentiable_etaThetaComponent 1).sub
    (mdifferentiable_etaThetaComponent 5)).pow 4
  have hFZero : IsZeroAtImInfty F := by
    change Tendsto F atImInfty (𝓝 (0 : ℂ))
    simpa only [zero_pow (by decide : (4 : ℕ) ≠ 0)] using
      (show Tendsto splitJacobiEtaDifference atImInfty (𝓝 (0 : ℂ)) from hZero).pow 4
  let f : CuspForm 𝒮ℒ 8 := {
    toFun := F
    slash_action_eq' := by
      intro g hg
      obtain ⟨γ, rfl⟩ := hg
      change F ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ) = F
      rw [← ModularForm.SL_slash]
      exact splitJacobiEtaDifference_fourth_slash γ
    holo' := hHol
    zero_at_cusps' := by
      intro c hc
      apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
      intro γ _
      rw [splitJacobiEtaDifference_fourth_slash]
      exact hFZero }
  let G (z : ℍ) := F z ^ (3 : ℕ) / ModularForm.discriminant z ^ (2 : ℕ)
  have hGInv (γ : SL(2, ℤ)) (z : ℍ) : G (γ • z) = G z := by
    have hF := SlashInvariantForm.slash_action_eqn'' f (Set.mem_range_self γ) z
    have hD := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (Set.mem_range_self γ) z
    change F (γ • z) = denom γ z ^ (8 : ℤ) * F z at hF
    change ModularForm.discriminant (γ • z) =
      denom γ z ^ (12 : ℤ) * ModularForm.discriminant z at hD
    dsimp only [G]
    rw [hF, hD]
    simp only [zpow_ofNat, mul_pow, ← pow_mul]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (denom_ne_zero γ z))
  obtain ⟨C, hC⟩ := isBigO_iff.mp (CuspForm.exp_decay_isBigO_discriminant f)
  have hGZero : IsZeroAtImInfty G := by
    apply Asymptotics.IsBigO.trans_tendsto _ ModularForm.discriminant_isZeroAtImInfty
    apply IsBigO.of_bound (C ^ 3)
    filter_upwards [hC] with z hz
    change ‖F z‖ ≤ C * ‖ModularForm.discriminant z‖ at hz
    have h := pow_le_pow_left₀ (norm_nonneg _) hz 3
    rw [mul_pow] at h
    have hd : 0 < ‖ModularForm.discriminant z‖ := norm_pos_iff.mpr (discriminant_ne_zero z)
    dsimp only [G]
    simp only [norm_div, norm_pow]
    rw [div_le_iff₀ (pow_pos hd _)]
    convert h using 1; ring
  let g : ModularForm 𝒮ℒ 0 := {
    toFun := G
    slash_action_eq' := by
      intro g hg
      obtain ⟨γ, rfl⟩ := hg
      change G ∣[(0 : ℤ)] (γ : GL (Fin 2) ℝ) = G
      rw [← ModularForm.SL_slash]
      funext z
      rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hGInv]
    holo' := (hHol.pow 3).div ((ModularFormClass.holo CuspForm.discriminant).pow 2)
      (fun z ↦ pow_ne_zero _ (discriminant_ne_zero z))
    bdd_at_cusps' := by
      intro c hc
      apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
      intro γ _
      have he : G ∣[(0 : ℤ)] γ = G := by
        funext z
        rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, hGInv]
      rw [he]
      exact hGZero.isBoundedAtImInfty }
  obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero g
  change G = Function.const ℍ c at hc
  have hcz : c = 0 := tendsto_nhds_unique (hc ▸ hGZero : Tendsto (Function.const ℍ c)
    atImInfty (𝓝 0)) tendsto_const_nhds |>.symm
  have hτ : G τ = 0 := by rw [hc, Function.const_apply, hcz]
  by_contra hn
  exact pow_ne_zero 3 (pow_ne_zero 4 hn) ((div_eq_zero_iff.mp hτ).resolve_right
    (pow_ne_zero _ (discriminant_ne_zero τ)))

private theorem splitJacobiEtaDifference_tendsto : IsZeroAtImInfty splitJacobiEtaDifference := by
  let F (r : ℤ) (τ : ℍ) := zagierJacobiSixEllipticCoeff τ r
  let C (r : ℤ) := cuspFunction 1 (F r)
  let q (τ : ℍ) := Function.Periodic.qParam 1 (τ : ℂ)
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hA (r : ℤ) : AnalyticAt ℂ (C r) 0 := analyticAt_cuspFunction_zero one_pos
    (periodic_zagierJacobiSixEllipticCoeff r) (mdifferentiable_zagierJacobiSixEllipticCoeff r)
    (bdd_zagierJacobiSixEllipticCoeff r)
  have hC (τ : ℍ) (r : ℤ) : C r (q τ) = F r τ :=
    eq_cuspFunction τ one_ne_zero (periodic_zagierJacobiSixEllipticCoeff r)
  have hc₁ : C 1 0 = 1 := by
    have h := qExpansion_zagierJacobiSixEllipticCoeff 0 1
    rw [zagierJacobiSixActualCoeff_zero_one_and_one_five.1, qExpansion_coeff] at h
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, iteratedDeriv_zero, one_mul] using h
  have ho : (1 : ℕ∞) ≤ analyticOrderAt (C 5) 0 := by
    rw [analyticOrderAt_eq_qExpansion_order one_pos (periodic_zagierJacobiSixEllipticCoeff 5)
      (mdifferentiable_zagierJacobiSixEllipticCoeff 5) (bdd_zagierJacobiSixEllipticCoeff 5)]
    change ((1 : ℕ) : ℕ∞) ≤ _
    rw [PowerSeries.nat_le_order_iff]
    intro n hn
    obtain rfl : n = 0 := by omega
    rw [qExpansion_zagierJacobiSixEllipticCoeff]
    exact zagierJacobiSixActualCoeff_polar_zero (by decide) (by decide) (by decide)
  obtain ⟨g, hg, hfact⟩ := (natCast_le_analyticOrderAt (hA 5) (n := 1)).mp ho
  have heq : C 5 =ᶠ[𝓝 0] fun w ↦ w * g w := by
    filter_upwards [hfact] with w hw
    simpa only [sub_zero, pow_one, smul_eq_mul] using hw
  have hg₀ : g 0 = 1 := by
    have hderiv : HasDerivAt (C 5) (g 0) 0 := by
      apply HasDerivAt.congr_of_eventuallyEq _ heq
      change HasDerivAt ((id : ℂ → ℂ) * g) (g 0) 0
      simpa only [id_eq, zero_mul, one_mul, zero_add, add_zero] using
        (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
    have h := qExpansion_zagierJacobiSixEllipticCoeff 1 5
    rw [zagierJacobiSixActualCoeff_zero_one_and_one_five.2, qExpansion_coeff] at h
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, iteratedDeriv_one, one_mul] at h
    change deriv (C 5) 0 = 1 at h
    rwa [hderiv.deriv] at h
  let e := etaProductAnalytic
  have he : ContinuousAt e 0 :=
    (differentiableOn_etaProductAnalytic.differentiableAt
      (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have heq' : splitJacobiEtaDifference =ᶠ[atImInfty] fun τ ↦ e (q τ) * (C 1 (q τ) - g (q τ)) := by
    filter_upwards [hq.eventually heq] with τ hτ
    have hx (r : ℤ) : η (τ : ℍ) * zagierJacobiSixThetaComponent τ r =
        e (q τ) * (exp (2 * π * I * (1 - (r : ℂ) ^ 2) * τ / 24) * F r τ) := by
      let A := 2 * π * I * (τ : ℂ) / 24
      let B := -(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24
      let H := F r τ
      rw [eta_eq_euler_times_q, zagierJacobiSixThetaComponent]
      change (exp A * e (q τ)) * (exp B * H) = _
      calc
        _ = e (q τ) * ((exp A * exp B) * H) := by ring
        _ = _ := by rw [← exp_add]; congr 3; dsimp only [A, B]; ring
    have h₁ : etaThetaComponent τ 1 = e (q τ) * F 1 τ := by
      change η (τ : ℍ) * zagierJacobiSixThetaComponent τ 1 = _
      simpa using hx 1
    have h₅ : etaThetaComponent τ 5 = e (q τ) * ((q τ)⁻¹ * F 5 τ) := by
      change η (τ : ℍ) * zagierJacobiSixThetaComponent τ 5 = _
      rw [hx]
      congr 2
      dsimp only [q, Function.Periodic.qParam]
      rw [← exp_neg]
      congr 1
      push_cast
      ring
    have hq_ne : q τ ≠ 0 := exp_ne_zero _
    rw [splitJacobiEtaDifference, h₁, h₅, ← hC τ 1, ← hC τ 5, hτ,
      inv_mul_cancel_left₀ hq_ne _, ← mul_sub]
  change Tendsto splitJacobiEtaDifference atImInfty (𝓝 0)
  apply Tendsto.congr' heq'.symm
  have h := (he.tendsto.comp hq).mul
    (((hA 1).continuousAt.tendsto.comp hq).sub (hg.continuousAt.tendsto.comp hq))
  simpa only [Function.comp_apply, hc₁, hg₀, sub_self, mul_zero] using h

/-- The two positive unit representatives give the same actual component.
The antisymmetric difference is killed by the weight-eight cusp-form bound. -/
theorem zagierJacobiSixThetaComponent_one_eq_five (τ : ℍ) :
    zagierJacobiSixThetaComponent τ 1 = zagierJacobiSixThetaComponent τ 5 := by
  have h := splitJacobiEtaDifference_zero_of_tendsto splitJacobiEtaDifference_tendsto τ
  change η (τ : ℍ) * zagierJacobiSixThetaComponent τ 1 -
    η (τ : ℍ) * zagierJacobiSixThetaComponent τ 5 = 0 at h
  exact mul_left_cancel₀ (eta_ne_zero τ.coe_im_pos) (sub_eq_zero.mp h)

/-- The split scalar is exactly the first actual component, after rescaling;
there is no denominator in the resulting split coefficient identity. -/
theorem splitJacobiScalar_eq_one (τ : ℍ) :
    splitJacobiScalar τ = zagierJacobiSixThetaComponent (scalePoint 24 (by decide) τ) 1 := by
  rw [splitJacobiScalar_eq_two, ← zagierJacobiSixThetaComponent_one_eq_five]
  ring

end NewmanParity
