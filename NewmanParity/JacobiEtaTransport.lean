module

public import NewmanParity.JacobiSplitScalar
public import NewmanParity.IntegerScaleCusps
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cusp transport for the eta-cleared theta components

Multiplying all twelve components by eta makes their absolute-value
transformations have weight two. A bound at infinity for these components
therefore gives a bound at every cusp for the fourth power of the split product.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm Filter
open scoped MatrixGroups Real BigOperators ModularForm

namespace NewmanParity

/-- The unscaled theta component multiplied by the actual Dedekind eta. -/
@[expose] noncomputable def etaThetaComponent (τ : ℍ) (r : Fin 12) : ℂ :=
  η (τ : ℍ) * zagierJacobiSixThetaComponent τ (r.val : ℤ)

private theorem norm_phase (x : ℝ) : ‖exp ((x : ℂ) * I)‖ = 1 := by
  simp [norm_exp, mul_re]

private theorem norm_root_factor_fourth (τ : ℍ) :
    ‖(-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)‖ ^ (4 : ℕ) = ‖(τ : ℂ)‖ ^ 2 / 144 := by
  rw [← norm_pow, ← cpow_mul_nat, show (1 / 2 : ℂ) * ((4 : ℕ) : ℂ) = 2 by norm_num,
    cpow_ofNat, norm_pow, norm_mul, norm_neg, norm_I, one_mul, norm_div, norm_ofNat, div_pow]
  norm_num

private theorem norm_eta_inversion_factor_le (τ : ℍ) :
    ‖η (S • τ : ℍ) / (12 * (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ) * η (τ : ℍ))‖ ≤ 1 := by
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  have hP : P ≠ 0 := fun h ↦ mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (div_ne_zero τ.ne_zero (by norm_num)) ((cpow_eq_zero_iff _ _).mp h).1
  have hη : η (τ : ℍ) ≠ 0 := eta_ne_zero τ.coe_im_pos
  have hη4 := congrArg norm (eta_fourth_transform S τ)
  simp only [norm_pow, norm_mul, norm_etaFourthMultiplier, one_mul, denom_S] at hη4
  change ‖η (S • τ : ℍ) / (12 * P * η (τ : ℍ))‖ ≤ 1
  rw [norm_div, div_le_one (norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hP) hη)),
    norm_mul, norm_mul, norm_ofNat]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (4 : ℕ) ≠ 0)).1
  rw [mul_pow, mul_pow, hη4]
  change _ ≤ _ * ‖(-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)‖ ^ 4 * _
  rw [norm_root_factor_fourth]
  nlinarith only [mul_nonneg (sq_nonneg ‖(τ : ℂ)‖) (pow_nonneg (norm_nonneg (η (τ : ℍ))) 4)]

private theorem norm_etaThetaComponent_inversion_le (τ : ℍ) (r : Fin 12) :
    ‖etaThetaComponent (S • τ) r‖ ≤ ‖(τ : ℂ)‖ ^ 2 *
      ∑ s : Fin 12, ‖etaThetaComponent τ s‖ := by
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  let c : ℂ := η (S • τ : ℍ) / (12 * P * η (τ : ℍ))
  let χ (s : Fin 12) : ℂ := exp (2 * π * I * r.val * s.val / 12)
  have hc : ‖c‖ ≤ 1 := norm_eta_inversion_factor_le τ
  have hP : P ≠ 0 := fun h ↦ mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (div_ne_zero τ.ne_zero (by norm_num)) ((cpow_eq_zero_iff _ _).mp h).1
  have hη : η (τ : ℍ) ≠ 0 := eta_ne_zero τ.coe_im_pos
  have hχ (s : Fin 12) : ‖χ s‖ = 1 := by
    dsimp only [χ]
    rw [show 2 * π * I * (r.val : ℂ) * s.val / 12 =
      ((2 * π * r.val * s.val / 12 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_phase _
  have heq : etaThetaComponent (S • τ) r =
      (τ : ℂ) ^ 2 * c * ∑ s : Fin 12, etaThetaComponent τ s * χ s := by
    rw [etaThetaComponent, zagierJacobiSixThetaComponent_inversion]
    change η (S • τ : ℍ) * ((τ : ℂ) ^ 2 / (12 * P) *
      ∑ s : Fin 12, zagierJacobiSixThetaComponent τ (s.val : ℤ) * χ s) = _
    simp only [etaThetaComponent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [c]
    field_simp [hη, hP]
  rw [heq, norm_mul, norm_mul, norm_pow]
  have hs : ‖∑ s : Fin 12, etaThetaComponent τ s * χ s‖ ≤
      ∑ s : Fin 12, ‖etaThetaComponent τ s‖ := by
    simpa only [norm_mul, hχ, mul_one] using
      (norm_sum_le (Finset.univ : Finset (Fin 12)) (fun s ↦ etaThetaComponent τ s * χ s))
  calc
    _ ≤ (‖(τ : ℂ)‖ ^ 2 * 1) * ∑ s : Fin 12, ‖etaThetaComponent τ s‖ := by gcongr
    _ = _ := by rw [mul_one]

private theorem norm_etaThetaComponent_translate (τ : ℍ) (r : Fin 12) :
    ‖etaThetaComponent (T • τ) r‖ = ‖etaThetaComponent τ r‖ := by
  have hη : η (T • τ : ℍ) = exp (2 * π * I / 24) * η (τ : ℍ) := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd, ofReal_one, add_comm]
    exact eta_translate_one τ
  have h₁ : ‖exp (2 * π * I / 24 : ℂ)‖ = 1 := by
    rw [show (2 * π * I / 24 : ℂ) = ((2 * π / 24 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_phase _
  have h₂ : ‖exp (-(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24)‖ = 1 := by
    rw [show (-(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24) =
      ((-2 * π * (r.val : ℝ) ^ 2 / 24 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_phase _
  simp only [etaThetaComponent, hη, zagierJacobiSixThetaComponent_translate,
    norm_mul, h₁, h₂, one_mul]

/-- Uniform weight-two growth under any integral modular matrix, with
the sum of the original component norms as the common bound. -/
theorem etaThetaComponent_modular_bound (γ : SL(2, ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℍ) (r : Fin 12),
      ‖etaThetaComponent (γ • τ) r‖ ≤
        ‖jacobiDenom γ τ‖ ^ 2 * C * ∑ s : Fin 12, ‖etaThetaComponent τ s‖ := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd]
    refine ⟨1, zero_le_one, fun τ r ↦ ?_⟩
    simp only [one_smul, jacobiDenom, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.one_apply_eq, Int.cast_zero,
      Int.cast_one, zero_mul, zero_add, norm_one, one_pow, one_mul]
    exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
  | hS A ih =>
    let δ : SL(2, ℤ) := A
    obtain ⟨C, hC, hδ⟩ := ih
    change ∀ (τ : ℍ) (r : Fin 12), ‖etaThetaComponent (δ • τ) r‖ ≤
      ‖jacobiDenom δ τ‖ ^ 2 * C * ∑ s : Fin 12, ‖etaThetaComponent τ s‖ at hδ
    refine ⟨12 * C, mul_nonneg (by norm_num) hC, fun τ r ↦ ?_⟩
    change ‖etaThetaComponent ((S * δ) • τ) r‖ ≤
        ‖jacobiDenom (S * δ) τ‖ ^ 2 * (12 * C) * ∑ s : Fin 12, ‖etaThetaComponent τ s‖
    rw [mul_smul]
    calc
      _ ≤ ‖((δ • τ : ℍ) : ℂ)‖ ^ 2 * ∑ s : Fin 12, ‖etaThetaComponent (δ • τ) s‖ :=
        norm_etaThetaComponent_inversion_le (δ • τ) r
      _ ≤ ‖((δ • τ : ℍ) : ℂ)‖ ^ 2 * ∑ _s : Fin 12,
          ‖jacobiDenom δ τ‖ ^ 2 * C * ∑ s : Fin 12, ‖etaThetaComponent τ s‖ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hδ τ s) (by positivity)
      _ = _ := by
        rw [← jacobi_inversion_factors, norm_mul, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
  | hT A ih =>
    let δ : SL(2, ℤ) := A
    obtain ⟨C, hC, hδ⟩ := ih
    refine ⟨C, hC, fun τ r ↦ ?_⟩
    change ‖etaThetaComponent ((T * δ) • τ) r‖ ≤
        ‖jacobiDenom (T * δ) τ‖ ^ 2 * C * ∑ s : Fin 12, ‖etaThetaComponent τ s‖
    rw [mul_smul, denom_mul_T_left, norm_etaThetaComponent_translate]
    exact hδ τ r

/-- The eta-cleared split scalar is the average of the eta-cleared unit components. -/
theorem splitJacobiEta_eq_component_sum (z : ℍ) :
    splitJacobiEta z = (1 / 4 : ℂ) * ∑ r : Fin 12,
      if IsUnit (r : ZMod 12) then etaThetaComponent (scalePoint 24 (by decide) z) r else 0 := by
  classical
  rw [splitJacobiEta, splitJacobiScalar, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp [etaThetaComponent, mul_comm]

/-- The analytic transport from a weight-two vector bound at infinity to a
scalar weight-eight bound at every cusp. The remaining input is only the
unscaled infinity bound for the actual eta-cleared Jacobi components. -/
theorem splitJacobiEtaFourth_cusp_bound_of_components
    (hInf : ∀ r : Fin 12, IsBoundedAtImInfty (fun τ : ℍ ↦ etaThetaComponent τ r))
    (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((fun z ↦ splitJacobiEta z ^ (4 : ℕ)) ∣[(8 : ℤ)] γ) := by
  obtain ⟨δ, d, w, hd, hw, hscale, hdenom⟩ := scalePoint_cusp_factor 24 (by decide) γ
  obtain ⟨C, hC, hδ⟩ := etaThetaComponent_modular_bound δ
  choose M A hA using fun r ↦ isBoundedAtImInfty_iff.mp (hInf r)
  have hM : ∀ᶠ z : ℍ in atImInfty, ∀ r : Fin 12, ‖etaThetaComponent (w z) r‖ ≤ max (M r) 0 := by
    apply eventually_all.mpr
    intro r
    have h : ∀ᶠ τ : ℍ in atImInfty, ‖etaThetaComponent τ r‖ ≤ max (M r) 0 :=
      (atImInfty_mem _).mpr ⟨A r, fun τ hτ ↦ (hA r τ hτ).trans (le_max_left _ _)⟩
    exact hw.eventually h
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hM
  let N := ∑ r : Fin 12, max (M r) 0
  let B : ℝ := (1 / 4) * (12 * C) * N / ‖(d : ℂ)‖ ^ 2
  refine isBoundedAtImInfty_iff.mpr ⟨B ^ 4, Y, fun z hz ↦ ?_⟩
  have hNN : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hd₀ : ‖(d : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (by exact_mod_cast hd.ne')
  have hnorm (r : Fin 12) : ‖etaThetaComponent (δ • w z) r‖ ≤
      ‖jacobiDenom δ (w z)‖ ^ 2 * C * N :=
    (hδ (w z) r).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hY z hz s)
      (mul_nonneg (sq_nonneg _) hC))
  have hprod : ‖splitJacobiEta (γ • z)‖ ≤ ‖denom γ z‖ ^ 2 * B := by
    rw [splitJacobiEta_eq_component_sum, hscale, norm_mul,
      show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num))
    calc
      _ ≤ (1 / 4 : ℝ) * ∑ _r : Fin 12, (‖jacobiDenom δ (w z)‖ ^ 2 * C * N) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by norm_num)
        split_ifs
        · exact hnorm r
        · rw [norm_zero]
          positivity
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Nat.cast_ofNat, jacobiDenom_eq, hdenom, norm_div, div_pow, B]
        field_simp
  have hprod4 := pow_le_pow_left₀ (norm_nonneg _) hprod 4
  rw [mul_pow, ← pow_mul] at hprod4
  rw [SL_slash_apply, norm_mul, norm_pow, zpow_neg, zpow_ofNat, norm_inv, norm_pow]
  apply (mul_le_mul_of_nonneg_right hprod4 (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 8))).trans_eq
  rw [mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr (denom_ne_zero γ z))),
    one_mul]

end NewmanParity
