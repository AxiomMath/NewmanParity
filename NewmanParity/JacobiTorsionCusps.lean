module

public import NewmanParity.JacobiTorsionTransform
public import NewmanParity.JacobiThetaElliptic
import all NewmanParity.JacobiTorsionTransform
import all NewmanParity.JacobiComponentGrowth
import all NewmanParity.JacobiCuspInterchange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holomorphy of the real sixth torsion evaluations at every cusp

The cusp transform shifts the integer theta frequency by an even integer.
Only odd theta components can have a polar term, of order `1/24`; their
shifted unary theta functions still vanish to order at least `1/24`.
The analytic estimates use Gaussian convergence at height one.
-/

public section

open Complex Filter Function.Periodic ModularGroup UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

namespace NewmanParity

private noncomputable def torsionCuspPhase (k : ℤ) (τ : ℍ) : ℂ :=
  exp (2 * π * I * (k : ℂ) * (τ : ℂ) / 24)

private theorem norm_torsionCuspPhase (k : ℤ) (τ : ℍ) :
    ‖torsionCuspPhase k τ‖ = Real.exp (-2 * π * k * τ.im / 24) := by
  rw [torsionCuspPhase, norm_exp]
  congr 1
  norm_num [div_ofNat_re, mul_re, mul_im, UpperHalfPlane.coe_im]

private theorem firstAllowedIndex_parity_spec {r : ℤ} (h₁ : -6 ≤ r) (h₂ : r ≤ 6) :
    r ^ 2 ≤ 24 * (firstAllowedIndex r : ℤ) + r % 2 := by
  have h : ∀ j : Fin 13, let r := (j.val : ℤ) - 6
      r ^ 2 ≤ 24 * (firstAllowedIndex r : ℤ) + r % 2 := by decide +kernel
  let j : Fin 13 := ⟨(r + 6).toNat, by omega⟩
  have hj : (j.val : ℤ) - 6 = r := by dsimp [j]; omega
  simpa only [hj] using h j

private theorem bdd_torsionCuspPhase_mul_component_of_rep {r : ℤ} (h₁ : -6 ≤ r) (h₂ : r ≤ 6) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      torsionCuspPhase (r % 2) τ * zagierJacobiSixThetaComponent τ r) := by
  obtain ⟨g, hg, he⟩ := exists_analytic_factor_ellipticCoeff r
  have hq := qParam_tendsto_atImInfty one_pos
  have hc := hq.eventually (eventually_norm_le_const hg.continuousAt)
  have hb : ∀ᶠ τ : ℍ in atImInfty,
      ‖torsionCuspPhase (r % 2) τ * zagierJacobiSixThetaComponent τ r‖ ≤ ‖g 0‖ + 1 := by
    filter_upwards [he, hc] with τ hτ hgτ
    let q := qParam 1 (τ : ℂ)
    let m := firstAllowedIndex r
    have hbound : (r : ℝ)^2 ≤ 24 * (m : ℝ) + ((r % 2 : ℤ) : ℝ) := by
      exact_mod_cast firstAllowedIndex_parity_spec h₁ h₂
    have hnorm : ‖torsionCuspPhase (r % 2) τ‖ * ‖torsionCuspPhase (-(r^2)) τ‖ * ‖q‖ ^ m ≤ 1 := by
      rw [norm_torsionCuspPhase, norm_torsionCuspPhase,
        show ‖q‖ = Real.exp (-2 * π * τ.im) by simp [q, norm_qParam], ← Real.exp_natCast_mul,
        ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
      push_cast
      calc
        _ = (2 * π * τ.im) * ((r : ℝ)^2 - (24 * m + ((r % 2 : ℤ) : ℝ))) / 24 := by ring
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hbound)) (by norm_num)
    have hcomp : zagierJacobiSixThetaComponent τ r =
        torsionCuspPhase (-(r^2)) τ * (q ^ m * g q) := by
      rw [zagierJacobiSixThetaComponent, hτ, torsionCuspPhase]
      push_cast
      congr 2
      ring
    rw [hcomp]
    simp only [norm_mul, norm_pow]
    rw [show ‖torsionCuspPhase (r % 2) τ‖ *
        (‖torsionCuspPhase (-(r^2)) τ‖ * (‖q‖ ^ m * ‖g q‖)) =
        (‖torsionCuspPhase (r % 2) τ‖ * ‖torsionCuspPhase (-(r^2)) τ‖ * ‖q‖ ^ m) * ‖g q‖ by ring]
    exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans (by simpa using hgτ)
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).mp hb
  exact isBoundedAtImInfty_iff.mpr ⟨‖g 0‖ + 1, Y, hY⟩

private theorem bdd_torsionCuspPhase_mul_component (r : ℤ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      torsionCuspPhase (r % 2) τ * zagierJacobiSixThetaComponent τ r) := by
  let j := (r + 6) % 12 - 6
  let k := (r + 6) / 12
  have hj₁ : -6 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 6 := by dsimp [j]; omega
  have hr : r = j + 12 * k := by dsimp [j, k]; omega
  rw [hr, show (j + 12 * k) % 2 = j % 2 by omega]
  simpa only [zagierJacobiSixThetaComponent_shift] using
    bdd_torsionCuspPhase_mul_component_of_rep hj₁ hj₂

private theorem bdd_torsionCuspPhase_mul_theta (r : ℤ) (b : ℝ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      torsionCuspPhase (-(r % 2)) τ * jacobiThetaSixAt τ (b : ℂ) r) := by
  let G (k : ℤ) := Real.exp (-(π / 12) * (r + 12 * k : ℤ)^2 + (π / 12) * ((r % 2 : ℤ) : ℝ))
  have hinj : Function.Injective (fun k : ℤ ↦ r + 12 * k) := by
    intro k l h
    change r + 12 * k = r + 12 * l at h
    omega
  have hG : Summable G := by
    have h := (summable_pow_mul_jacobiTheta₂_term_bound 0
      (show (0 : ℝ) < 1 / 12 by norm_num) 0).comp_injective hinj
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero] at h
    refine (h.mul_right (Real.exp ((π / 12) * ((r % 2 : ℤ) : ℝ)))).congr fun k ↦ ?_
    dsimp only [G, Function.comp_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  refine isBoundedAtImInfty_iff.mpr ⟨∑' k : ℤ, G k, 1, fun τ hτ ↦ ?_⟩
  let F (k : ℤ) := torsionCuspPhase (-(r % 2)) τ *
    jacobiTheta₂_term (r + 12 * k) (b : ℂ) ((τ : ℂ) / 12)
  have hF (k : ℤ) : ‖F k‖ ≤ G k := by
    have hsq : ((r % 2 : ℤ) : ℝ) ≤ (r + 12 * k : ℤ)^2 := by
      have hs : r % 2 ≤ (r + 12 * k)^2 := by
        by_cases hr : r % 2 = 0
        · exact hr ▸ Int.sq_nonneg _
        · have hn : r + 12 * k ≠ 0 := by omega
          have hn' : 1 ≤ |r + 12 * k| := Int.one_le_abs hn
          have : 1 ≤ (r + 12 * k)^2 := by
            rw [← sq_abs]
            nlinarith
          omega
      exact_mod_cast hs
    dsimp only [F, G]
    rw [norm_mul, norm_torsionCuspPhase, norm_jacobiTheta₂_term, ← Real.exp_add,
      Real.exp_le_exp]
    simp only [ofReal_im, mul_zero, sub_zero, div_ofNat_im, UpperHalfPlane.coe_im, Int.cast_neg]
    calc
      _ = (-π / 12) * ((r + 12 * k : ℤ)^2 - ((r % 2 : ℤ) : ℝ)) * τ.im := by ring
      _ ≤ (-π / 12) * ((r + 12 * k : ℤ)^2 - ((r % 2 : ℤ) : ℝ)) * 1 := by
        exact mul_le_mul_of_nonpos_left hτ (mul_nonpos_of_nonpos_of_nonneg
          (by linarith [Real.pi_pos]) (sub_nonneg.mpr hsq))
      _ = _ := by ring
  have hFsum : Summable (fun k : ℤ ↦ ‖F k‖) :=
    hG.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF
  rw [jacobiThetaSixAt, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hFsum).trans (hFsum.tsum_le_tsum hF hG)

private theorem theta_shift_complete_square (τ : ℍ) (b : ℂ) (r s : ℤ) :
    torsionCuspPhase (s^2) τ * jacobiThetaSixAt τ ((s : ℂ) * τ / 12 + b) r =
      exp (-(2 : ℂ) * π * I * (s : ℂ) * b) * jacobiThetaSixAt τ b (r+s) := by
  simp only [jacobiThetaSixAt, ← tsum_mul_left, torsionCuspPhase]
  refine tsum_congr fun k ↦ ?_
  simp only [jacobiTheta₂_term, ← exp_add]
  push_cast
  congr 1
  ring

private theorem bdd_torsionCuspShift (r s : ℤ) (hs : 2 ∣ s) (b : ℝ) :
    IsBoundedAtImInfty (fun τ : ℍ ↦
      zagierJacobiSixThetaComponent τ r *
        (torsionCuspPhase (s^2) τ * jacobiThetaSixAt τ ((s : ℂ) * τ / 12 + (b : ℂ)) r)) := by
  have hpar : (r+s) % 2 = r % 2 := by omega
  have hC := bdd_torsionCuspPhase_mul_component r
  have hT := bdd_torsionCuspPhase_mul_theta (r+s) b
  rw [hpar] at hT
  apply ((hC.mul hT).const_mul_left (exp (-(2 : ℂ) * π * I * (s : ℂ) * (b : ℂ)))).congr_left
  intro τ
  dsimp only [Pi.mul_apply]
  have hp : torsionCuspPhase (r % 2) τ * torsionCuspPhase (-(r % 2)) τ = 1 := by
    rw [torsionCuspPhase, torsionCuspPhase, ← exp_add]
    push_cast
    rw [show 2 * π * I * ((r % 2 : ℤ) : ℂ) * (τ : ℂ) / 24 +
        2 * π * I * (-((r % 2 : ℤ) : ℂ)) * (τ : ℂ) / 24 = 0 by ring, exp_zero]
  rw [theta_shift_complete_square]
  calc
    _ = exp (-(2 : ℂ) * π * I * (s : ℂ) * (b : ℂ)) *
        (zagierJacobiSixThetaComponent τ r * jacobiThetaSixAt τ (b : ℂ) (r+s) *
          (torsionCuspPhase (r % 2) τ * torsionCuspPhase (-(r % 2)) τ)) := by ring
    _ = _ := by rw [hp, mul_one]; ring

/-- The actual torsion evaluation is bounded at every ordinary cusp. -/
theorem bdd_zagierJacobiSixTorsion_slash (j : ℤ) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (zagierJacobiSixTorsion j ∣[(2 : ℤ)] γ) := by
  let s : ℤ := 2 * γ 1 0 * j
  let b : ℝ := (γ 1 1 : ℝ) * j / 6
  let a : ℂ := (γ 1 0 : ℂ) * j / 6
  let c : ℂ := exp (12 * π * I * a * (b : ℂ))
  have hs : 2 ∣ s := by exact ⟨γ 1 0 * j, by dsimp [s]; ring⟩
  have hB (r : Fin 12) := bdd_torsionCuspShift (r.val : ℤ) s hs b
  have hl (τ : ℍ) : (zagierJacobiSixTorsion j ∣[(2 : ℤ)] γ) τ =
      c * ∑ r : Fin 12, zagierJacobiSixThetaComponent τ (r.val : ℤ) *
        (torsionCuspPhase (s^2) τ * jacobiThetaSixAt τ ((s : ℂ) * τ / 12 + (b : ℂ)) r.val) := by
    have ha : a = (s : ℂ) / 12 := by push_cast [a, s]; ring
    have hb : (b : ℂ) = (γ 1 1 : ℂ) * j / 6 := by push_cast [b]; rfl
    have hph : exp (12 * π * I * a ^ 2 * (τ : ℂ)) = torsionCuspPhase (s^2) τ := by
      rw [ha, torsionCuspPhase, Int.cast_pow]
      congr 1
      ring
    have hslash := zagierJacobiSixTorsion_slash j γ τ
    change _ = exp (12 * π * I * a * ((γ 1 1 : ℂ) * j / 6)) *
      (exp (12 * π * I * a ^ 2 * (τ : ℂ)) *
        zagierJacobiSix τ (a * τ + ((γ 1 1 : ℂ) * j / 6))) at hslash
    rw [← hb, hph] at hslash
    rw [hslash, zagierJacobiSix_theta_decomposition, Finset.mul_sum]
    change c * _ = c * _
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [ha, jacobiThetaSixAt_fin]
    rw [show (s : ℂ) / 12 * (τ : ℂ) = (s : ℂ) * (τ : ℂ) / 12 by ring]
    ac_rfl
  apply ((Asymptotics.IsBigO.sum (s := Finset.univ) fun r _ ↦ hB r).const_mul_left c).congr_left
  intro τ
  simpa only [Finset.sum_apply] using (hl τ).symm

/-- The real sixth torsion evaluation as a holomorphic weight-two form. -/
noncomputable def zagierJacobiSixTorsionForm (j : ℤ) :
    ModularForm (CongruenceSubgroup.Gamma0 6) 2 where
  toFun := zagierJacobiSixTorsion j
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    exact zagierJacobiSixTorsion_slash_eq_self j γ hγ
  holo' := by
    change MDiff (fun τ : ℍ ↦ zagierJacobiSix τ ((j : ℂ) / 6))
    exact mdifferentiable_zagierJacobiSix_modular _
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
      bdd_zagierJacobiSixTorsion_slash j γ

@[simp] theorem zagierJacobiSixTorsionForm_apply (j : ℤ) (τ : ℍ) :
    zagierJacobiSixTorsionForm j τ = zagierJacobiSix τ ((j : ℂ) / 6) := by
  unfold zagierJacobiSixTorsionForm zagierJacobiSixTorsion
  rfl

end NewmanParity
