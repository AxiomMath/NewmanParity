module

public import NewmanParity.JacobiEtaTransport
public import NewmanParity.JacobiCoefficientHolomorphy
import Mathlib.Tactic.FunProp

/-!
# Holomorphy of the split Jacobi eta product

The period-integral formula proves holomorphy of each theta component; the
finite averaging and eta multiplication preserve this holomorphy.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups Manifold ModularForm Real

namespace NewmanParity

/-- The normalized coefficient functions from the unary theta decomposition are holomorphic. -/
theorem mdifferentiable_zagierJacobiSixThetaComponent (r : ℤ) :
    MDiff (fun τ : ℍ ↦ zagierJacobiSixThetaComponent τ r) := by
  let p (z : ℂ) := exp (-(2 : ℂ) * π * I * (r : ℂ) ^ 2 * z / 24)
  have hp : Differentiable ℂ p := by
    dsimp only [p]
    fun_prop
  exact (hp.mdifferentiable.comp mdifferentiable_coe).mul
    (mdifferentiable_zagierJacobiSixEllipticCoeff r)

private theorem mdifferentiable_eta_upperHalfPlane : MDiff (fun τ : ℍ ↦ η (τ : ℂ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  apply DifferentiableOn.congr (f := η)
  · exact fun z hz ↦ (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  · intro z hz
    simp [ofComplex_apply_of_im_pos hz]

/-- Eta multiplication preserves holomorphy of the individual Jacobi components. -/
theorem mdifferentiable_etaThetaComponent (r : Fin 12) :
    MDiff (fun τ : ℍ ↦ etaThetaComponent τ r) :=
  mdifferentiable_eta_upperHalfPlane.mul (mdifferentiable_zagierJacobiSixThetaComponent r.val)

private theorem mdifferentiable_scalePoint (n : ℕ) (hn : 0 < n) :
    MDiff (scalePoint n hn) := by
  let f (τ : ℍ) : ℂ := (n : ℂ) * (τ : ℂ)
  have hf : MDiff f := mdifferentiable_const.mul mdifferentiable_coe
  have heq : scalePoint n hn = ofComplex ∘ f := by
    funext τ
    exact (ofComplex_apply (scalePoint n hn τ)).symm
  rw [heq]
  intro τ
  have hz : 0 < (f τ).im := (scalePoint n hn τ).im_pos
  exact (mdifferentiableAt_ofComplex hz).comp τ (hf τ)

/-- The actual eta-cleared split scalar function is holomorphic on the upper half-plane. -/
theorem mdifferentiable_splitJacobiEta : MDiff splitJacobiEta := by
  classical
  let f (r : Fin 12) : ℍ → ℂ := if IsUnit (r : ZMod 12) then
    (fun τ ↦ etaThetaComponent τ r) ∘ scalePoint 24 (by decide) else 0
  have heq : splitJacobiEta = fun z ↦ (1 / 4 : ℂ) * ∑ r : Fin 12, f r z := by
    funext z
    rw [splitJacobiEta_eq_component_sum]
    simp only [f, ite_apply, Function.comp_apply, Pi.zero_apply]
  rw [heq]
  apply mdifferentiable_const.mul
  have hf (r : Fin 12) : MDiff (f r) := by
    dsimp only [f]
    split_ifs
    · exact (mdifferentiable_etaThetaComponent r).comp (mdifferentiable_scalePoint 24 (by decide))
    · exact mdifferentiable_const
  have hsum : (fun z ↦ ∑ r : Fin 12, f r z) = ∑ r : Fin 12, f r := by
    funext z
    rw [Finset.sum_apply]
  rw [hsum]
  exact MDifferentiable.sum (t := Finset.univ) (fun r _ ↦ hf r)

/-- The fourth power is slash invariant for the actual level-576 group. -/
theorem splitJacobiEtaFourth_slash_invariant (g : GL (Fin 2) ℝ)
    (hg : g ∈ (CongruenceSubgroup.Gamma0 576).map (mapGL ℝ)) :
    (fun z ↦ splitJacobiEta z ^ (4 : ℕ)) ∣[(8 : ℤ)] g =
      (fun z ↦ splitJacobiEta z ^ (4 : ℕ)) := by
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
  change (fun z ↦ splitJacobiEta z ^ (4 : ℕ)) ∣[(8 : ℤ)] (γ : GL (Fin 2) ℝ) = _
  rw [← ModularForm.SL_slash]
  funext z
  rw [SL_slash_apply, splitJacobiEtaFourth_transform γ hγ, mul_right_comm,
    zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero _ (denom_ne_zero γ z)), one_mul]

end NewmanParity
