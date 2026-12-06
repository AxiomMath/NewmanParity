module

public import NewmanParity.JacobiWeil
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport of the index-six theta span

The S and T transformations close the space of unary theta functions under
the full modular group, with the common quadratic factor in the elliptic
argument. The result is analytic and does not use a scalar trace lift.
-/

public section

open Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups Real BigOperators

namespace NewmanParity

/-- The span of the twelve unary theta functions is preserved by every
integral modular transformation, after removing the elliptic factor. -/
theorem jacobiThetaSix_span_transform (γ : SL(2, ℤ)) (τ : ℍ) :
    ∃ A : Fin 12 → Fin 12 → ℂ, ∀ (u : ℂ) (r : Fin 12),
      jacobiThetaSix (γ • τ) (u / jacobiDenom γ τ) r =
        exp (12 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ τ)) *
          ∑ s : Fin 12, A r s * jacobiThetaSix τ u s := by
  classical
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd]
    refine ⟨fun r s ↦ if s = r then 1 else 0, ?_⟩
    intro u r
    simp [jacobiDenom, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), ite_mul]
  | hS B ih =>
    let δ : SL(2, ℤ) := B
    let w : ℍ := δ • τ
    obtain ⟨A, hA⟩ := ih
    change ∀ (u : ℂ) (r : Fin 12),
      jacobiThetaSix (δ • τ) (u / jacobiDenom δ τ) r =
        exp (12 * (π * I * (δ 1 0 : ℂ) * u ^ 2 / jacobiDenom δ τ)) *
          ∑ s : Fin 12, A r s * jacobiThetaSix τ u s at hA
    let P : ℂ := (-I * ((w : ℂ) / 12)) ^ (1 / 2 : ℂ)
    let D (r s : Fin 12) : ℂ := exp (-(2 : ℂ) * π * I * r.val * s.val / 12)
    refine ⟨fun r s ↦ P * ∑ t : Fin 12, D r t * A t s, ?_⟩
    intro u r
    change jacobiThetaSix ((S * δ) • τ) (u / jacobiDenom (S * δ) τ) r =
      exp (12 * (π * I * ((S * δ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (S * δ) τ)) *
        ∑ s : Fin 12, (P * ∑ t : Fin 12, D r t * A t s) * jacobiThetaSix τ u s
    have hu : u / jacobiDenom (S * δ) τ = (u / jacobiDenom δ τ) / (w : ℂ) := by
      rw [← jacobi_inversion_factors, div_div, mul_comm (jacobiDenom δ τ)]
    rw [mul_smul, hu, jacobiThetaSix_inversion]
    change P * exp (12 * π * I * (u / jacobiDenom δ τ) ^ 2 / (w : ℂ)) *
      (∑ t : Fin 12, D r t * jacobiThetaSix (δ • τ) (u / jacobiDenom δ τ) t) = _
    let E : ℂ := exp (12 * (π * I * (δ 1 0 : ℂ) * u ^ 2 / jacobiDenom δ τ))
    let F : ℂ := exp (12 * π * I * (u / jacobiDenom δ τ) ^ 2 / (w : ℂ))
    have hsum : (∑ t : Fin 12, D r t * jacobiThetaSix (δ • τ) (u / jacobiDenom δ τ) t) =
        ∑ t : Fin 12, D r t * (E * ∑ s : Fin 12, A t s * jacobiThetaSix τ u s) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hA]
    have hEF : F * E =
        exp (12 * (π * I * ((S * δ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (S * δ) τ)) := by
      dsimp only [F, E]
      rw [← exp_add, show (12 * π * I * (u / jacobiDenom δ τ) ^ 2 / (w : ℂ)) =
        12 * (π * I * (u / jacobiDenom δ τ) ^ 2 / (w : ℂ)) by ring, ← mul_add]
      rw [jacobi_exp_inversion]
    rw [hsum, ← hEF]
    change P * F * (∑ t : Fin 12, D r t *
      (E * ∑ s : Fin 12, A t s * jacobiThetaSix τ u s)) =
      F * E * ∑ s : Fin 12, (P * ∑ t : Fin 12, D r t * A t s) * jacobiThetaSix τ u s
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ ↦ Finset.sum_congr rfl (fun t _ ↦ by ring))
  | hT B ih =>
    let δ : SL(2, ℤ) := B
    obtain ⟨A, hA⟩ := ih
    change ∀ (u : ℂ) (r : Fin 12),
      jacobiThetaSix (δ • τ) (u / jacobiDenom δ τ) r =
        exp (12 * (π * I * (δ 1 0 : ℂ) * u ^ 2 / jacobiDenom δ τ)) *
          ∑ s : Fin 12, A r s * jacobiThetaSix τ u s at hA
    let p (r : Fin 12) := exp (2 * π * I * (r.val : ℂ) ^ 2 / 24)
    refine ⟨fun r s ↦ p r * A r s, ?_⟩
    intro u r
    change jacobiThetaSix ((T * δ) • τ) (u / jacobiDenom (T * δ) τ) r =
      exp (12 * (π * I * ((T * δ) 1 0 : ℂ) * u ^ 2 / jacobiDenom (T * δ) τ)) *
        ∑ s : Fin 12, (p r * A r s) * jacobiThetaSix τ u s
    rw [mul_smul, denom_mul_T_left, c_mul_T_left, jacobiThetaSix_translate, hA]
    change p r * (_ * ∑ s : Fin 12, A r s * jacobiThetaSix τ u s) =
      _ * ∑ s : Fin 12, p r * A r s * jacobiThetaSix τ u s
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ ↦ by ring)

end NewmanParity
