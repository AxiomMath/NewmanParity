module

public import NewmanParity.JacobiThetaDecomposition
import Mathlib.Tactic.Ring

/-!
# Finite Weil transformations of the index-six components

Fourier orthogonality makes the inversion law explicit, with the Poisson
factor fixed by the analytic theta series.
-/

public section

open Complex UpperHalfPlane ModularGroup
open scoped Real BigOperators

namespace NewmanParity

private theorem finiteWeil_orthogonal (r t : Fin 12) :
    (∑ s : Fin 12, exp (-(2 : ℂ) * π * I * t.val * s.val / 12) *
      exp (2 * π * I * r.val * s.val / 12)) = if t = r then 12 else 0 := by
  classical
  let K : ℂ := 2 * π * I
  let z : ℂ := exp ((r.val - (t.val : ℂ)) / 12 * K)
  have hE (n : ℕ) : exp (-(2 : ℂ) * π * I * t.val * n / 12) *
      exp (2 * π * I * r.val * n / 12) = z ^ n := by
    rw [← exp_add, ← exp_natCast_mul]
    congr 1
    dsimp only [K, z]
    ring
  simp_rw [hE, Fin.sum_univ_eq_sum_range (fun n ↦ z ^ n)]
  split_ifs with h
  · subst t
    simp [z]
  · have hz : z ≠ 1 := by
      intro hz
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
      change ((r.val : ℂ) - t.val) / 12 * K = (k : ℂ) * K at hk
      have hK : K ≠ 0 := by
        dsimp only [K]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      have hk' := mul_right_cancel₀ hK hk
      have hkℂ : (r.val : ℂ) - t.val = (12 : ℂ) * k := by
        rw [mul_comm]
        exact (div_eq_iff (by norm_num)).mp hk'
      have hkℤ : (r.val : ℤ) - t.val = 12 * k := by exact_mod_cast hkℂ
      exact h (Fin.ext (by omega))
    have hz12 : z ^ 12 = 1 := by
      rw [← exp_natCast_mul]
      change exp ((12 : ℂ) * (((r.val : ℂ) - t.val) / 12 * K)) = 1
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨(r.val : ℤ) - t.val, ?_⟩
      dsimp only [K]
      push_cast
      ring
    rw [geom_sum_eq hz, hz12, sub_self, zero_div]

/-- The `S` law for each normalized component, using the inverse of the
finite Fourier matrix in `jacobiThetaSix_inversion`. -/
theorem zagierJacobiSixThetaComponent_inversion (τ : ℍ) (r : Fin 12) :
    zagierJacobiSixThetaComponent (S • τ) (r.val : ℤ) =
      (τ : ℂ) ^ 2 / (12 * (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)) *
        ∑ s : Fin 12, zagierJacobiSixThetaComponent τ (s.val : ℤ) *
          exp (2 * π * I * r.val * s.val / 12) := by
  classical
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  let a (r : Fin 12) := zagierJacobiSixThetaComponent (S • τ) (r.val : ℤ)
  let b (r : Fin 12) := zagierJacobiSixThetaComponent τ (r.val : ℤ)
  let ψ (s : Fin 12) := exp (2 * π * I * r.val * s.val / 12)
  have hP : P ≠ 0 := fun h ↦ mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (div_ne_zero τ.ne_zero (by norm_num)) ((cpow_eq_zero_iff _ _).mp h).1
  have hsum : (∑ s : Fin 12, (P * ∑ t : Fin 12, a t *
      exp (-(2 : ℂ) * π * I * t.val * s.val / 12)) * ψ s) =
      ∑ s : Fin 12, ((τ : ℂ) ^ 2 * b s) * ψ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact congrArg (· * ψ s) (zagierJacobiSixThetaComponent_inversion_relation τ s)
  have hl : (∑ s : Fin 12, (P * ∑ t : Fin 12, a t *
      exp (-(2 : ℂ) * π * I * t.val * s.val / 12)) * ψ s) = (12 * P) * a r := by
    calc
      _ = P * ∑ t : Fin 12, a t * ∑ s : Fin 12,
          exp (-(2 : ℂ) * π * I * t.val * s.val / 12) * ψ s := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun t _ ↦ Finset.sum_congr rfl (fun s _ ↦ by ring))
      _ = _ := by
        simp only [ψ, finiteWeil_orthogonal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        ring
  rw [hl] at hsum
  change a r = (τ : ℂ) ^ 2 / (12 * P) * ∑ s, b s * ψ s
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num) hP), mul_comm (a r),
    hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end NewmanParity
