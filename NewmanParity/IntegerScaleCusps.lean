module

public import NewmanParity.EtaMultiplier
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaling at rational cusps

The matrix of `z ↦ n·(γz)` has integral entries and determinant `n`. A representative
of its left `SL₂(ℤ)` coset is upper triangular with positive diagonal entries. Thus the
scaled cusp is an ordinary determinant-one translate of a positive affine reparameterization.
-/

public section

open Filter Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace NewmanParity

/-- Every integer matrix of positive determinant has a Hermite representative under
left multiplication by `SL₂(ℤ)`: the diagonal is positive and `0 ≤ b < d`. -/
theorem fixedDetMatrix_factor_Hermite {n : ℤ} (hn : 0 < n)
    (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ (δ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a * d = n ∧
      A.val = (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  induction A using FixedDetMatrices.induction_on hn.ne' with
  | h0 R hc ha hb hbd =>
    have hd : R.val 0 0 * R.val 1 1 = n := by
      simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using R.property
    have hp : 0 < R.val 1 1 := by nlinarith
    rw [abs_of_nonneg hb, abs_of_pos hp] at hbd
    refine ⟨1, R.val 0 0, R.val 0 1, R.val 1 1, ha, hp, hb, hbd, hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc]
  | hS B hB =>
    obtain ⟨δ, a, b, d, ha, hd, hb, hbd, hn', h_eq⟩ := hB
    refine ⟨S * δ, a, b, d, ha, hd, hb, hbd, hn', ?_⟩
    rw [FixedDetMatrices.smul_coe, h_eq, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  | hT B hB =>
    obtain ⟨δ, a, b, d, ha, hd, hb, hbd, hn', h_eq⟩ := hB
    refine ⟨T * δ, a, b, d, ha, hd, hb, hbd, hn', ?_⟩
    rw [FixedDetMatrices.smul_coe, h_eq, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]

/-- The upper-triangular factorization when no bound on the upper-right entry is needed. -/
theorem fixedDetMatrix_factor_upper {n : ℤ} (hn : 0 < n) (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ (δ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ a * d = n ∧
      A.val = (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  obtain ⟨δ, a, b, d, ha, hd, _, _, hnd, hA⟩ := fixedDetMatrix_factor_Hermite hn A
  exact ⟨δ, a, b, d, ha, hd, hnd, hA⟩

private noncomputable def positiveAffine (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨((a / d : ℝ) : ℂ) * z + ((b / d : ℝ) : ℂ), by
    simpa [Complex.mul_im] using mul_pos (div_pos (by exact_mod_cast ha) (by exact_mod_cast hd))
      z.im_pos⟩

private theorem positiveAffine_coe (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    (positiveAffine a b d ha hd z : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ) := by
  simp only [positiveAffine, Complex.ofReal_div, Complex.ofReal_intCast]
  ring

private theorem positiveAffine_tendsto (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (positiveAffine a b d ha hd) atImInfty atImInfty := by
  have hp : 0 < (a / d : ℝ) := div_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  rw [atImInfty, tendsto_comap_iff]
  simpa [Function.comp_def, positiveAffine, Complex.mul_im] using!
    (tendsto_comap.const_mul_atTop hp : Tendsto (fun z : ℍ ↦ (a / d : ℝ) * z.im)
      (comap UpperHalfPlane.im atTop) atTop)

/-- At any rational cusp, positive integer scaling can be written as an integral modular
transformation of a positive affine map with integer coefficients. The affine diagonal factors
multiply to the scaling, and the accompanying denominator changes by the
lower diagonal factor. -/
theorem scalePoint_cusp_factor_affine_with_entry (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (a b d : ℤ) (w : ℍ → ℍ),
      0 < a ∧ 0 < d ∧ a * d = n ∧ Tendsto w atImInfty atImInfty ∧
      (∀ z : ℍ, (w z : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ)) ∧
      (∀ z : ℍ, scalePoint n hn (γ • z) = δ • w z) ∧
      (∀ z : ℍ, denom δ (w z) = denom γ z / (d : ℂ)) ∧
      γ 1 0 = δ 1 0 * a := by
  let A : FixedDetMatrix (Fin 2) ℤ n := FixedDetMatrix.mk
    !![n * γ 0 0, n * γ 0 1; γ 1 0, γ 1 1] (by
      rw [Matrix.det_fin_two_of, mul_assoc, mul_assoc, ← mul_sub]
      have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using γ.det_coe
      rw [h, mul_one])
  obtain ⟨δ, a, b, d, ha, hd, had, h_eq⟩ :=
    fixedDetMatrix_factor_upper (n := (n : ℤ)) (by exact_mod_cast hn) A
  have h₀₀ : (n : ℂ) * (γ 0 0 : ℂ) = (δ 0 0 : ℂ) * (a : ℂ) := by
    exact_mod_cast (show (n : ℤ) * γ 0 0 = δ 0 0 * a by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h_eq)
  have h₀₁ : (n : ℂ) * (γ 0 1 : ℂ) = (δ 0 0 : ℂ) * (b : ℂ) + (δ 0 1 : ℂ) * (d : ℂ) := by
    exact_mod_cast (show (n : ℤ) * γ 0 1 = δ 0 0 * b + δ 0 1 * d by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h_eq)
  have h₁₀ : (γ 1 0 : ℂ) = (δ 1 0 : ℂ) * (a : ℂ) := by
    exact_mod_cast (show γ 1 0 = δ 1 0 * a by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 0) h_eq)
  have h₁₁ : (γ 1 1 : ℂ) = (δ 1 0 : ℂ) * (b : ℂ) + (δ 1 1 : ℂ) * (d : ℂ) := by
    exact_mod_cast (show γ 1 1 = δ 1 0 * b + δ 1 1 * d by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) h_eq)
  have hd₀ : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let w := positiveAffine a b d ha hd
  have hden (z : ℍ) : denom δ (w z) = denom γ z / (d : ℂ) := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, show (w z : ℂ) = _ from
      positiveAffine_coe a b d ha hd z, h₁₀, h₁₁]
    field_simp [hd₀]
    ring
  refine ⟨δ, a, b, d, w, ha, hd, had, positiveAffine_tendsto a b d ha hd,
    positiveAffine_coe a b d ha hd, ?_, hden, by exact_mod_cast h₁₀⟩
  intro z
  apply UpperHalfPlane.ext
  rw [coe_scalePoint, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  change (n : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / denom γ z) =
    ((δ 0 0 : ℂ) * (w z : ℂ) + (δ 0 1 : ℂ)) / denom δ (w z)
  rw [hden, show (w z : ℂ) = _ from positiveAffine_coe a b d ha hd z, ← mul_div_assoc,
    mul_add, ← mul_assoc, h₀₀, h₀₁]
  field_simp [hd₀, denom_ne_zero γ z]
  ring

/-- The integral affine cusp factorization without its lower-left entry identity. -/
theorem scalePoint_cusp_factor_affine (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (a b d : ℤ) (w : ℍ → ℍ),
      0 < a ∧ 0 < d ∧ a * d = n ∧ Tendsto w atImInfty atImInfty ∧
      (∀ z : ℍ, (w z : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ)) ∧
      (∀ z : ℍ, scalePoint n hn (γ • z) = δ • w z) ∧
      (∀ z : ℍ, denom δ (w z) = denom γ z / (d : ℂ)) := by
  obtain ⟨δ, a, b, d, w, ha, hd, had, ht, hw, hs, hj, _⟩ :=
    scalePoint_cusp_factor_affine_with_entry n hn γ
  exact ⟨δ, a, b, d, w, ha, hd, had, ht, hw, hs, hj⟩

/-- The cusp factorization with just the analytic growth and denominator data. -/
theorem scalePoint_cusp_factor (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (d : ℤ) (w : ℍ → ℍ), 0 < d ∧ Tendsto w atImInfty atImInfty ∧
      (∀ z : ℍ, scalePoint n hn (γ • z) = δ • w z) ∧
      (∀ z : ℍ, denom δ (w z) = denom γ z / (d : ℂ)) := by
  obtain ⟨δ, _, _, d, w, _, hd, _, hw, _, hs, hj⟩ := scalePoint_cusp_factor_affine n hn γ
  exact ⟨δ, d, w, hd, hw, hs, hj⟩

end NewmanParity
