module

public import NewmanParity.CMFormLattices
import Mathlib.Tactic.FieldSimp

/-!
# Recovering a quadratic form from an ideal basis

With positive orientation, multiplication by the maximal-order generator
in the integral basis has trace one and determinant `(D+1)/4`. The integral
coefficients of this matrix recover the positive binary form of discriminant
`-D` with the prescribed period ratio.
-/

public section

open scoped nonZeroDivisors

namespace NewmanParity

open NumberField

/-- The two integral coordinates of a period in `ℤτ + ℤ` are unique. -/
theorem cmPeriod_int_coordinates_inj (τ : UpperHalfPlane) {a b c d : ℤ}
    (h : (a : ℂ) * (τ : ℂ) + (b : ℂ) = (c : ℂ) * (τ : ℂ) + (d : ℂ)) :
    a = c ∧ b = d := by
  have hi := congrArg Complex.im h
  simp [Complex.add_im, Complex.mul_im] at hi
  have hac : a = c := hi.resolve_right τ.im_pos.ne'
  refine ⟨hac, ?_⟩
  rw [hac, add_right_inj] at h
  exact_mod_cast h

private theorem cmEmbeddedOmega_square (D : ℕ) (hD : D % 24 = 23) :
    (cmComplexEmbedding D QuadraticAlgebra.omega) ^ 2 =
      cmComplexEmbedding D QuadraticAlgebra.omega - (cmShift D : ℂ) := by
  have hs : (Real.sqrt D : ℂ) ^ 2 = (D : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
  have hd : 4 * (cmShift D : ℂ) = (D : ℂ) + 1 := by
    exact_mod_cast (show 4 * cmShift D = D + 1 by unfold cmShift; omega)
  rw [cmComplexEmbedding_omega D hD]
  linear_combination (1 / 4 : ℂ) *
    (Complex.I ^ 2 * hs + (D : ℂ) * Complex.I_sq + hd)

/-- An integral basis of a maximal-order fractional ideal has a CM ratio:
if the ratio of periods lies in `ℍ`, it is the point of a positive integral
form of discriminant `-D`. -/
theorem exists_positiveCMForm_of_fractionalBasis (D : ℕ) (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (I : CMFractionalIdeal D)
    (B : Module.Basis (Fin 2) ℚ (CMField D))
    (hB : ∀ x : CMField D, x ∈ Submodule.span ℤ (Set.range B) ↔ x ∈ (I : Set (CMField D)))
    (hi : 0 < (cmComplexEmbedding D (B 1) / cmComplexEmbedding D (B 0)).im) :
    ∃ Q : PositiveCMForm D,
      (Q.point hd : ℂ) = cmComplexEmbedding D (B 1) / cmComplexEmbedding D (B 0) := by
  let f := cmComplexEmbedding D
  let ω : CMField D := QuadraticAlgebra.omega
  let Ω := f ω
  let τ : UpperHalfPlane := ⟨f (B 1) / f (B 0), hi⟩
  let w := f (B 0)
  have hw : w ≠ 0 := fun h ↦ B.ne_zero 0 (f.injective (h.trans (map_zero f).symm))
  have hτw : (τ : ℂ) * w = f (B 1) := div_mul_cancel₀ _ hw
  let α : 𝓞 (CMField D) := cmOrderEquivRingOfIntegers D hD hsq QuadraticAlgebra.omega
  have hα : (α : CMField D) = ω := by
    change (cmOrderEquivRingOfIntegers D hD hsq QuadraticAlgebra.omega : CMField D) = _
    rw [cmOrderEquivRingOfIntegers_coe]
    ext <;> simp [ω]
  have hpair : Set.range B = {B 1, B 0} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm, or_comm]
  have hcoordinates (i : Fin 2) : ∃ a m : ℤ, a • B 1 + m • B 0 = ω * B i := by
    have hb : B i ∈ (I : Set (CMField D)) := (hB _).mp (Submodule.subset_span ⟨i, rfl⟩)
    have hmem : α • B i ∈ (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) :=
      Submodule.smul_mem _ α hb
    change (α : CMField D) * B i ∈ (I : Set (CMField D)) at hmem
    rw [hα, ← hB, hpair] at hmem
    exact Submodule.mem_span_pair.mp hmem
  obtain ⟨a, m, ham⟩ := hcoordinates 0
  obtain ⟨n, r, hnr⟩ := hcoordinates 1
  have h0 : Ω = (a : ℂ) * (τ : ℂ) + (m : ℂ) := by
    apply mul_right_cancel₀ hw
    have h := congrArg f ham
    simp only [map_add, zsmul_eq_mul, map_mul, map_intCast] at h
    rw [add_mul, mul_assoc, hτw]
    exact h.symm
  have h1 : Ω * (τ : ℂ) = (n : ℂ) * (τ : ℂ) + (r : ℂ) := by
    apply mul_right_cancel₀ hw
    have h := congrArg f hnr
    simp only [map_add, zsmul_eq_mul, map_mul, map_intCast] at h
    rw [mul_assoc, hτw, add_mul, mul_assoc, hτw]
    exact h.symm
  have hpos : 0 < a := by
    have him := congrArg Complex.im h0
    have hiΩ : Ω.im = Real.sqrt D / 2 := by
      change (cmComplexEmbedding D QuadraticAlgebra.omega).im = _
      rw [cmComplexEmbedding_omega D hD]
      norm_num [div_eq_mul_inv, Complex.mul_im, Complex.add_im]
    rw [hiΩ] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re,
      zero_mul, add_zero] at him
    have hroot : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have hprod : 0 < (a : ℝ) * τ.im := him ▸ (show 0 < Real.sqrt D / 2 by positivity)
    exact_mod_cast pos_of_mul_pos_left hprod τ.im_pos.le
  have hsqΩ : Ω ^ 2 = Ω - (cmShift D : ℂ) := cmEmbeddedOmega_square D hD
  have hexpand : ((a * (n + m) : ℤ) : ℂ) * (τ : ℂ) + ((a * r + m ^ 2 : ℤ) : ℂ) =
      (a : ℂ) * (τ : ℂ) + ((m - (cmShift D : ℤ) : ℤ) : ℂ) := by
    push_cast
    linear_combination hsqΩ - (Ω + (m : ℂ) - 1) * h0 - (a : ℂ) * h1
  obtain ⟨htrace, hdet⟩ := cmPeriod_int_coordinates_inj τ hexpand
  have hsum : n + m = 1 := by
    apply mul_left_cancel₀ hpos.ne'
    simpa only [mul_one] using htrace
  have hD' : 4 * (cmShift D : ℤ) = (D : ℤ) + 1 := by
    exact_mod_cast (show 4 * cmShift D = D + 1 by unfold cmShift; omega)
  let Q : PositiveCMForm D := ⟨a, 2 * m - 1, -r, hpos, by
    linear_combination 4 * hdet - hD'⟩
  have hquad : (Q.a : ℂ) * (τ : ℂ) ^ 2 + (Q.b : ℂ) * (τ : ℂ) + (Q.c : ℂ) = 0 := by
    change (a : ℂ) * (τ : ℂ) ^ 2 + ((2 * m - 1 : ℤ) : ℂ) * (τ : ℂ) + ((-r : ℤ) : ℂ) = 0
    have hsum' : (n : ℂ) + (m : ℂ) = 1 := by exact_mod_cast hsum
    push_cast
    linear_combination h1 - (τ : ℂ) * h0 + (τ : ℂ) * hsum'
  have hp := Q.eq_point_of_quadratic hd τ hquad
  exact ⟨Q, congrArg UpperHalfPlane.coe hp.symm⟩

end NewmanParity
