module

public import NewmanParity.ClearingForm
public import NewmanParity.SingularModuli

/-!
# The Hilbert class polynomial clearing form

The Hilbert class polynomial of the ideal lattices of the quadratic field gives a
level-one clearing form of weight `12 h`, where `h` is the field's class number.
-/

public section

namespace NewmanParity

open NumberField
open scoped MatrixGroups

/-- The weight-`12 h` form corresponding to the classical Hilbert class polynomial. -/
noncomputable def cmClearingForm (D : ℕ) : ModularForm 𝒮ℒ (12 * cmClassNumber D) :=
  ModularForm.mcast (by rw [cmClassPolynomial_natDegree])
    (polynomialClearingForm (cmClassPolynomial D))

/-- On the upper half-plane the form is `H_{-D}(j) Δ^h` for the CM parameters. -/
theorem cmClearingForm_apply (D : ℕ) (z : UpperHalfPlane) :
    cmClearingForm D z =
      (cmClassPolynomial D).eval (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z) *
        ModularForm.discriminant z ^ cmClassNumber D := by
  rw [cmClearingForm, ModularForm.mcast_apply, polynomialClearingForm_apply,
    cmClassPolynomial_natDegree]

/-- Its constant Fourier coefficient equals one. -/
theorem constantCoeff_qExpansion_cmClearingForm (D : ℕ) :
    (UpperHalfPlane.qExpansion 1 (cmClearingForm D)).constantCoeff = 1 := by
  rw [cmClearingForm, ModularForm.qExpansion_mcast]
  exact constantCoeff_qExpansion_polynomialClearingForm_monic (cmClassPolynomial_monic D)

/-- The clearing form vanishes at each of the given ideal lattices. -/
theorem exists_cmClearingForm_zero (D : ℕ)
    (A : ClassGroup (𝓞 (CMField D))) :
    ∃ z : UpperHalfPlane,
      ModularForm.E₄ z ^ 3 / ModularForm.discriminant z = cmClassJ D A ∧
        cmClearingForm D z = 0 := by
  obtain ⟨z, hz⟩ := exists_cmClassJ_eq_modularJ D A
  refine ⟨z, hz.symm, ?_⟩
  rw [cmClearingForm_apply, ← hz, cmClassPolynomial_isRoot D A, zero_mul]

end NewmanParity
