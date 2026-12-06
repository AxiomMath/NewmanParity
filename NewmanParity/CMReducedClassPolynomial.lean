import NewmanParity.CMResidueSeparability
import Mathlib.FieldTheory.Separable

/-!
# The genuine Hilbert class polynomial at two

Coefficientwise specialization commutes with the ideal-class product.
At the chosen common place every individual singular modulus remains
nonzero and the distinct ideal classes remain distinct. Consequently the
actual reduction over `ZMod 2` is separable with nonzero constant term.
-/

open NumberField Polynomial

namespace NewmanParity

private abbrev ComplexIntegers := integralClosure ℤ ℂ

private noncomputable def cmClassInteger {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) : ComplexIntegers :=
  ⟨cmClassJ D A, cmClassJ_isIntegral D hD hsq A⟩

private theorem cmHilbertClassPolynomialInt_map_eq_integer_prod {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).map (Int.castRingHom ComplexIntegers) =
      ∏ A : ClassGroup (𝓞 (CMField D)), (X - C (cmClassInteger hD hsq A)) := by
  let ι := (integralClosure ℤ ℂ).val.toRingHom
  apply Polynomial.map_injective ι Subtype.val_injective
  rw [Polynomial.map_map, RingHom.ext_int (ι.comp (Int.castRingHom ComplexIntegers))
    (Int.castRingHom ℂ), map_cmHilbertClassPolynomialInt]
  simp only [cmClassPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  rfl

/-- Base change of the classical reduction gives exactly the full product
of the reductions of individual classical singular moduli. -/
theorem map_cmHilbertClassPolynomialModTwo_eq_prod {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) {K : Type*} [Field K] [CharP K 2]
    (ρ : ComplexIntegers →+* K) :
    (cmHilbertClassPolynomialModTwo D hD hsq).map (ZMod.castHom (dvd_refl 2) K) =
      ∏ A : ClassGroup (𝓞 (CMField D)), (X - C (ρ (cmClassInteger hD hsq A))) := by
  have hp := congrArg (Polynomial.map ρ)
    (cmHilbertClassPolynomialInt_map_eq_integer_prod hD hsq)
  simp only [Polynomial.map_map, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C] at hp
  rw [cmHilbertClassPolynomialModTwo, Polynomial.map_map,
    RingHom.ext_int ((ZMod.castHom (dvd_refl 2) K).comp (Int.castRingHom (ZMod 2)))
      (ρ.comp (Int.castRingHom ComplexIntegers))]
  exact hp

/-- At the fixed place, the base change has one linear factor for every
actual ideal class. -/
theorem map_cmHilbertClassPolynomialModTwo_eq_residue_prod {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialModTwo D hD hsq).map (ZMod.castHom (dvd_refl 2) ComplexTwoResidue) =
      ∏ A : ClassGroup (𝓞 (CMField D)), (X - C (cmClassJResidue hD hsq A)) :=
  map_cmHilbertClassPolynomialModTwo_eq_prod hD hsq complexTwoResidueMap

/-- The actual reduced classical Hilbert class polynomial is separable. -/
theorem separable_cmHilbertClassPolynomialModTwo {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialModTwo D hD hsq).Separable := by
  apply (Polynomial.separable_map (ZMod.castHom (dvd_refl 2) ComplexTwoResidue)).mp
  rw [map_cmHilbertClassPolynomialModTwo_eq_residue_prod]
  exact Polynomial.separable_prod_X_sub_C_iff.mpr (cmClassJResidue_injective hd hD hsq)

/-- Zero is not a root of the actual reduced classical Hilbert class polynomial. -/
theorem coeff_zero_cmHilbertClassPolynomialModTwo_ne_zero {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialModTwo D hD hsq).coeff 0 ≠ 0 := by
  let ι := ZMod.castHom (dvd_refl 2) ComplexTwoResidue
  have he : ((cmHilbertClassPolynomialModTwo D hD hsq).map ι).eval 0 ≠ 0 := by
    rw [map_cmHilbertClassPolynomialModTwo_eq_residue_prod, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro A _
    simpa only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero] using
      cmClassJResidue_ne_zero hd hD hsq A
  intro h
  exact he (by
    rw [← coeff_zero_eq_eval_zero, coeff_map, h, map_zero])

/-- The roots in the residue field are exactly the individual reduced
classical singular moduli. -/
theorem eval_map_cmHilbertClassPolynomialModTwo_eq_zero_iff {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) (x : ComplexTwoResidue) :
    ((cmHilbertClassPolynomialModTwo D hD hsq).map
      (ZMod.castHom (dvd_refl 2) ComplexTwoResidue)).eval x = 0 ↔
      ∃ A : ClassGroup (𝓞 (CMField D)), x = cmClassJResidue hD hsq A := by
  classical
  rw [map_cmHilbertClassPolynomialModTwo_eq_residue_prod, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, eval_sub, eval_X, eval_C, true_and, sub_eq_zero]

end NewmanParity
