import NewmanParity.CMCyclicSublattice
import NewmanParity.CMDescent
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Data.ZMod.Basic
import Theorems.Thm_ModularCurve_ModularPolynomialData_eval_jLattice_eq_zero_of_isAddCyclic
import Theorems.Thm_ModularCurve_ModularPolynomialData_isUnit_leadingCoeff_diag_of_squarefree_of_not_isSquare
import Theorems.Thm_ModularCurve_nonempty_modularPolynomialData_of_squarefree

/-!
# Integrality of the Hilbert class polynomial

A cyclic self-isogeny of nonsquare degree gives an integral equation for its
singular modulus by diagonal specialization. The integer coefficients of the
class product then follow from its invariance under complex automorphisms.
-/

open scoped PeriodPair
open NumberField

namespace NewmanParity

noncomputable section

private lemma eval₂_diag (P : Polynomial (Polynomial ℤ)) (z : ℂ) :
    (P.eval₂ (RingHom.id (Polynomial ℤ)) Polynomial.X).eval₂ (Int.castRingHom ℂ) z =
      (P.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) z)).eval z := by
  let f := Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
  have h : f.comp (Polynomial.eval₂RingHom (RingHom.id (Polynomial ℤ)) Polynomial.X) =
      Polynomial.eval₂RingHom f z := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [f]
    · simp [f]
  exact (DFunLike.congr_fun h P).trans (by rw [Polynomial.eval, Polynomial.eval₂_map]; rfl)

open Polynomial in
private lemma isIntegral_of_isUnit_leadingCoeff {P : Polynomial ℤ} {z : ℂ}
    (hu : IsUnit P.leadingCoeff) (hz : P.eval₂ (Int.castRingHom ℂ) z = 0) :
    IsIntegral ℤ z := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨C (↑u⁻¹ : ℤ) * P, ?_, ?_⟩
  · change (C (↑u⁻¹ : ℤ) * P).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, ← hu, Units.inv_mul]
  · change (C (↑u⁻¹ : ℤ) * P).eval₂ (Int.castRingHom ℂ) z = 0
    rw [eval₂_mul, hz, mul_zero]

/-- Every singular modulus of the indicated maximal order is an algebraic integer. -/
theorem cmClassJ_isIntegral (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) : IsIntegral ℤ (cmClassJ D A) := by
  have hnD : D ≠ 0 := by omega
  have hNS : ¬ IsSquare D := by
    rintro ⟨x, hx⟩
    have hu := hsq x (dvd_of_eq hx.symm)
    have hx1 := Nat.isUnit_iff.mp hu
    rw [hx1] at hx
    omega
  let : NeZero D := ⟨hnD⟩
  obtain ⟨L, L', hsub, hidx, hcyc, hjSame, hj⟩ := exists_cmCyclicSelfIsogeny D hD hsq A
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData_of_squarefree D hsq
  have hroot := data.eval_jLattice_eq_zero_of_isAddCyclic D L L' hsub hidx hcyc
  rw [hjSame, ← eval₂_diag] at hroot
  rw [← hj]
  exact isIntegral_of_isUnit_leadingCoeff
    (data.isUnit_leadingCoeff_diag_of_squarefree_of_not_isSquare D hsq hNS) hroot

set_option maxHeartbeats 800000 in
-- Coefficient integrality requires elaborating the product and integral-closure instances.
open Polynomial in
private lemma isIntegral_coeff_prod_X_sub_C {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ S, IsIntegral ℤ (f i)) (n : ℕ) :
    IsIntegral ℤ ((S.prod (fun i ↦ X - C (f i))).coeff n) := by
  refine Polynomial.isIntegral_coeff_prod (R := ℤ) (S := ℂ) S
    (fun i ↦ (X : Polynomial ℂ) - C (f i)) ?_ n
  intro i hi k
  have hz : IsIntegral ℤ (0 : ℂ) := isIntegral_zero
  have ho : IsIntegral ℤ (1 : ℂ) := isIntegral_one
  have hX : IsIntegral ℤ ((X : Polynomial ℂ).coeff k) := by
    rw [coeff_X]
    split
    · exact ho
    · exact hz
  have hC : IsIntegral ℤ ((C (f i)).coeff k) := by
    rw [coeff_C]
    split
    · exact hf i hi
    · exact hz
  rw [coeff_sub]
  exact hX.sub hC


/-- The coefficients of the complex Hilbert class polynomial are algebraic integers. -/
theorem cmClassPolynomial_coeff_isIntegral (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) : IsIntegral ℤ ((cmClassPolynomial D).coeff n) :=
  isIntegral_coeff_prod_X_sub_C Finset.univ (cmClassJ D)
    (fun A _ ↦ cmClassJ_isIntegral D hD hsq A) n


/-- The actual Hilbert class polynomial descends from the complex product to `ℤ[X]`. -/
theorem cmClassPolynomial_integral (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    ∃ H : Polynomial ℤ, H.map (Int.castRingHom ℂ) = cmClassPolynomial D := by
  apply exists_polynomial_map_int_of_coeff
  intro n
  apply exists_int_of_isIntegral_of_ringEquiv_fixed (cmClassPolynomial_coeff_isIntegral D hD hsq n)
  intro σ
  simpa only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
    congrArg (fun p : Polynomial ℂ ↦ p.coeff n) (cmClassPolynomial_map_ringEquiv D hD hsq σ)

/-- The classical Hilbert class polynomial over the integers. -/
noncomputable def cmHilbertClassPolynomialInt (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) : Polynomial ℤ :=
  (cmClassPolynomial_integral D hD hsq).choose

/-- Extending coefficients to `ℂ` recovers the product over actual ideal classes. -/
theorem map_cmHilbertClassPolynomialInt (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).map (Int.castRingHom ℂ) = cmClassPolynomial D :=
  (cmClassPolynomial_integral D hD hsq).choose_spec

/-- An integer polynomial mapping to the complex product is this unique lift. -/
theorem eq_cmHilbertClassPolynomialInt_of_map_eq (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) {H : Polynomial ℤ} (hH : H.map (Int.castRingHom ℂ) = cmClassPolynomial D) :
    H = cmHilbertClassPolynomialInt D hD hsq :=
  Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    (hH.trans (map_cmHilbertClassPolynomialInt D hD hsq).symm)

/-- The integer Hilbert class polynomial is monic. -/
theorem monic_cmHilbertClassPolynomialInt (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).Monic := by
  apply Polynomial.monic_of_injective
    (f := Int.castRingHom ℂ) (Int.cast_injective : Function.Injective (Int.castRingHom ℂ))
  rw [map_cmHilbertClassPolynomialInt]
  exact cmClassPolynomial_monic D

/-- Its degree equals the cardinality of the ideal class group. -/
theorem natDegree_cmHilbertClassPolynomialInt (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).natDegree = cmClassNumber D := by
  rw [← (monic_cmHilbertClassPolynomialInt D hD hsq).natDegree_map (Int.castRingHom ℂ),
    map_cmHilbertClassPolynomialInt, cmClassPolynomial_natDegree]

/-- The coefficientwise reduction of the classical Hilbert class polynomial modulo two. -/
noncomputable def cmHilbertClassPolynomialModTwo (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) : Polynomial (ZMod 2) :=
  (cmHilbertClassPolynomialInt D hD hsq).map (Int.castRingHom (ZMod 2))

/-- Reduction preserves monicity of the Hilbert class polynomial. -/
theorem monic_cmHilbertClassPolynomialModTwo (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) : (cmHilbertClassPolynomialModTwo D hD hsq).Monic :=
  (monic_cmHilbertClassPolynomialInt D hD hsq).map _

/-- Reduction preserves its class-number degree. -/
theorem natDegree_cmHilbertClassPolynomialModTwo (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) : (cmHilbertClassPolynomialModTwo D hD hsq).natDegree = cmClassNumber D :=
  ((monic_cmHilbertClassPolynomialInt D hD hsq).natDegree_map _).trans
    (natDegree_cmHilbertClassPolynomialInt D hD hsq)

end

end NewmanParity
