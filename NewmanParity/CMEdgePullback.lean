import NewmanParity.CMEdgePolynomial
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# The exact univariate comparison at two

Homogenizing to the polynomial's degree and substituting the pair
`(X²+1, X)` gives the polynomial `X^h P(X + X⁻¹)`. In the algebraic
closure the two linear factors for each ideal class combine to one such
homogenized factor. Coefficient-map injectivity then descends the identity.
-/

open NumberField Polynomial
open scoped Matrix

namespace NewmanParity

/-- The polynomial obtained from `P(X + X⁻¹)` by clearing the denominator
with `X` to the power `P.natDegree`. -/
noncomputable def etaReciprocalPullback {R : Type*} [CommRing R] (P : R[X]) : R[X] :=
  MvPolynomial.eval₂ C ![X ^ 2 + 1, X] (P.homogenize P.natDegree)

/-- Away from zero, the denominator-cleared transform evaluates to the
ordinary reciprocal substitution multiplied by the entire power of `x`. -/
theorem eval₂_etaReciprocalPullback {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) (P : R[X]) (hP : P.Monic) {x : L} (hx : x ≠ 0) :
    (etaReciprocalPullback P).eval₂ f x = x ^ P.natDegree * P.eval₂ f (x + x⁻¹) := by
  let e := eval₂RingHom f x
  unfold etaReciprocalPullback
  change e (MvPolynomial.eval₂ C _ _) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hcomp : e.comp C = f := by
    apply RingHom.ext
    exact fun a ↦ eval₂_C f x
  rw [hcomp, ← RingHom.id_comp f, ← MvPolynomial.eval₂_map]
  change MvPolynomial.eval (⇑e ∘ ![X ^ 2 + 1, X]) (MvPolynomial.map f _) = _
  rw [← homogenize_map]
  have hvars : (⇑e ∘ ![X ^ 2 + 1, X]) = ![x ^ 2 + 1, x] := by
    funext i
    fin_cases i <;> simp [e, eval₂_add, eval₂_pow]
  rw [hvars, Polynomial.eval_homogenize (hP.natDegree_map f).le _
    (show (![x ^ 2 + 1, x] : Fin 2 → L) 1 ≠ 0 from hx)]
  rw [show ((![x ^ 2 + 1, x] : Fin 2 → L) 0) / ![x ^ 2 + 1, x] 1 = x + x⁻¹ by
    change (x ^ 2 + 1) / x = _
    field_simp, eval_map]
  exact mul_comm _ _

private theorem etaReciprocalPullback_map {R L : Type*} [CommRing R] [CommRing L]
    (f : R →+* L) (hf : Function.Injective f) (P : R[X]) :
    (etaReciprocalPullback P).map f = etaReciprocalPullback (P.map f) := by
  unfold etaReciprocalPullback
  rw [natDegree_map_eq_of_injective hf, homogenize_map,
    MvPolynomial.eval₂_map]
  change mapRingHom f (MvPolynomial.eval₂ C _ _) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · apply RingHom.ext
    intro a
    exact Polynomial.map_C f
  · funext i
    fin_cases i <;> simp

private theorem etaReciprocalPullback_prod {L I : Type*} [Field L] [Fintype I]
    (t : I → L) (ht : ∀ i, t i ≠ 0) :
    etaReciprocalPullback (∏ i : I, (X - C (t i + (t i)⁻¹))) =
      ∏ i : I, ((X - C (t i)) * (X - C ((t i)⁻¹))) := by
  let p (i : I) : L[X] := X - C (t i + (t i)⁻¹)
  have hp (i : I) : (p i).natDegree = 1 := natDegree_X_sub_C _
  unfold etaReciprocalPullback
  change (MvPolynomial.eval₂Hom C ![X ^ 2 + 1, X])
    ((∏ i : I, p i).homogenize (∏ i : I, p i).natDegree) = _
  rw [natDegree_prod _ p (fun i _ ↦ (monic_X_sub_C _ : (p i).Monic).ne_zero)]
  simp only [hp]
  rw [homogenize_finsetProd (p := p) (n := fun _ ↦ 1) (fun i _ ↦ (hp i).le), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change MvPolynomial.eval₂ C ![X ^ 2 + 1, X] ((p i).homogenize 1) = _
  dsimp only [p]
  rw [homogenize_sub, homogenize_X one_ne_zero, homogenize_C]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_self, pow_zero, pow_one,
    mul_one, map_add]
  have hmul : C (t i) * C (t i)⁻¹ = (1 : L[X]) := by
    rw [← map_mul, mul_inv_cancel₀ (ht i), map_one]
  linear_combination -hmul

section Split

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "H" => cmHilbertClassPolynomialModTwo D hD hsq
local notation "G" => edgePolynomial H
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "H₆" => cmLevelSixClassPolynomialInt hd hD hsq

/-- Proposition (comparison) in polynomial form: `G` is obtained from the
actual reduced level-six class polynomial by `X^h P_D(X + X⁻¹)`. -/
theorem edgePolynomial_C_D_eq_etaReciprocalPullback :
    G = etaReciprocalPullback ((H₆).map (Int.castRingHom (ZMod 2))) := by
  let K := AlgebraicClosure ComplexTwoResidue
  let ι := ZMod.castHom (dvd_refl 2) K
  apply Polynomial.map_injective ι ι.injective
  rw [edgePolynomial_C_D_factorization, etaReciprocalPullback_map ι ι.injective,
    Polynomial.map_map, RingHom.ext_int (ι.comp (Int.castRingHom (ZMod 2)))
      (Int.castRingHom K),
    ← cmReducedEtaClassPolynomial_eq_map_levelSixClassPolynomialInt hd hD hsq 1
      levelSixOrientation_one complexTwoAlgClosedResidueMap]
  exact (etaReciprocalPullback_prod (cmHorizontalResidue hd hD hsq)
    (fun A ↦ (cmHorizontalResidue_pair hd hD hsq A).1)).symm

include hd in
/-- The reciprocal gcd has degree twice the actual ideal class number. -/
theorem natDegree_edgePolynomial_C_D : (G).natDegree = 2 * cmClassNumber D := by
  let ι := ZMod.castHom (dvd_refl 2) (AlgebraicClosure ComplexTwoResidue)
  rw [← natDegree_map_eq_of_injective ι.injective, edgePolynomial_C_D_factorization hd hD hsq]
  rw [natDegree_prod _ _ (fun i _ ↦ ((monic_X_sub_C _).mul (monic_X_sub_C _)).ne_zero)]
  simp only [natDegree_mul (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero,
    natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact Nat.mul_comm _ _

include hd in
/-- Square-freeness, reciprocity and the two evaluations in the comparison
proposition, for the actual reduced Hilbert polynomial. -/
theorem edgePolynomial_C_D_properties :
    Squarefree G ∧ (G).reverse = G ∧ (G).eval 0 = 1 ∧ (G).eval 1 = 1 := by
  have hH := monic_cmHilbertClassPolynomialModTwo D hD hsq
  have hH0 : (H).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact coeff_zero_cmHilbertClassPolynomialModTwo_ne_zero hd hD hsq
  exact ⟨squarefree_edgePolynomial hH (separable_cmHilbertClassPolynomialModTwo hd hD hsq) hH0,
    reverse_edgePolynomial hH, eval_zero_edgePolynomial hH, eval_one_edgePolynomial hH0⟩

end Split

end NewmanParity
