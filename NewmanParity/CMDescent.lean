
import NewmanParity.AutomorphismExtension
import NewmanParity.CMGaloisClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Fixed-field descent for the Hilbert class product

The action on the distinct singular moduli induces a permutation of the ideal
classes. The coefficients are fixed by that permutation and hence by all
complex field automorphisms. Algebraic integers with that property are
ordinary integers.
-/


open NumberField Polynomial

namespace NewmanParity

/-- The complex Hilbert class polynomial is fixed under every field automorphism. -/
theorem cmClassPolynomial_map_ringEquiv (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (σ : ℂ ≃+* ℂ) : (cmClassPolynomial D).map σ.toRingHom = cmClassPolynomial D := by
  classical
  choose f hf using exists_cmClassJ_eq_apply_ringEquiv D hD hsq σ
  have hfi : Function.Injective f := by
    intro A B h
    apply cmClassJ_injective D
    apply σ.injective
    rw [← hf A, ← hf B, h]
  let e := Equiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩
  simp only [cmClassPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  apply Fintype.prod_equiv e
  intro A
  change X - C (σ (cmClassJ D A)) = X - C (cmClassJ D (f A))
  rw [hf A]

/-- An algebraic integer fixed by every complex field automorphism lies in `ℤ`. -/
theorem exists_int_of_isIntegral_of_ringEquiv_fixed {z : ℂ} (hz : IsIntegral ℤ z)
    (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ n : ℤ, (n : ℂ) = z := by
  let E := algebraicClosure ℚ ℂ
  let a : E := ⟨z, mem_algebraicClosure_iff'.mpr (hz.tower_top (A := ℚ))⟩
  have ha : a ∈ Set.range (algebraMap ℚ E) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
    intro σ
    obtain ⟨τ, hτ⟩ := exists_ringEquiv_extension (E := ℂ) σ.toRingEquiv
    apply Subtype.val_injective
    exact (hτ a).symm.trans (h τ)
  obtain ⟨r, hr⟩ := ha
  have he : (r : ℂ) = z := congrArg Subtype.val hr
  have hrat : IsIntegral ℤ r := (isIntegral_ratCast_iff (K := ℂ) (R := ℤ)).mp (he.symm ▸ hz)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat
  refine ⟨n, ?_⟩
  have hn' : (n : ℚ) = r := hn
  exact (show (n : ℂ) = (r : ℂ) by exact_mod_cast hn').trans he

/-- A polynomial whose complex coefficients are all integers is the image of an
integer polynomial. The preimage is constructed on the given finite support. -/
theorem exists_polynomial_map_int_of_coeff {P : Polynomial ℂ}
    (h : ∀ k, ∃ n : ℤ, (n : ℂ) = P.coeff k) :
    ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℂ) = P := by
  classical
  choose c hc using h
  refine ⟨∑ k ∈ P.support, monomial k (c k), ?_⟩
  calc
    _ = ∑ k ∈ P.support, monomial k (P.coeff k) := by
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [map_monomial]
      exact congrArg (monomial k) (hc k)
    _ = P := P.sum_monomial_eq

end NewmanParity
