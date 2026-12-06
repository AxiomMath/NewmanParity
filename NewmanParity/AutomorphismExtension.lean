module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Extending field automorphisms to an algebraically closed overfield

Pass to the rational function field of a transcendence basis, extend the
coefficient automorphism there, and use uniqueness of algebraic closures.
-/

public section

namespace NewmanParity

/-- A field automorphism extends to any algebraically closed overfield. -/
theorem exists_ringEquiv_extension {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] (σ : F ≃+* F) :
    ∃ τ : E ≃+* E, ∀ a : F, τ (algebraMap F E a) = algebraMap F E (σ a) := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F E
  let P := MvPolynomial ι F
  let K := FractionRing P
  let U := IntermediateField.adjoin F (Set.range x)
  let e : K ≃ₐ[F] U := hx.1.aevalEquivField
  let p : P ≃+* P := RingEquiv.ofRingHom (MvPolynomial.map σ.toRingHom)
    (MvPolynomial.map σ.symm.toRingHom)
    (RingHom.ext fun z ↦ MvPolynomial.map_leftInverse (f := σ.toRingHom)
      (g := σ.symm.toRingHom) σ.apply_symm_apply z)
    (RingHom.ext fun z ↦ MvPolynomial.map_leftInverse (f := σ.symm.toRingHom)
      (g := σ.toRingHom) σ.symm_apply_apply z)
  let q : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv p
  have hp (a : F) : p (algebraMap F P a) = algebraMap F P (σ a) := by
    change MvPolynomial.map σ.toRingHom (MvPolynomial.C a) = MvPolynomial.C (σ a)
    rw [MvPolynomial.map_C]
    rfl
  have hq (a : F) : q (algebraMap F K a) = algebraMap F K (σ a) := by
    rw [IsScalarTower.algebraMap_apply F P K, IsScalarTower.algebraMap_apply F P K,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap, hp]
  let g : U ≃+* U := e.symm.toRingEquiv.trans (q.trans e.toRingEquiv)
  have hg (a : F) : g (algebraMap F U a) = algebraMap F U (σ a) := by
    change e (q (e.symm (algebraMap F U a))) = _
    rw [e.symm.commutes, hq, e.commutes]
  let : IsAlgClosure U E := ⟨inferInstance, hx.isAlgebraic_field⟩
  refine ⟨IsAlgClosure.equivOfEquiv E E g, fun a ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply F U E, IsScalarTower.algebraMap_apply F U E,
    IsAlgClosure.equivOfEquiv_algebraMap, hg]

end NewmanParity
