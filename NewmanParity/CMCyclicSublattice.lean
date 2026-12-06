import NewmanParity.CMSelfIsogeny
import NewmanParity.CMPeriodPairs

/-!
# Cyclic self-isogeny of an ideal-class lattice

Multiplication by the square root of the discriminant gives a cyclic quotient
of order `D` for each ideal-class lattice.
-/

open scoped nonZeroDivisors PeriodPair
open NumberField

namespace NewmanParity

noncomputable section

private def cmIdealEmbedding (D : ℕ) : 𝓞 (CMField D) →+* ℂ :=
  (cmComplexEmbedding D).toRingHom.comp (algebraMap (𝓞 (CMField D)) (CMField D))

private theorem cmIdealEmbedding_injective (D : ℕ) : Function.Injective (cmIdealEmbedding D) :=
  (cmComplexEmbedding D).injective.comp (IsFractionRing.injective _ _)

private theorem cmFractionalIdeal_principal_mul_mk0 (D : ℕ) (I : (Ideal (𝓞 (CMField D)))⁰)
    (a : 𝓞 (CMField D)) (ha : (a : CMField D) ≠ 0) :
    ↑(toPrincipalIdeal (𝓞 (CMField D)) (CMField D) (Units.mk0 (a : CMField D) ha) *
      FractionalIdeal.mk0 (CMField D) I) =
      (↑(Ideal.span {a} * (I : Ideal (𝓞 (CMField D)))) :
        FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) := by
  rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0,
    FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
  rfl

private theorem cmPeriodPair_lattice_eq_map (D : ℕ) (I : Ideal (𝓞 (CMField D))) (L : PeriodPair)
    (hL : ∀ z : ℂ, z ∈ L.lattice ↔
      ∃ (x : CMField D), x ∈ (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ∧
        cmComplexEmbedding D x = z) :
    L.lattice.toAddSubgroup = I.toAddSubgroup.map (cmIdealEmbedding D).toAddMonoidHom := by
  ext z
  change z ∈ L.lattice ↔ ∃ x ∈ I, cmIdealEmbedding D x = z
  rw [hL]
  simp only [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hzx⟩
    exact ⟨x, hx, hzx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨algebraMap (𝓞 (CMField D)) (CMField D) x, ⟨x, hx, rfl⟩, rfl⟩

/-- The lattice of each ideal class admits a cyclic index-`D` sublattice with the same
`j`-invariant, coming from multiplication by the square root of `-D`. -/
theorem exists_cmCyclicSelfIsogeny (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) :
    ∃ L L' : PeriodPair, (L'.lattice : Set ℂ) ⊆ L.lattice ∧
      PeriodPair.sublatticeIndex L L' = D ∧
      IsAddCyclic (PeriodPair.sublatticeQuotient L L') ∧
      L'.jLattice = L.jLattice ∧ L.jLattice = cmClassJ D A := by
  have hnD : D ≠ 0 := by omega
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective A
  let a := cmSqrt D hD hsq
  have ha : (a : CMField D) ≠ 0 := by
    intro hz
    have hz' : a = 0 := (IsFractionRing.injective (𝓞 (CMField D)) (CMField D))
      (hz.trans (map_zero (algebraMap _ _)).symm)
    have hnorm := cmSqrt_norm D hD hsq
    change Algebra.norm ℤ a = _ at hnorm
    rw [hz', Algebra.norm_zero, eq_comm, Nat.cast_eq_zero] at hnorm
    exact hnD hnorm
  let I₀ := FractionalIdeal.mk0 (CMField D) I
  let u := Units.mk0 (a : CMField D) ha
  obtain ⟨L, hG, hL⟩ := exists_cmPeriodPair D I₀
  let I₁ := toPrincipalIdeal (𝓞 (CMField D)) (CMField D) u * I₀
  obtain ⟨L', hG', hL'⟩ := exists_cmPeriodPair D I₁
  have hj : L.jLattice = cmLatticeJ D I₀ := by
    unfold PeriodPair.jLattice PeriodPair.g₂ PeriodPair.g₃ cmLatticeJ
    rw [hG, hG]
  have hj' : L'.jLattice = cmLatticeJ D I₁ := by
    unfold PeriodPair.jLattice PeriodPair.g₂ PeriodPair.g₃ cmLatticeJ
    rw [hG', hG']
  have hlattice := cmPeriodPair_lattice_eq_map D (I : Ideal _) L (by
    intro z
    change z ∈ L.lattice ↔ ∃ x ∈ ((↑(I : Ideal (𝓞 (CMField D))) :
      FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) : Set (CMField D)), cmComplexEmbedding D x = z
    rw [← FractionalIdeal.coe_mk0 (CMField D) I]
    exact hL z)
  have hlattice' := cmPeriodPair_lattice_eq_map D (Ideal.span {a} * (I : Ideal _)) L' (by
    intro z
    change z ∈ L'.lattice ↔ ∃ x ∈ ((↑(Ideal.span {a} * (I : Ideal (𝓞 (CMField D)))) :
      FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) : Set (CMField D)), cmComplexEmbedding D x = z
    rw [← cmFractionalIdeal_principal_mul_mk0 D I a ha]
    exact hL' z)
  have hsub : (L'.lattice : Set ℂ) ⊆ L.lattice := by
    change L'.lattice.toAddSubgroup ≤ L.lattice.toAddSubgroup
    rw [hlattice', hlattice]
    apply AddSubgroup.map_mono
    exact (Ideal.mul_le_right : Ideal.span {a} * (I : Ideal _) ≤ (I : Ideal _))
  have hI : (I : Ideal (𝓞 (CMField D))) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact nonZeroDivisors.coe_ne_zero I
  have hidx : PeriodPair.sublatticeIndex L L' = D := by
    change L'.lattice.toAddSubgroup.relIndex L.lattice.toAddSubgroup = D
    rw [hlattice', hlattice, AddSubgroup.relIndex_map_map_of_injective _ _
      (cmIdealEmbedding_injective D), cmSqrtIdeal_relIndex D hD hsq I hI]
  have hcyc : IsAddCyclic (PeriodPair.sublatticeQuotient L L') := by
    let G := PeriodPair.sublatticeQuotient L L'
    have hG : Nat.card G = D := hidx
    let : Finite (Multiplicative G) := Nat.finite_of_card_ne_zero (hG.trans_ne hnD)
    have hcard : Nat.card (Multiplicative G) = D := hG
    let : IsZGroup (Multiplicative G) := IsZGroup.of_squarefree (hcard ▸ hsq)
    exact isCyclic_multiplicative_iff.mp inferInstance
  have hjSame : L'.jLattice = L.jLattice :=
    hj'.trans ((cmLatticeJ_principal_mul D I₀ u).trans hj.symm)
  refine ⟨L, L', hsub, hidx, hcyc, hjSame, ?_⟩
  rw [← ClassGroup.mk_mk0 (CMField D) I, cmClassJ_mk]
  exact hj

end

end NewmanParity
