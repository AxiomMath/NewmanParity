module

public import NewmanParity.CMIdealHomothety
public import NewmanParity.CMPeriodHomothety

/-!
# Ideal classes of positive CM forms

A form is sent to the ideal whose complex lattice is its normalized period
lattice. This class is independent of integral changes of periods, and all
maximal-order ideal classes arise in this way.
-/

public section

open UpperHalfPlane NumberField
open scoped MatrixGroups

namespace NewmanParity

/-- The fractional ideal whose lattice image is `ℤτ + ℤ`. -/
noncomputable def PositiveCMForm.normalizedFractionalIdeal {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) : CMFractionalIdeal D :=
  (Q.exists_normalizedFractionalIdeal hd hD hsq).choose

/-- The fractional ideal of a form realizes exactly the normalized lattice,
without any unspecified homothety. -/
theorem PositiveCMForm.mem_latticeImage_normalizedFractionalIdeal {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (x : ℂ) :
    x ∈ cmLatticeImage D (Q.normalizedFractionalIdeal hd hD hsq) ↔
      x ∈ cmPeriodSpan (Q.point hd) :=
  ((Q.exists_normalizedFractionalIdeal hd hD hsq).choose_spec x).symm

/-- The ideal class of the normalized form lattice. -/
noncomputable def PositiveCMForm.idealClass {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) : ClassGroup (𝓞 (CMField D)) :=
  ClassGroup.mk (CMField D) (Q.normalizedFractionalIdeal hd hD hsq)

/-- The form class is the class of its actual normalized fractional ideal. -/
theorem PositiveCMForm.idealClass_eq_mk {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    Q.idealClass hd hD hsq = ClassGroup.mk (CMField D) (Q.normalizedFractionalIdeal hd hD hsq) := by
  rw [PositiveCMForm.idealClass]

/-- The ideal classes agree exactly for the integral modular orbits of their
upper-half-plane points. -/
theorem PositiveCMForm.idealClass_eq_iff {D : ℕ} (Q R : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    Q.idealClass hd hD hsq = R.idealClass hd hD hsq ↔
      ∃ γ : SL(2, ℤ), γ • Q.point hd = R.point hd := by
  rw [eq_comm]
  unfold PositiveCMForm.idealClass
  rw [cmClass_mk_eq_iff_latticeHomothety]
  simp only [PositiveCMForm.mem_latticeImage_normalizedFractionalIdeal]
  constructor
  · rintro ⟨u, hu⟩
    exact exists_sl_smul_of_cmPeriodSpan_homothety _ _ u hu
  · rintro ⟨γ, hγ⟩
    let z := Q.point hd
    let u : ℂ := (γ 1 0 : ℤ) * (z : ℂ) + (γ 1 1 : ℤ)
    let U := Units.mk0 u (cmPeriod_mobius_periods γ z).1
    refine ⟨U, ?_⟩
    rw [← hγ]
    exact cmPeriodSpan_mobius γ z

/-- For an integral ideal basis the normalized period lattice is its actual
embedded lattice divided by the second period. -/
theorem cmLatticeImage_eq_scaled_periodSpan (D : ℕ) (I : CMFractionalIdeal D)
    (B : Module.Basis (Fin 2) ℚ (CMField D))
    (hB : ∀ x : CMField D, x ∈ Submodule.span ℤ (Set.range B) ↔ x ∈ (I : Set (CMField D)))
    (hi : 0 < (cmComplexEmbedding D (B 1) / cmComplexEmbedding D (B 0)).im) :
    let z : ℍ := ⟨_, hi⟩
    ∀ x : ℂ, x ∈ cmLatticeImage D I ↔
      ∃ y ∈ cmPeriodSpan z, cmComplexEmbedding D (B 0) * y = x := by
  let f := cmComplexEmbedding D
  let z : ℍ := ⟨f (B 1) / f (B 0), hi⟩
  let w := f (B 0)
  have hw : w ≠ 0 := fun h ↦ B.ne_zero 0 (f.injective (h.trans (map_zero f).symm))
  have hzw : (z : ℂ) * w = f (B 1) := div_mul_cancel₀ _ hw
  have hpair : Set.range B = {B 1, B 0} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm, or_comm]
  have hcalc (a b : ℤ) : w * ((a : ℂ) * (z : ℂ) + (b : ℂ)) = f (a • B 1 + b • B 0) := by
    simp only [map_add, zsmul_eq_mul, map_mul, map_intCast]
    rw [mul_add, mul_left_comm w, mul_comm w (z : ℂ), hzw, mul_comm w (b : ℂ)]
  change ∀ x, x ∈ cmLatticeImage D I ↔ ∃ y ∈ cmPeriodSpan z, w * y = x
  intro x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hs' := (hB s).mpr hs
    rw [hpair] at hs'
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hs'
    exact ⟨_, (mem_cmPeriodSpan z _).mpr ⟨a, b, rfl⟩, hcalc a b⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, b, rfl⟩ := (mem_cmPeriodSpan z y).mp hy
    refine ⟨a • B 1 + b • B 0, (hB _).mp ?_, (hcalc a b).symm⟩
    rw [hpair]
    exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩

/-- Every maximal-order ideal class has a positive integral form representative
of the fundamental discriminant. -/
theorem surjective_positiveCMForm_idealClass (D : ℕ) (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) :
    Function.Surjective (fun Q : PositiveCMForm D ↦ Q.idealClass hd hD hsq) := by
  intro A
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective A
  let J := FractionalIdeal.mk0 (CMField D) I
  have hJ : ClassGroup.mk (CMField D) J = A := (ClassGroup.mk_mk0 _ I).trans hI
  obtain ⟨B, hB, hi⟩ := exists_cmFractionalBasis D J
  obtain ⟨Q, hQ⟩ := exists_positiveCMForm_of_fractionalBasis D hd hD hsq J B hB hi
  let z : ℍ := ⟨_, hi⟩
  have hz : Q.point hd = z := UpperHalfPlane.ext hQ
  let w := cmComplexEmbedding D (B 0)
  have hw : w ≠ 0 := fun h ↦ B.ne_zero 0 ((cmComplexEmbedding D).injective
    (h.trans (map_zero _).symm))
  refine ⟨Q, ?_⟩
  rw [← hJ]
  unfold PositiveCMForm.idealClass
  apply (cmClass_mk_eq_iff_latticeHomothety _ _ _).mpr
  refine ⟨Units.mk0 w hw, ?_⟩
  simp only [PositiveCMForm.mem_latticeImage_normalizedFractionalIdeal, hz]
  exact cmLatticeImage_eq_scaled_periodSpan D J B hB hi

/-- The lattice `j`-invariant of an ideal with normalized periods `(τ,1)`
equals the modular invariant `E₄(τ)³/Δ(τ)` at that very period ratio. -/
theorem cmLatticeJ_eq_modularJ_of_periodSpan (D : ℕ) (I : CMFractionalIdeal D) (z : ℍ)
    (h : ∀ x : ℂ, x ∈ cmLatticeImage D I ↔ x ∈ cmPeriodSpan z) :
    cmLatticeJ D I = ModularForm.E₄ z ^ 3 / ModularForm.discriminant z := by
  let f := cmComplexEmbedding D
  have hz : (z : ℂ) ∈ cmPeriodSpan z := Submodule.subset_span (by simp)
  obtain ⟨γ, _, hγraw⟩ := (h (z : ℂ)).mpr hz
  have hγ : f γ = (z : ℂ) := hγraw
  have hli : LinearIndependent ℚ ![(1 : CMField D), γ] := by
    apply (LinearIndependent.pair_iff' one_ne_zero).mpr
    intro r hr
    have hr' := congrArg f hr
    rw [Algebra.smul_def, mul_one, AlgHom.commutes, hγ] at hr'
    have hi := congrArg Complex.im hr'
    change ((r : ℂ).im) = (z : ℂ).im at hi
    simp only [Complex.ratCast_im] at hi
    exact z.im_pos.ne' hi.symm
  have hrank : Fintype.card (Fin 2) = Module.finrank ℚ (CMField D) := by
    rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-(cmShift D : ℚ)) 1)]
  let B := basisOfLinearIndependentOfCardEqFinrank hli hrank
  have hB : (B : Fin 2 → CMField D) = ![1, γ] :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hrank
  have hB0 : B 0 = 1 := by simpa using congrFun hB (0 : Fin 2)
  have hB1 : B 1 = γ := by simpa using congrFun hB (1 : Fin 2)
  have hpair : Set.range B = {γ, 1} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, hB0, hB1, eq_comm, or_comm]
  have hcalc (a b : ℤ) :
      f (a • γ + b • (1 : CMField D)) = (a : ℂ) * (z : ℂ) + (b : ℂ) := by
    simp only [zsmul_eq_mul, map_add, map_mul, map_intCast, hγ, mul_one]
  have hspan (x : CMField D) : x ∈ Submodule.span ℤ (Set.range B) ↔ x ∈ (I : Set (CMField D)) := by
    rw [hpair, Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      have he := (h (f (a • γ + b • (1 : CMField D)))).mpr
        ((mem_cmPeriodSpan _ _).mpr ⟨a, b, (hcalc a b).symm⟩)
      obtain ⟨y, hy, he⟩ := he
      exact f.injective he ▸ hy
    · intro hx
      have hx' := (h (f x)).mp ⟨x, hx, rfl⟩
      obtain ⟨a, b, hab⟩ := (mem_cmPeriodSpan z _).mp hx'
      exact ⟨a, b, f.injective ((hcalc a b).trans hab)⟩
  have he : f (B 1) / f (B 0) = (z : ℂ) := by
    rw [hB0, hB1, hγ, map_one, div_one]
  have hi : 0 < (f (B 1) / f (B 0)).im := he ▸ z.im_pos
  let z' : ℍ := ⟨f (B 1) / f (B 0), hi⟩
  have hz' : z' = z := UpperHalfPlane.ext he
  have hj : cmLatticeJ D I = ModularForm.E₄ z' ^ 3 / ModularForm.discriminant z' :=
    cmLatticeJ_eq_modularJ D I B hspan hi
  rwa [hz'] at hj

/-- A form's class-group singular modulus agrees with the modular invariant
at the form's CM point. -/
theorem PositiveCMForm.cmClassJ_idealClass {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    cmClassJ D (Q.idealClass hd hD hsq) =
      ModularForm.E₄ (Q.point hd) ^ 3 / ModularForm.discriminant (Q.point hd) := by
  rw [PositiveCMForm.idealClass, cmClassJ_mk]
  exact cmLatticeJ_eq_modularJ_of_periodSpan _ _ _
    (Q.mem_latticeImage_normalizedFractionalIdeal hd hD hsq)

end NewmanParity
