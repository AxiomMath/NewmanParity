
import NewmanParity.CMPeriodPairs
import NewmanParity.CMRationalTransport
import NewmanParity.CMStableLattices
import Theorems.Thm_PeriodPair_exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet
import Theorems.Thm_PeriodPair_exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul
import Theorems.Thm_PeriodPair_exists_variableChange_smul_weierstrassCurve_eq
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq
import Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet

/-!
# The Galois action on the set of CM ideal-class invariants

Conjugating the Weierstrass coefficients transports the rational endomorphism
induced by the maximal-order generator. Its integral quadratic relation holds
before and after conjugation. The lifted multiplier on the conjugated complex
torus is therefore one of the two roots of that quadratic equation.
-/


open scoped nonZeroDivisors PeriodPair
open NumberField WeierstrassCurve

namespace NewmanParity

private noncomputable def latticeUniformization (L : PeriodPair) :
    ℂ →+ L.weierstrassCurve.toAffine.Point :=
  AddMonoidHom.mk' (L.toPoint L.discriminant_ne_zero)
    (L.isUniformization_toPoint L.discriminant_ne_zero).1

private theorem latticeUniformization_surjective (L : PeriodPair) :
    Function.Surjective (latticeUniformization L) :=
  (L.isUniformization_toPoint L.discriminant_ne_zero).2.1

private theorem latticeUniformization_eq_zero_iff (L : PeriodPair) (z : ℂ) :
    latticeUniformization L z = 0 ↔ z ∈ L.lattice :=
  ⟨(L.isUniformization_toPoint L.discriminant_ne_zero).2.2 z,
    fun hz ↦ L.toPoint_of_mem L.discriminant_ne_zero hz⟩

private theorem eq_zero_of_mul_mem_lattice (L : PeriodPair) (a : ℂ)
    (h : ∀ z : ℂ, a * z ∈ L.lattice) : a = 0 := by
  by_contra ha
  apply L.ω₁_div_two_notMem_lattice
  have he : a * ((L.ω₁ / 2) / a) = L.ω₁ / 2 := by field_simp
  exact he ▸ h _

private theorem cmOmega_relation (D : ℕ) :
    let ω := cmComplexEmbedding D QuadraticAlgebra.omega
    ω * ω + (cmShift D : ℂ) = ω := by
  dsimp only
  rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_add, map_mul,
    (cmComplexEmbedding D).commutes, (cmComplexEmbedding D).commutes]
  simp

private theorem cmLattice_omega_stable (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (I : CMFractionalIdeal D) (L : PeriodPair)
    (hL : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ x ∈ (I : Set (CMField D)), cmComplexEmbedding D x = z) :
    ∀ z ∈ L.lattice, cmComplexEmbedding D QuadraticAlgebra.omega * z ∈ L.lattice := by
  let ω₀ := cmOrderEquivRingOfIntegers D hD hsq QuadraticAlgebra.omega
  have hω₀ : (ω₀ : CMField D) = QuadraticAlgebra.omega := by
    rw [cmOrderEquivRingOfIntegers_coe]
    ext <;> simp
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (hL z).mp hz
  apply (hL _).mpr
  refine ⟨ω₀ • x, ?_, ?_⟩
  · exact (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)).val.smul_mem ω₀ hx
  · change cmComplexEmbedding D ((ω₀ : CMField D) * x) = _
    rw [hω₀, map_mul]

private theorem uniformizedEnd_relation (D : ℕ) (L : PeriodPair)
    (α : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (hα : ∀ z : ℂ, α (latticeUniformization L z) =
      latticeUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * z)) :
    ∀ P, α (α P) + cmShift D • P = α P := by
  intro P
  obtain ⟨z, rfl⟩ := latticeUniformization_surjective L P
  rw [hα, hα, ← map_nsmul, ← map_add, nsmul_eq_mul, ← mul_assoc, ← add_mul, cmOmega_relation]

private theorem end_relation_conj {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (D : ℕ) (e : A ≃+ B) (α : A →+ A)
    (h : ∀ P, α (α P) + cmShift D • P = α P) :
    let β := e.toAddMonoidHom.comp (α.comp e.symm.toAddMonoidHom)
    ∀ Q, β (β Q) + cmShift D • Q = β Q := by
  dsimp only
  intro Q
  obtain ⟨P, rfl⟩ := e.surjective Q
  simpa only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    map_add, map_nsmul] using congrArg e (h P)

private theorem multiplier_relation (D : ℕ) (L : PeriodPair)
    (β : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (a : ℂ) (hβ : ∀ z : ℂ, β (latticeUniformization L z) = latticeUniformization L (a * z))
    (hrel : ∀ P, β (β P) + cmShift D • P = β P) : a * a + (cmShift D : ℂ) = a := by
  apply sub_eq_zero.mp
  apply eq_zero_of_mul_mem_lattice L
  intro z
  apply (latticeUniformization_eq_zero_iff L _).mp
  have h := hrel (latticeUniformization L z)
  rw [hβ, hβ, ← map_nsmul, ← map_add, nsmul_eq_mul, ← mul_assoc, ← add_mul] at h
  rw [sub_mul, map_sub, h, sub_self]

private theorem cmOmega_stable_of_multiplier (D : ℕ) (L : PeriodPair)
    (β : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (a : ℂ) (hβ : ∀ z : ℂ, β (latticeUniformization L z) = latticeUniformization L (a * z))
    (hrel : ∀ P, β (β P) + cmShift D • P = β P) :
    ∀ z ∈ L.lattice, cmComplexEmbedding D QuadraticAlgebra.omega * z ∈ L.lattice := by
  let ω := cmComplexEmbedding D QuadraticAlgebra.omega
  have ha := multiplier_relation D L β a hβ hrel
  have hω : ω * ω + (cmShift D : ℂ) = ω := cmOmega_relation D
  have hfac : (a - ω) * (a - (1 - ω)) = 0 := by linear_combination ha - hω
  have hstable (z : ℂ) (hz : z ∈ L.lattice) : a * z ∈ L.lattice := by
    apply (latticeUniformization_eq_zero_iff L _).mp
    rw [← hβ, (latticeUniformization_eq_zero_iff L z).mpr hz, map_zero]
  intro z hz
  rcases mul_eq_zero.mp hfac with he | he
  · change ω * z ∈ L.lattice
    rw [← sub_eq_zero.mp he]
    exact hstable z hz
  · have h := sub_mem hz (hstable z hz)
    rw [sub_eq_zero.mp he] at h
    convert h using 1; ring

private noncomputable def rationalVariableChangeAddEquiv (W V : WeierstrassCurve ℂ)
    (ι : V.toAffine.Point →+ W.toAffine.Point) (ι' : W.toAffine.Point →+ V.toAffine.Point)
    (h₁ : ι'.comp ι = AddMonoidHom.id _) (h₂ : ι.comp ι' = AddMonoidHom.id _) :
    V.toAffine.Point ≃+ W.toAffine.Point where
  toFun := ι
  invFun := ι'
  left_inv P := DFunLike.congr_fun h₁ P
  right_inv P := DFunLike.congr_fun h₂ P
  map_add' := ι.map_add

/-- Every automorphism of the complex field sends an ideal-class singular modulus to
another ideal-class singular modulus of the same maximal order. -/
theorem exists_cmClassJ_eq_apply_ringEquiv (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (σ : ℂ ≃+* ℂ) (A : ClassGroup (𝓞 (CMField D))) :
    ∃ B : ClassGroup (𝓞 (CMField D)), cmClassJ D B = σ (cmClassJ D A) := by
  classical
  obtain ⟨I₀, rfl⟩ := ClassGroup.mk0_surjective A
  let I := FractionalIdeal.mk0 (CMField D) I₀
  rw [← ClassGroup.mk_mk0 (CMField D) I₀, cmClassJ_mk]
  obtain ⟨L, hG, hL⟩ := exists_cmPeriodPair D I
  have hLj : L.jLattice = cmLatticeJ D I := by
    simp only [PeriodPair.jLattice, PeriodPair.g₂, PeriodPair.g₃, cmLatticeJ, hG]
  let W := L.weierstrassCurve
  let V := W.map σ.toRingHom
  let : W.IsElliptic := periodPair_isElliptic L
  let : V.IsElliptic := by dsimp only [V]; infer_instance
  obtain ⟨α, hα, hαmul⟩ := L.exists_mem_rationalHomSet_forall_apply_toPoint_eq_toPoint_mul L
    L.discriminant_ne_zero L.discriminant_ne_zero (cmComplexEmbedding D QuadraticAlgebra.omega)
    (cmLattice_omega_stable D hD hsq I L hL)
  have hαrel := uniformizedEnd_relation D L α hαmul
  let e := affinePointRingEquiv σ W
  let α' := e.toAddMonoidHom.comp (α.comp e.symm.toAddMonoidHom)
  have hα' : α' ∈ rationalHomSet ℂ V V := rationalHomSet_conj_ringEquiv σ W W α hα
  have hα'rel := end_relation_conj D e α hαrel
  obtain ⟨M, C, hC⟩ := PeriodPair.exists_variableChange_smul_weierstrassCurve_eq V
  obtain ⟨ι, hι, ι', hι', _, h₁, h₂⟩ :=
    WeierstrassCurve.exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq M.weierstrassCurve C hC
  let β := ι.comp (α'.comp ι')
  have hβ : β ∈ rationalHomSet ℂ M.weierstrassCurve M.weierstrassCurve :=
    WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _
      (WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ hι' hα') hι
  let ec := rationalVariableChangeAddEquiv M.weierstrassCurve V ι ι' h₁ h₂
  have hβrel : ∀ P, β (β P) + cmShift D • P = β P := end_relation_conj D ec α' hα'rel
  obtain ⟨a, ha⟩ := M.exists_forall_apply_toPoint_eq_toPoint_mul_of_mem_rationalHomSet M
    M.discriminant_ne_zero M.discriminant_ne_zero hβ
  have hstable := cmOmega_stable_of_multiplier D M β a ha hβrel
  have hMω₂ : M.ω₂ ≠ 0 := by simpa using M.basis.ne_zero (1 : Fin 2)
  obtain ⟨J, hJ⟩ := exists_cmFractionalIdeal_of_stable D hD hsq M.ω₁ M.ω₂ hMω₂ hstable
  have hMj := periodPair_jLattice_eq_cmLatticeJ D J M (Units.mk0 M.ω₂ hMω₂) hJ
  let : M.weierstrassCurve.IsElliptic := periodPair_isElliptic M
  refine ⟨ClassGroup.mk (CMField D) J, ?_⟩
  rw [cmClassJ_mk, ← hMj, ← periodPair_j M]
  calc
    M.weierstrassCurve.j = (C • M.weierstrassCurve).j :=
      (variableChange_j M.weierstrassCurve C).symm
    _ = V.j := by simp_rw [j_eq, hC]
    _ = σ (cmLatticeJ D I) := by
      change (W.map σ.toRingHom).j = _
      rw [map_j, show W.j = L.jLattice from periodPair_j L, hLj]
      rfl

end NewmanParity
