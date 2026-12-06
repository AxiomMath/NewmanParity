import NewmanParity.CMPrimeIsogenyModel
import NewmanParity.CMGaloisClosure

/-!
# Conjugation of rational lattice maps and their kernel equations

A complex coefficient automorphism followed by a rational change of variables
conjugates the actual point maps. The point equations cutting out a marked
kernel remain unchanged under this conjugation.
-/

open WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

/-- Transport of a point homomorphism between additively isomorphic point groups. -/
def transportPointHom {A B C E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup E] (e : A ≃+ C) (f : B ≃+ E) (u : A →+ B) : C →+ E :=
  f.toAddMonoidHom.comp (u.comp e.symm.toAddMonoidHom)

/-- Point transport commutes with evaluating a transported map. -/
theorem transportPointHom_apply_image {A B C E : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup E] (e : A ≃+ C) (f : B ≃+ E) (u : A →+ B) (x : A) :
    transportPointHom e f u (e x) = f (u x) := by
  simp [transportPointHom]

/-- A kernel described by the two eigenspace equations is transported with the
same two equations, for both the isogeny and the order endomorphism. -/
theorem transportPointHom_kernel_eq_eigenspace {A B C E : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup E]
    (e : A ≃+ C) (f : B ≃+ E) (φ : A →+ B) (α : A →+ A) (n : ℕ) (m : ℤ)
    (h : ∀ P, φ P = 0 ↔ n • P = 0 ∧ α P = m • P) (P : C) :
    transportPointHom e f φ P = 0 ↔ n • P = 0 ∧ transportPointHom e e α P = m • P := by
  obtain ⟨Q, rfl⟩ := e.surjective P
  rw [transportPointHom_apply_image, transportPointHom_apply_image,
    ← map_nsmul, ← map_zsmul, ← map_zero f, ← map_zero e,
    f.injective.eq_iff, e.injective.eq_iff, e.injective.eq_iff]
  exact h Q

/-- Conjugation by point equivalences also transports the order equation. -/
theorem transportPointHom_apply_relation {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (α : A →+ A) (c : ℕ)
    (h : ∀ P, α (α P) + c • P = α P) (Q : B) :
    let β := transportPointHom e e α
    β (β Q) + c • Q = β Q := by
  dsimp only
  obtain ⟨P, rfl⟩ := e.surjective Q
  rw [transportPointHom_apply_image, transportPointHom_apply_image, ← map_nsmul, ← map_add, h]

/-- Coefficient conjugation of a lattice curve again has a lattice model.
The genuine coefficient map followed by this model's rational variable change
conjugates rational maps on their actual point groups. -/
theorem exists_uniformized_coefficient_isomorphism (σ : ℂ ≃+* ℂ) (L : PeriodPair) :
    ∃ M : PeriodPair,
      ∃ e : (L.weierstrassCurve.map σ.toRingHom).toAffine.Point ≃+
          M.weierstrassCurve.toAffine.Point,
      e.toAddMonoidHom ∈ rationalHomSet ℂ (L.weierstrassCurve.map σ.toRingHom) M.weierstrassCurve ∧
      e.symm.toAddMonoidHom ∈
        rationalHomSet ℂ M.weierstrassCurve (L.weierstrassCurve.map σ.toRingHom) ∧
      M.jLattice = σ L.jLattice := by
  let V := L.weierstrassCurve.map σ.toRingHom
  let : L.weierstrassCurve.IsElliptic := periodPair_isElliptic L
  let : V.IsElliptic := by dsimp only [V]; infer_instance
  obtain ⟨M, γ, hγ⟩ := PeriodPair.exists_variableChange_smul_weierstrassCurve_eq V
  obtain ⟨g, hg, g', hg', _, h₁, h₂⟩ :=
    WeierstrassCurve.exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq
      M.weierstrassCurve γ hγ
  let e : V.toAffine.Point ≃+ M.weierstrassCurve.toAffine.Point := {
    toFun := g
    invFun := g'
    left_inv P := DFunLike.congr_fun h₁ P
    right_inv P := DFunLike.congr_fun h₂ P
    map_add' := g.map_add }
  let : M.weierstrassCurve.IsElliptic := periodPair_isElliptic M
  refine ⟨M, e, hg, hg', ?_⟩
  calc
    M.jLattice = M.weierstrassCurve.j := (periodPair_j M).symm
    _ = (γ • M.weierstrassCurve).j := (variableChange_j M.weierstrassCurve γ).symm
    _ = V.j := by simp_rw [j_eq, hγ]
    _ = σ L.jLattice := by
      change (L.weierstrassCurve.map σ.toRingHom).j = _
      rw [map_j, periodPair_j]
      rfl

/-- Transport a rational map by coefficient isomorphism and rational changes
of variables from the conjugated curves to the chosen lattice equations. -/
theorem transportPointHom_mem_rationalHomSet (σ : ℂ ≃+* ℂ)
    (W V W' V' : WeierstrassCurve ℂ)
    (e : (W.map σ.toRingHom).toAffine.Point ≃+ W'.toAffine.Point)
    (f : (V.map σ.toRingHom).toAffine.Point ≃+ V'.toAffine.Point)
    (he : e.symm.toAddMonoidHom ∈ rationalHomSet ℂ W' (W.map σ.toRingHom))
    (hf : f.toAddMonoidHom ∈ rationalHomSet ℂ (V.map σ.toRingHom) V')
    (φ : W.toAffine.Point →+ V.toAffine.Point) (hφ : φ ∈ rationalHomSet ℂ W V) :
    transportPointHom ((affinePointRingEquiv σ W).trans e) ((affinePointRingEquiv σ V).trans f) φ ∈
      rationalHomSet ℂ W' V' := by
  have hσ := rationalHomSet_conj_ringEquiv σ W V φ hφ
  have h := WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _
    (WeierstrassCurve.comp_mem_rationalHomSet ℂ _ _ _ he hσ) hf
  exact h

/-- The complex order generator satisfies its integral quadratic relation. -/
theorem cmEmbeddedOmega_relation (D : ℕ) :
    let ω := cmComplexEmbedding D QuadraticAlgebra.omega
    ω * ω + (cmShift D : ℂ) = ω := by
  dsimp only
  rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_add, map_mul,
    (cmComplexEmbedding D).commutes, (cmComplexEmbedding D).commutes]
  simp

/-- The rational point map of the maximal-order generator satisfies the
quadratic equation on every curve point. -/
theorem cmOmegaPointHom_relation (D : ℕ) (L : PeriodPair)
    (α : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (hα : ∀ w, α (cmUniformization L w) =
      cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w)) (P : _) :
    α (α P) + cmShift D • P = α P := by
  obtain ⟨w, rfl⟩ := cmUniformization_surjective L P
  rw [hα, hα, ← map_nsmul, ← map_add, nsmul_eq_mul, ← mul_assoc, ← add_mul,
    cmEmbeddedOmega_relation]

/-- Once the transported order action is uniformized again, the scalar is
one of the two genuine complex embeddings of the order generator. -/
theorem cmUniformizedMultiplier_eq_omega_or_one_sub_omega (D : ℕ) (L : PeriodPair)
    (β : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (a : ℂ) (hβ : ∀ w, β (cmUniformization L w) = cmUniformization L (a * w))
    (hrel : ∀ P, β (β P) + cmShift D • P = β P) :
    a = cmComplexEmbedding D QuadraticAlgebra.omega ∨
      a = 1 - cmComplexEmbedding D QuadraticAlgebra.omega := by
  let ω := cmComplexEmbedding D QuadraticAlgebra.omega
  let d := a * a + (cmShift D : ℂ) - a
  have hd (z : ℂ) : d * z ∈ L.lattice := by
    apply (cmUniformization_eq_zero_iff L _).mp
    have h := hrel (cmUniformization L z)
    rw [hβ, hβ, ← map_nsmul, ← map_add, nsmul_eq_mul, ← mul_assoc, ← add_mul] at h
    dsimp only [d]
    rw [sub_mul, map_sub, h, sub_self]
  have hd0 : d = 0 := by
    by_contra hh
    have h₀ := hd ((L.ω₁ / 2) / d)
    rw [mul_comm, div_mul_cancel₀ _ hh] at h₀
    exact L.ω₁_div_two_notMem_lattice h₀
  have ha : a * a + (cmShift D : ℂ) = a := sub_eq_zero.mp hd0
  have hω : ω * ω + (cmShift D : ℂ) = ω := cmEmbeddedOmega_relation D
  have h : (a - ω) * (a - (1 - ω)) = 0 := by linear_combination ha - hω
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

end NewmanParity
