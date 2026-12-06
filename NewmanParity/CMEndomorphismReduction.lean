import NewmanParity.CMGaloisKernels
import NewmanParity.CMGoodReductionModel
import NewmanParity.CMOrdinary
import Theorems.Thm_PeriodPair_jLattice_ofTau
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom

/-!
# Reduction of the complex CM generator at two

The rational endomorphism given by multiplication by `ω` on a CM lattice
is conjugated to the model `y² + axy + y = x³`, then reduced at the common
valuation. The specialization theorem for rational point maps is independent
of the level-three quotient. Surjectivity of reduction transfers the
quadratic order equation to all geometric points of the residue curve.
-/

open IsLocalRing WeierstrassCurve
open scoped PeriodPair

namespace NewmanParity

/-- The residue field of the fixed valuation on the algebraically closed complex
field is already algebraically closed. -/
theorem complexTwoResidue_isAlgClosed : IsAlgClosed ComplexTwoResidue :=
  complexTwoValuationSubring.isAlgClosed_residueField

open scoped Classical in
/-- The actual analytic CM generator specializes to a rational point endomorphism
satisfying the same quadratic relation on the good model with the prescribed
CM residue. The equivalence is a rational change of Weierstrass variables on
complex points, in both directions. -/
theorem PositiveCMForm.exists_reduced_omega_rationalHomSet {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let L := PeriodPair.ofTau (Q.point hd)
    let A := complexTwoValuationSubring
    ∃ a : integralClosure ℤ ℂ,
      let W := twoReductionModel (complexIntegralToValuationSubring A a)
      let V := W.map A.subtype
      let R := W.map (residue A)
      ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic),
        R.j = cmClassJResidue hD hsq (Q.idealClass hd hD hsq) ∧
        ∃ (γ : VariableChange ℂ) (hγ : γ • L.weierstrassCurve = V)
          (α : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
          (e : L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point)
          (β : R.toAffine.Point →+ R.toAffine.Point),
          (∀ P, e P = (Affine.Point.equivOfVariableChangeEq hγ).symm P) ∧
          α ∈ rationalHomSet ℂ L.weierstrassCurve L.weierstrassCurve ∧
          (∀ w, α (cmUniformization L w) =
            cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w)) ∧
          e.toAddMonoidHom ∈ rationalHomSet ℂ L.weierstrassCurve V ∧
          e.symm.toAddMonoidHom ∈ rationalHomSet ℂ V L.weierstrassCurve ∧
          β ∈ rationalHomSet ComplexTwoResidue R R ∧
          (∀ P, reduceHom hΔ (e (α P)) = β (reduceHom hΔ (e P))) ∧
          Function.Surjective (reduceHom hΔ) ∧
          (∀ P, β (β P) + cmShift D • P = β P) := by
  classical
  let L := PeriodPair.ofTau (Q.point hd)
  let A := complexTwoValuationSubring
  let S := integralClosure ℤ ℂ
  let C := Q.idealClass hd hD hsq
  let J : S := ⟨cmClassJ D C, cmClassJ_isIntegral D hD hsq C⟩
  obtain ⟨a₀, ha₀, hW₀, hj₀⟩ := exists_twoReductionModel_of_isIntegral (J : ℂ) J.property
  let a : S := ⟨a₀, ha₀⟩
  let ι : S →+* A := complexIntegralToValuationSubring A
  let W := twoReductionModel (ι a)
  let V := W.map A.subtype
  let R := W.map (residue A)
  have hV : V = twoReductionModel a₀ := by ext <;> simp [V, W, twoReductionModel, ι]; rfl
  let hVi : V.IsElliptic := hV ▸ hW₀
  have hjV : V.j = (J : ℂ) := by simpa only [j_eq, hV] using hj₀
  have hW : W.c₄ ^ 3 = ι J * W.Δ := by
    apply A.subtype_injective
    change A.subtype (W.c₄ ^ 3) = A.subtype (ι J * W.Δ)
    rw [map_mul, map_pow, ← map_c₄, ← map_Δ]
    change V.c₄ ^ 3 = (J : ℂ) * V.Δ
    rw [← hjV, j_eq, mul_comm V.Δ⁻¹, mul_assoc,
      inv_mul_cancel₀ (isUnit_iff_ne_zero.mp V.isUnit_Δ), mul_one]
  let hRi : R.IsElliptic := twoReductionModel_map_elliptic (residue A) (ι a) (ι J) hW
  have hΔ : R.Δ ≠ 0 := isUnit_iff_ne_zero.mp R.isUnit_Δ
  have hR : R.j = cmClassJResidue hD hsq C := by
    change R.j = residue A (ι J)
    have hh := congrArg (residue A) hW
    rw [map_mul, map_pow, ← map_c₄, ← map_Δ] at hh
    change R.c₄ ^ 3 = residue A (ι J) * R.Δ at hh
    rw [j_eq, ← div_eq_inv_mul, div_eq_iff hΔ, hh]
  let hLi : L.weierstrassCurve.IsElliptic := periodPair_isElliptic L
  have hjL : L.weierstrassCurve.j = V.j := by
    rw [periodPair_j, hjV]
    exact (PeriodPair.jLattice_ofTau _).trans (Q.cmClassJ_idealClass hd hD hsq).symm
  obtain ⟨γ, hγ⟩ := exists_variableChange_of_j_eq L.weierstrassCurve V hjL
  obtain ⟨g, hg, f, hf, hg', hgf, hfg⟩ :=
    exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq L.weierstrassCurve γ hγ
  let e : L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point := {
    toFun := f
    invFun := g
    left_inv P := DFunLike.congr_fun hfg P
    right_inv P := DFunLike.congr_fun hgf P
    map_add' := f.map_add }
  have he (P : L.weierstrassCurve.toAffine.Point) :
      e P = (Affine.Point.equivOfVariableChangeEq hγ).symm P := by
    apply (Affine.Point.equivOfVariableChangeEq hγ).injective
    rw [Equiv.apply_symm_apply, ← hg']
    exact e.left_inv P
  obtain ⟨α, hα, haα⟩ := Q.exists_omega_rationalHomSet hd hD hsq
  change L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point at α
  let μ := transportPointHom e e α
  have hμ : μ ∈ rationalHomSet ℂ V V :=
    comp_mem_rationalHomSet ℂ _ _ _ (comp_mem_rationalHomSet ℂ _ _ _ hg hα) hf
  obtain ⟨β, hβ, hcomm, _⟩ :=
    exists_mem_rationalHomSet_reduceHom_comp_eq_comp_reduceHom W W hΔ hΔ hμ
  change R.toAffine.Point →+ R.toAffine.Point at β
  have hb (P : V.toAffine.Point) : reduceHom hΔ (μ P) = β (reduceHom hΔ P) :=
    DFunLike.congr_fun hcomm P
  have hsurj : Function.Surjective (reduceHom hΔ) :=
    reduceHom_surjective_of_isAlgClosed W hΔ
  refine ⟨a, hΔ, hRi, hR, γ, hγ, α, e, β, he, hα, haα, hf, hg, hβ, ?_, hsurj, ?_⟩
  · intro P
    change L.weierstrassCurve.toAffine.Point at P
    change reduceHom hΔ (e (α P)) = β (reduceHom hΔ (e P))
    have h := hb (e P)
    change reduceHom hΔ (transportPointHom e e α (e P)) = β (reduceHom hΔ (e P)) at h
    rw [transportPointHom_apply_image] at h
    exact h
  · intro P
    obtain ⟨P, rfl⟩ := hsurj P
    have hrel := transportPointHom_apply_relation e α (cmShift D)
      (cmOmegaPointHom_relation D L α haα) P
    change μ (μ P) + cmShift D • P = μ P at hrel
    change β (β (reduceHom hΔ P)) + cmShift D • reduceHom hΔ P = β (reduceHom hΔ P)
    rw [← hb P, ← hb (μ P), ← map_nsmul, ← map_add, hrel]

end NewmanParity
