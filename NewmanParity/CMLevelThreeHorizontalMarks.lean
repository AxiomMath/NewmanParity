import NewmanParity.CMEdgePolynomial
import NewmanParity.CMLevelThreeGeometricReduction

/-!
# The two horizontal geometric marks above each ordinary CM residue

The selected eta residue for a class is one orientation. The reciprocal
of the eta residue from the class translated by the three-prime is the
other. Distinctness and the exact root product give the complete list in
the source fibre, and the geometric equivalence identifies the actual
order-three kernels of their rational point-group isogenies.
-/

open NumberField Polynomial WeierstrassCurve

namespace NewmanParity

private abbrev K := AlgebraicClosure ComplexTwoResidue
private noncomputable abbrev ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)

local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "H" => cmHilbertClassPolynomialModTwo D hD hsq
local notation "J" => (fun A : Cl ↦ algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A))
local notation "p₃" =>
  ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq 3 (by decide) 1)
local notation "θ" => cmHorizontalResidue hd hD hsq

private theorem eval₂_edgePolynomial_cm_root_iff (x : K) :
    (edgePolynomial H).eval₂ ι x = 0 ↔ ∃ A : Cl, x = θ A ∨ x = (θ A)⁻¹ := by
  rw [← eval_map, edgePolynomial_C_D_factorization hd hD hsq, eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero,
    true_and]

private theorem reciprocal_levelThreeSource_eq_target {x : K} (hx : x ≠ 0) :
    (x⁻¹ + 1) ^ 4 / (x⁻¹) ^ 3 = (x + 1) ^ 4 / x := by
  field_simp
  rw [add_comm (1 : K)]

private theorem eval₂_cmClassPolynomial_at_residue (A : Cl) :
    (H).eval₂ ι (J A) = 0 := by
  rw [← eval_map, map_cmHilbertClassPolynomialModTwo_eq_prod hD hsq
    complexTwoAlgClosedResidueMap, eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨A, Finset.mem_univ _, ?_⟩
  simp only [eval_sub, eval_X, eval_C]
  change J A - J A = 0
  exact sub_self _

/-- The two roots of the actual reciprocal gcd in the source fibre of a given
ordinary CM residue are the two orientations at that class. -/
theorem eval₂_edgePolynomial_cm_root_at_source_iff (A : Cl) {x : K}
    (hxJ : (x + 1) ^ 4 / x ^ 3 = J A) :
    (edgePolynomial H).eval₂ ι x = 0 ↔ x = θ A ∨ x = (θ (A * p₃))⁻¹ := by
  have hJ : Function.Injective J :=
    (algebraMap ComplexTwoResidue K).injective.comp (cmClassJResidue_injective hd hD hsq)
  rw [eval₂_edgePolynomial_cm_root_iff hd hD hsq]
  constructor
  · rintro ⟨B, hB | hB⟩
    · left
      have hBA : B = A := hJ ((cmHorizontalResidue_source_target hd hD hsq B).2.1.symm.trans
        (hB ▸ hxJ))
      simpa only [hBA] using hB
    · right
      have hθ := cmHorizontalResidue_source_target hd hD hsq B
      have hBA : B / p₃ = A := hJ (hθ.2.2.symm.trans
        ((reciprocal_levelThreeSource_eq_target hθ.1).symm.trans (hB ▸ hxJ)))
      have hb : B = A * p₃ := div_eq_iff_eq_mul.mp hBA
      simpa only [hb] using hB
  · rintro (hA | hA)
    · exact ⟨A, Or.inl hA⟩
    · exact ⟨A * p₃, Or.inr hA⟩

variable [DecidableEq K]

include hd in
/-- For every elliptic curve with a given reduced classical CM `j`, exactly
two actual order-three subgroups have rational-isogeny target `j` a root
of the reduced Hilbert class polynomial. The target expression in the
subtype is the invariant of the explicit Tate isogeny with that kernel,
as proved in `exists_levelThreeSubgroupQuotient_cm_root_criteria`. -/
theorem card_levelThreeHorizontalSubgroups_cmSource (A : Cl) (W : WeierstrassCurve K)
    [W.IsElliptic] (hj : W.j ≠ 0) (hJA : W.j = J A) :
    Nat.card {S : {S : AddSubgroup W.toAffine.Point // Nat.card S = 3} //
      let t : K := levelThreeSubgroupsEquivSourceFiber W hj S
      (H).eval₂ ι ((t + 1) ^ 4 / t) = 0} = 2 := by
  let e := levelThreeSubgroupsEquivSourceFiber W hj
  let t₀ : {t : K // t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = W.j} :=
    ⟨θ A, (cmHorizontalResidue_source_target hd hD hsq A).1,
      (cmHorizontalResidue_source_target hd hD hsq A).2.1.trans hJA.symm⟩
  let t₁ : {t : K // t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = W.j} :=
    ⟨(θ (A * p₃))⁻¹, inv_ne_zero (cmHorizontalResidue_source_target hd hD hsq (A * p₃)).1,
      (reciprocal_levelThreeSource_eq_target
        (cmHorizontalResidue_source_target hd hD hsq (A * p₃)).1).trans
        ((cmHorizontalResidue_source_target hd hD hsq (A * p₃)).2.2.trans (by
          simpa only [mul_div_cancel_right] using hJA.symm))⟩
  let S₀ := e.symm t₀
  let S₁ := e.symm t₁
  have hS (S : {S : AddSubgroup W.toAffine.Point // Nat.card S = 3}) :
      (H).eval₂ ι (((e S : K) + 1) ^ 4 / (e S : K)) = 0 ↔ S = S₀ ∨ S = S₁ := by
    have hsource : (H).eval₂ ι (((e S : K) + 1) ^ 4 / (e S : K) ^ 3) = 0 := by
      rw [(e S).property.2, hJA]
      exact eval₂_cmClassPolynomial_at_residue hD hsq A
    have hP := eval₂_edgePolynomial_eq_zero_iff_of_ne_zero ι (e S).property.1
      (monic_cmHilbertClassPolynomialModTwo D hD hsq)
    rw [and_iff_left hsource] at hP
    rw [← hP, eval₂_edgePolynomial_cm_root_at_source_iff hd hD hsq A
      ((e S).property.2.trans hJA)]
    change (e S : K) = t₀.val ∨ (e S : K) = t₁.val ↔ _
    rw [← Subtype.ext_iff, ← Subtype.ext_iff, ← e.eq_symm_apply, ← e.eq_symm_apply]
  let R₀ : {S : {S : AddSubgroup W.toAffine.Point // Nat.card S = 3} //
      (H).eval₂ ι (((e S : K) + 1) ^ 4 / (e S : K)) = 0} := ⟨S₀, (hS S₀).mpr (Or.inl rfl)⟩
  let R₁ : {S : {S : AddSubgroup W.toAffine.Point // Nat.card S = 3} //
      (H).eval₂ ι (((e S : K) + 1) ^ 4 / (e S : K)) = 0} := ⟨S₁, (hS S₁).mpr (Or.inr rfl)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨R₀, R₁, ?_, ?_⟩
  · intro he
    have h01 : t₀ = t₁ := e.symm.injective (congrArg Subtype.val he)
    exact cmHorizontalResidue_ne_inv hd hD hsq A (A * p₃) (congrArg Subtype.val h01)
  · ext S
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact iff_of_true
      (((hS S.val).mp S.property).imp Subtype.ext Subtype.ext) (Set.mem_univ S)

end NewmanParity
