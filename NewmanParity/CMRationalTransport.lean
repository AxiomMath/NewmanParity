
import Definitions.Def_WeierstrassCurve_RationalEnd

/-!
# Transport of rational point maps under field isomorphisms

Conjugation by the point equivalence maps the representing polynomials and the
finite exceptional set by the same field isomorphism.
-/


open scoped Polynomial.Bivariate

namespace NewmanParity

open WeierstrassCurve

/-- The point-group equivalence induced by an isomorphism on the field of coefficients. -/
noncomputable def affinePointRingEquiv {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (σ : F ≃+* E) (W : WeierstrassCurve F) :
    W.toAffine.Point ≃+ (W.map σ.toRingHom).toAffine.Point := by
  let : Algebra F E := σ.toRingHom.toAlgebra
  let f := Algebra.ofId F E
  refine AddEquiv.ofBijective (Affine.Point.map (W' := W) f) ⟨
    Affine.Point.map_injective f, ?_⟩
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨x, rfl⟩ := σ.surjective x
    obtain ⟨y, rfl⟩ := σ.surjective y
    exact ⟨.some x y ((W.toAffine.map_nonsingular σ.injective x y).mp h), rfl⟩

/-- On a nonsingular affine point the coefficient isomorphism acts coordinatewise. -/
theorem affinePointRingEquiv_some {F E : Type*} [Field F] [Field E] [DecidableEq F] [DecidableEq E]
    (σ : F ≃+* E) (W : WeierstrassCurve F) {x y : F}
    (h : W.toAffine.Nonsingular x y) :
    affinePointRingEquiv σ W (.some x y h) =
      .some (σ x) (σ y) ((W.toAffine.map_nonsingular σ.injective x y).mpr h) := by
  unfold affinePointRingEquiv
  rfl

private theorem evalEvalBC_transport {F E : Type*} [Field F] [Field E] (σ : F ≃+* E)
    (p : F[X][Y]) (x y : F) :
    evalEvalBC E (p.map (Polynomial.mapRingHom σ.toRingHom)) (σ x) (σ y) =
      σ (evalEvalBC F p x y) := by
  unfold evalEvalBC
  simp only [Algebra.algebraMap_self, Polynomial.mapRingHom_id, Polynomial.map_id]
  exact Polynomial.map_mapRingHom_evalEval σ.toRingHom p x y

set_option maxHeartbeats 1000000 in
-- Normalization through the implicit self-base-change in rationalHomSet needs extra headroom.
/-- The conjugate of a rational point map under a coefficient isomorphism is rational. -/
theorem rationalHomSet_conj_ringEquiv {F E : Type*} [Field F] [Field E]
    [DecidableEq F] [DecidableEq E] (σ : F ≃+* E) (W V : WeierstrassCurve F)
    (α : W.toAffine.Point →+ V.toAffine.Point) (hα : α ∈ rationalHomSet F W V) :
    (affinePointRingEquiv σ V).toAddMonoidHom.comp
      (α.comp (affinePointRingEquiv σ W).symm.toAddMonoidHom) ∈
      rationalHomSet E (W.map σ.toRingHom) (V.map σ.toRingHom) := by
  rcases hα with hzero | ⟨nX, dX, nY, dY, B, hB, h⟩
  · subst α
    apply Or.inl
    ext x
    change affinePointRingEquiv σ V
      ((0 : W.toAffine.Point →+ V.toAffine.Point) ((affinePointRingEquiv σ W).symm x)) = 0
    simp only [AddMonoidHom.zero_apply, map_zero]
  · let f := Polynomial.map (Polynomial.mapRingHom σ.toRingHom)
    refine Or.inr ⟨f nX, f dX, f nY, f dY, σ '' B, hB.image _, ?_⟩
    intro x' y' hs hb
    obtain ⟨x, rfl⟩ := σ.surjective x'
    obtain ⟨y, rfl⟩ := σ.surjective y'
    change (W.map σ.toRingHom).toAffine.Nonsingular (σ x) (σ y) at hs
    have hs0 : W.toAffine.Nonsingular x y := (W.toAffine.map_nonsingular σ.injective x y).mp hs
    have hb0 : x ∉ B := fun hx ↦ hb ⟨x, hx, rfl⟩
    obtain ⟨hX, hY, h', he⟩ := h x y hs0 hb0
    dsimp only [f]
    simp only [evalEvalBC_transport, ← map_div₀]
    refine ⟨fun hz ↦ hX (σ.injective (hz.trans (map_zero _).symm)),
      fun hz ↦ hY (σ.injective (hz.trans (map_zero _).symm)), ?_⟩
    have hs' := (V.toAffine.map_nonsingular (f := σ.toRingHom) σ.injective _ _).mpr h'
    refine ⟨hs', ?_⟩
    have hw : affinePointRingEquiv σ W (.some x y hs0) = .some (σ x) (σ y) hs :=
      affinePointRingEquiv_some σ W hs0
    change affinePointRingEquiv σ V (α ((affinePointRingEquiv σ W).symm
      (.some (σ x) (σ y) hs))) = .some _ _ hs'
    rw [← hw, AddEquiv.symm_apply_apply]
    have he' : α (.some x y hs0) =
        .some (evalEvalBC F nX x y / evalEvalBC F dX x y)
          (evalEvalBC F nY x y / evalEvalBC F dY x y)
          (show V.toAffine.Nonsingular _ _ from h') := he
    rw [he']
    exact affinePointRingEquiv_some σ V h'

end NewmanParity
