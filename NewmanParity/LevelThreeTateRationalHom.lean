import NewmanParity.LevelThreeTatePointHom
import Definitions.Def_WeierstrassCurve_RationalEnd

/-!
# Rational representation of the additive Tate point map

The denominators can be taken to be `x²` and `x³`; thus the affine
representation is valid away from the single exceptional abscissa `0`.
-/

open Polynomial WeierstrassCurve
open scoped Polynomial.Bivariate

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F] [IsAlgClosed F]
variable {b : F} [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]

omit [CharP F 2] [DecidableEq F] [IsAlgClosed F] in
private theorem evalEvalBC_self (p : F[X][Y]) (x y : F) :
    evalEvalBC F p x y = p.evalEval x y := by
  simp only [evalEvalBC, Algebra.algebraMap_self, Polynomial.mapRingHom_id, Polynomial.map_id]

/-- The exact additive Tate map is represented by affine rational functions
with exceptional set `{0}` for the abscissa. -/
theorem levelThreeTateQuotientHom_isRationallyRepresented (hb : b ≠ 0) (h₁ : b + 1 ≠ 0) :
    IsRationallyRepresented F (levelThreeTateCurve b) (levelThreeTateTarget b)
      (levelThreeTateQuotientHom (b := b) hb h₁) := by
  let x₀ : F[X][Y] := C X
  let b₀ : F[X][Y] := C (C b)
  refine ⟨x₀ ^ 3 + b₀ * x₀ + b₀ ^ 2, x₀ ^ 2,
    (x₀ ^ 3 + b₀ * x₀) * Y + b₀ * x₀ ^ 2 + b₀ ^ 3, x₀ ^ 3, {0},
    Set.finite_singleton 0, fun x y h hx ↦ ?_⟩
  have hx₀ : x ≠ 0 := fun he ↦ hx (Set.mem_singleton_iff.mpr he)
  simp only [evalEvalBC_self, evalEval_add, evalEval_mul, evalEval_pow, evalEval_C,
    eval_X, eval_C, evalEval_X, x₀, b₀]
  refine ⟨pow_ne_zero _ hx₀, pow_ne_zero _ hx₀, ?_⟩
  have hX : (x ^ 3 + b * x + b ^ 2) / x ^ 2 = levelThreeTateQuotientX b x := by
    rw [levelThreeTateQuotientX_def]
    field_simp
  have hY : ((x ^ 3 + b * x) * y + b * x ^ 2 + b ^ 3) / x ^ 3 =
      levelThreeTateQuotientY b x y := by
    rw [levelThreeTateQuotientY_def]
    field_simp
  have hsrc : (levelThreeTateCurve b).toAffine.Nonsingular x y := h
  have htgt : (levelThreeTateTarget b).toAffine.Nonsingular
      ((x ^ 3 + b * x + b ^ 2) / x ^ 2) (((x ^ 3 + b * x) * y + b * x ^ 2 + b ^ 3) / x ^ 3) :=
    hX.symm ▸ hY.symm ▸ levelThreeTateQuotient_nonsingular (b := b) x y hx₀ hsrc
  refine ⟨htgt, ?_⟩
  change levelThreeTateQuotientHom (b := b) hb h₁ (.some x y hsrc) = .some _ _ htgt
  rw [levelThreeTateQuotientHom_apply, levelThreeTateQuotientMap_some hsrc hx₀,
    Affine.Point.some.injEq]
  exact ⟨hX.symm, hY.symm⟩

/-- The explicit additive Tate map lies in the rational homomorphism set. -/
theorem levelThreeTateQuotientHom_mem_rationalHomSet (hb : b ≠ 0) (h₁ : b + 1 ≠ 0) :
    levelThreeTateQuotientHom (b := b) hb h₁ ∈
      rationalHomSet F (levelThreeTateCurve b) (levelThreeTateTarget b) :=
  Or.inr (levelThreeTateQuotientHom_isRationallyRepresented hb h₁)

end NewmanParity
