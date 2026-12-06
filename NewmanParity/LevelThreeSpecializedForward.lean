import NewmanParity.LevelThreeDualReduction
import NewmanParity.LevelThreeTatePointHom
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar

/-!
# Specialization of the actual analytic forward map

The integral affine formulas reduce to the characteristic-two Tate formulas
whenever the reduced abscissa is nonzero. The group law then determines the
map on the marked kernel as well.
-/

open IsLocalRing Polynomial WeierstrassCurve

namespace NewmanParity

section CurveEquality

variable {F : Type*} [Field F] [DecidableEq F]

/-- The identity in affine coordinates for literally equal Weierstrass equations. -/
def levelThreeCurveEqPointAddEquiv {W V : WeierstrassCurve F} (h : W = V) :
    W.toAffine.Point ≃+ V.toAffine.Point := by
  subst V
  exact AddEquiv.refl _

/-- The point transported by an equality of equations has unchanged coordinates. -/
theorem levelThreeCurveEqPointAddEquiv_some {W V : WeierstrassCurve F} (h : W = V)
    {x y : F} (hW : W.toAffine.Nonsingular x y) (hV : V.toAffine.Nonsingular x y) :
    levelThreeCurveEqPointAddEquiv h (.some x y hW) = .some x y hV := by
  subst V
  rfl

end CurveEquality

section ReduceTate

variable {F : Type*} [Field F] [IsAlgClosed F] [DecidableEq F] (A : ValuationSubring F)
variable [DecidableEq (ResidueField A)] [CharP (ResidueField A) 2]

omit [IsAlgClosed F] [DecidableEq F] [DecidableEq (ResidueField A)] in
private theorem levelThree_integralCoordinates_residue (b x y : A) (hx : residue A x ≠ 0) :
    ∃ X Y : A,
      (X : F) = levelThreeTateQuotientX (b : F) (x : F) ∧
      (Y : F) = levelThreeIntegralTateQuotientY (b : F) (x : F) (y : F) ∧
      residue A X = levelThreeTateQuotientX (residue A b) (residue A x) ∧
      residue A Y = levelThreeTateQuotientY (residue A b) (residue A x) (residue A y) := by
  obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit x).mp hx
  let t : A := ↑u⁻¹
  have hmul : t * x = 1 := by rw [← hu]; exact u.inv_mul
  have htF : A.subtype t = (A.subtype x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, hmul, map_one])
  have htR : residue A t = (residue A x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, hmul, map_one])
  let X := x + b * t + b ^ 2 * t ^ 2
  let Y := (1 - b * t ^ 2 - 2 * b ^ 2 * t ^ 3) * y - b * t - 2 * b ^ 2 * t ^ 2 - b ^ 3 * t ^ 3
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · change A.subtype X = levelThreeTateQuotientX (A.subtype b) (A.subtype x)
    simp only [X, levelThreeTateQuotientX, map_mul, map_add, map_pow, div_eq_mul_inv, htF, inv_pow]
  · change A.subtype Y = levelThreeIntegralTateQuotientY (A.subtype b) (A.subtype x) (A.subtype y)
    simp only [Y, levelThreeIntegralTateQuotientY, map_sub, map_mul, map_pow, map_one,
      map_ofNat, div_eq_mul_inv, htF, inv_pow]
  · simp only [X, levelThreeTateQuotientX, map_mul, map_add, map_pow, div_eq_mul_inv, htR, inv_pow]
  · simp only [Y, levelThreeTateQuotientY, map_sub, map_mul, map_pow, map_one,
      map_ofNat, div_eq_mul_inv, inv_pow, htR]
    ring_nf <;> reduce_mod_char! <;> ring

omit [IsAlgClosed F] [DecidableEq F] [DecidableEq (ResidueField A)] in
private theorem exists_tate_nonsingular_with_x_one [IsAlgClosed (ResidueField A)]
    {b : ResidueField A} (hb : b ≠ 0) (h₁ : b + 1 ≠ 0) :
    ∃ y, (levelThreeTateCurve b).toAffine.Nonsingular 1 y := by
  let _ := levelThreeTateCurve_isElliptic hb h₁
  let f : (ResidueField A)[X] := X ^ 2 + C (1 + b) * X + 1
  have hdeg : f.degree = 2 := by
    dsimp only [f]
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  refine ⟨y, Affine.equation_iff_nonsingular.mp ((levelThreeTateCurve_equation b 1 y).mpr ?_)⟩
  simpa only [IsRoot.def, f, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one,
    one_pow] using hy

/-- The exact characteristic-two point map, transported to the special fibres
of the two integral Tate equations. -/
noncomputable def levelThreeIntegralTateSpecialFiberHom (b : A)
    (hb : residue A b ≠ 0) (h₁ : residue A b + 1 ≠ 0) :
    ((levelThreeIntegralTateSource b).map (residue A)).toAffine.Point →+
      ((levelThreeIntegralTateTarget b).map (residue A)).toAffine.Point :=
  let _ := A.isAlgClosed_residueField
  let _ := levelThreeTateCurve_isElliptic hb h₁
  let _ := levelThreeTateTarget_isElliptic hb h₁
  let e := levelThreeCurveEqPointAddEquiv (map_levelThreeIntegralTateSource A b)
  let f := levelThreeCurveEqPointAddEquiv (map_levelThreeIntegralTateTarget A b)
  f.symm.toAddMonoidHom.comp ((levelThreeTateQuotientHom hb h₁).comp e.toAddMonoidHom)

/-- A specialization of a point map with the integral Vélu formulas at every
nonzero abscissa is literally the Tate quotient, not just a map with the same
kernel. The conclusion is equality of additive maps on all geometric points. -/
theorem levelThree_specialized_forward_eq_TateQuotient (b : A)
    (hb : residue A b ≠ 0) (h₁ : residue A b + 1 ≠ 0)
    {hS : ((levelThreeIntegralTateSource b).map (residue A)).Δ ≠ 0}
    {hT : ((levelThreeIntegralTateTarget b).map (residue A)).Δ ≠ 0}
    (φ : ((levelThreeIntegralTateSource b).map A.subtype).toAffine.Point →+
      ((levelThreeIntegralTateTarget b).map A.subtype).toAffine.Point)
    (f : ((levelThreeIntegralTateSource b).map (residue A)).toAffine.Point →+
      ((levelThreeIntegralTateTarget b).map (residue A)).toAffine.Point)
    (hφ : ∀ {x y : F}
      (h : ((levelThreeIntegralTateSource b).map A.subtype).toAffine.Nonsingular x y),
      x ≠ 0 → ∃ hQ, φ (.some x y h) = .some (levelThreeTateQuotientX (b : F) x)
        (levelThreeIntegralTateQuotientY (b : F) x y) hQ)
    (hf : ∀ P, reduceHom hT (φ P) = f (reduceHom hS P)) :
    f = levelThreeIntegralTateSpecialFiberHom A b hb h₁ := by
  let S := levelThreeIntegralTateSource b
  let T := levelThreeIntegralTateTarget b
  let eS := levelThreeCurveEqPointAddEquiv (map_levelThreeIntegralTateSource A b)
  let eT := levelThreeCurveEqPointAddEquiv (map_levelThreeIntegralTateTarget A b)
  let _ := levelThreeTateCurve_isElliptic hb h₁
  let _ := levelThreeTateTarget_isElliptic hb h₁
  let _ := A.isAlgClosed_residueField
  let q := levelThreeTateQuotientHom hb h₁
  let g := eT.toAddMonoidHom.comp (f.comp eS.symm.toAddMonoidHom)
  have hgen (P : (S.map A.subtype).toAffine.Point) :
      eT (reduceHom hT (φ P)) = g (eS (reduceHom hS P)) := by
    rw [hf]
    change _ = eT (f (eS.symm (eS (reduceHom hS P))))
    rw [eS.symm_apply_apply]
  have hoff (Q : (levelThreeTateCurve (residue A b)).toAffine.Point) (hQ : q Q ≠ 0) :
      g Q = q Q := by
    obtain ⟨P, hP⟩ := reduceHom_surjective_of_isAlgClosed S hS (eS.symm Q)
    have hP' : eS (reduceHom hS P) = Q := by rw [hP, eS.apply_symm_apply]
    rw [← hP'] at hQ
    rw [← hP', ← hgen]
    cases P with
    | zero =>
      change q (eS (reduceHom hS 0)) ≠ 0 at hQ
      exact (hQ (by rw [map_zero, map_zero, map_zero])).elim
    | some x y h =>
      by_cases hx : x ∈ A
      · let x₀ : A := ⟨x, hx⟩
        let y₀ : A := ⟨y, Affine.Y_mem_of_X_mem S h.1 hx⟩
        have hred : eS (reduceHom hS (.some x y h)) =
            .some (residue A x₀) (residue A y₀)
              ((map_levelThreeIntegralTateSource A b) ▸ Affine.nonsingular_residue S hS h.1) := by
          change eS (reducePoint hS (.some x y h)) = _
          rw [reducePoint_some_of_mem hS h hx]
          exact levelThreeCurveEqPointAddEquiv_some _ _ _
        rw [hred] at hQ ⊢
        have hxu : residue A x₀ ≠ 0 := fun he ↦ hQ
          ((levelThreeTateQuotientHom_apply hb h₁ _).trans
            ((levelThreeTateQuotientMap_some_eq_zero_iff _).mpr he))
        have hxn : x ≠ 0 := fun he ↦ hxu (show residue A x₀ = 0 by
          rw [show x₀ = 0 from Subtype.ext he, map_zero])
        obtain ⟨hxy, hF⟩ := hφ h hxn
        obtain ⟨X, Y, hxF, hyF, hxR, hyR⟩ := levelThree_integralCoordinates_residue A b x₀ y₀ hxu
        change (X : F) = levelThreeTateQuotientX (b : F) x at hxF
        change (Y : F) = levelThreeIntegralTateQuotientY (b : F) x y at hyF
        have hxy' : (T.map A.subtype).toAffine.Nonsingular (X : F) (Y : F) := by
          rw [hxF, hyF]
          exact hxy
        have hF' : φ (.some x y h) = .some (X : F) (Y : F) hxy' := by
          rw [hF]
          rw [Affine.Point.some.injEq]
          exact ⟨hxF.symm, hyF.symm⟩
        rw [hF']
        change eT (reducePoint hT (.some (X : F) (Y : F) hxy')) = _
        rw [reducePoint_some_of_mem hT hxy' X.property]
        rw [levelThreeCurveEqPointAddEquiv_some _ _
          ((map_levelThreeIntegralTateTarget A b) ▸ Affine.nonsingular_residue T hT hxy'.1)]
        rw [levelThreeTateQuotientHom_apply hb h₁, levelThreeTateQuotientMap_some _ hxu,
          Affine.Point.some.injEq]
        exact ⟨hxR, hyR⟩
      · have he : reduceHom hS (.some x y h) = 0 := reducePoint_some_of_notMem hS h hx
        exact (hQ (by rw [he, map_zero, map_zero])).elim
  have he (P : (levelThreeTateCurve (residue A b)).toAffine.Point) : g P = q P := by
    by_cases hP : q P = 0
    · obtain ⟨y, hy⟩ := exists_tate_nonsingular_with_x_one A hb h₁
      let R : (levelThreeTateCurve (residue A b)).toAffine.Point := .some 1 y hy
      have hR : q R ≠ 0 := fun h ↦
        one_ne_zero ((levelThreeTateQuotientMap_some_eq_zero_iff hy).mp h)
      have hPR : q (P + R) ≠ 0 := by rwa [map_add, hP, zero_add]
      apply add_right_cancel (b := q R)
      rw [← hoff R hR, ← map_add, hoff _ hPR, map_add, hoff R hR]
    · exact hoff P hP
  ext P
  apply eT.injective
  have h := he (eS P)
  change eT (f (eS.symm (eS P))) = _ at h
  rw [eS.symm_apply_apply] at h
  change eT (f P) = eT (eT.symm (q (eS P)))
  exact h.trans (eT.apply_symm_apply _).symm

end ReduceTate

end NewmanParity
