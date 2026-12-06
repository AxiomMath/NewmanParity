import NewmanParity.LevelThreeTateNormalization
import NewmanParity.LevelThreeTateRationalHom
import Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Theorems.Thm_WeierstrassCurve_exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq

/-!
# The characteristic-two rational quotient map for an ordinary mark

The Tate quotient map transports along a rational change of Weierstrass
coordinates. Its geometric point fibres are exactly the cosets of the given
cyclic subgroup, and its target invariant is computed in Tate coordinates.
-/

open WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F]

omit [CharP F 2] in
private theorem equivOfVariableChangeEq_apply_origin (W V : WeierstrassCurve F)
    (C : VariableChange F) (he : C • W = V) {r y : F} (hr : C.r = r) (hy : C.t = y)
    (h₀ : V.toAffine.Nonsingular 0 0) (h : W.toAffine.Nonsingular r y) :
    Affine.Point.equivOfVariableChangeEq he (.some 0 0 h₀) = .some r y h := by
  subst V
  change Affine.Point.some (Affine.vcX C 0) (Affine.vcY C 0 0) _ = _
  simp only [Affine.vcX, Affine.vcY, mul_zero, zero_add, hr, hy]

/-- A generator of order three on an ordinary curve is carried to the Tate mark
by a rational coordinate change on the actual point groups. -/
theorem exists_levelThreeMarkedTatePointEquiv (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {r y : F} (h : W.toAffine.Nonsingular r y)
    (hP : addOrderOf (Affine.Point.some r y h) = 3) :
    ∃ (b : F) (hb : b ≠ 0) (h₁ : b + 1 ≠ 0),
      letI := levelThreeTateCurve_isElliptic hb h₁
      ∃ e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point,
        e (levelThreeTateMark (b := b)) = .some r y h ∧
        e.toAddMonoidHom ∈ rationalHomSet F (levelThreeTateCurve b) W ∧
        e.symm.toAddMonoidHom ∈ rationalHomSet F W (levelThreeTateCurve b) ∧
        levelThreeMarkedCoordinate (levelThreeTateCurve b) 0 = levelThreeMarkedCoordinate W r := by
  obtain ⟨b, C, hr, hy, he, hb, h₁, hcoord⟩ := exists_levelThreeTateNormalization W hj h hP
  let : (levelThreeTateCurve b).IsElliptic := levelThreeTateCurve_isElliptic hb h₁
  obtain ⟨g, hg, g', hg', hchange, hL, hR⟩ :=
    exists_mem_rationalHomSet_apply_eq_equivOfVariableChangeEq W C he
  let e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point := {
    toFun := g
    invFun := g'
    left_inv P := DFunLike.congr_fun hL P
    right_inv P := DFunLike.congr_fun hR P
    map_add' := g.map_add }
  refine ⟨b, hb, h₁, e, ?_, hg, hg', hcoord⟩
  have h₀ : (levelThreeTateCurve b).toAffine.Nonsingular 0 0 := by
    apply Affine.equation_iff_nonsingular.mp
    rw [Affine.equation_iff, levelThreeTateCurve_def]
    simp
  change g (levelThreeTateMark (b := b)) = _
  rw [hchange, levelThreeTateMark_eq_some h₀]
  exact equivOfVariableChangeEq_apply_origin W _ C he hr hy h₀ h

variable [IsAlgClosed F]

/-- On geometric points the rational map associated with an actual ordinary
three-torsion generator is surjective, carries the origin to the origin, and
has precisely the cosets of the marked subgroup as fibres. Its target has
the reduced level-three target invariant. -/
theorem exists_levelThreeMarkedTatePointQuotient (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {r y : F} (h : W.toAffine.Nonsingular r y)
    (hP : addOrderOf (Affine.Point.some r y h) = 3) :
    ∃ (b : F) (hb : b ≠ 0) (h₁ : b + 1 ≠ 0),
      letI := levelThreeTateCurve_isElliptic hb h₁
      letI := levelThreeTateTarget_isElliptic hb h₁
      ∃ e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point,
      e (levelThreeTateMark (b := b)) = .some r y h ∧
      e.toAddMonoidHom ∈ rationalHomSet F (levelThreeTateCurve b) W ∧
      e.symm.toAddMonoidHom ∈ rationalHomSet F W (levelThreeTateCurve b) ∧
      let t := levelThreeMarkedCoordinate W r
      let q := levelThreeTateQuotientMap ∘ e.symm
      Function.Surjective q ∧ q 0 = 0 ∧
      (∀ P Q, q P = q Q ↔ P - Q ∈ AddSubgroup.zmultiples (Affine.Point.some r y h)) ∧
      (levelThreeTateTarget b).j = (t + 1) ^ 4 / t := by
  obtain ⟨b, hb, h₁, e, he, hfwd, hinv, hcoord⟩ := exists_levelThreeMarkedTatePointEquiv W hj h hP
  let : (levelThreeTateCurve b).IsElliptic := levelThreeTateCurve_isElliptic hb h₁
  let : (levelThreeTateTarget b).IsElliptic := levelThreeTateTarget_isElliptic hb h₁
  refine ⟨b, hb, h₁, e, he, hfwd, hinv,
    (surjective_levelThreeTateQuotientMap hb h₁).comp e.symm.surjective, ?_, ?_, ?_⟩
  · change levelThreeTateQuotientMap (e.symm 0) = 0
    rw [map_zero, levelThreeTateQuotientMap_eq_zero_iff]
    exact AddSubgroup.zero_mem _
  · intro P Q
    change levelThreeTateQuotientMap (e.symm P) = levelThreeTateQuotientMap (e.symm Q) ↔ _
    rw [levelThreeTateQuotientMap_eq_iff_sub_mem hb h₁, ← map_sub,
      AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_zmultiples_iff]
    apply exists_congr
    intro n
    rw [← e.injective.eq_iff, map_zsmul, e.apply_symm_apply, he]
  · simpa only [hcoord] using levelThreeTateTarget_j_eq hb h₁

/-- An ordinary geometric order-three mark therefore admits a point quotient
with its prescribed coset fibres and target `j`-invariant. -/
theorem exists_levelThreeMarkedPointQuotient (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {r y : F} (h : W.toAffine.Nonsingular r y)
    (hP : addOrderOf (Affine.Point.some r y h) = 3) :
    ∃ (V : WeierstrassCurve F) (_ : V.IsElliptic) (q : W.toAffine.Point → V.toAffine.Point),
      let t := levelThreeMarkedCoordinate W r
      Function.Surjective q ∧ q 0 = 0 ∧
      (∀ P Q, q P = q Q ↔ P - Q ∈ AddSubgroup.zmultiples (Affine.Point.some r y h)) ∧
      V.j = (t + 1) ^ 4 / t := by
  obtain ⟨b, hb, h₁, e, _, _, _, hq, hq₀, hcosets, htarget⟩ :=
    exists_levelThreeMarkedTatePointQuotient W hj h hP
  let : (levelThreeTateCurve b).IsElliptic := levelThreeTateCurve_isElliptic hb h₁
  let : (levelThreeTateTarget b).IsElliptic := levelThreeTateTarget_isElliptic hb h₁
  exact ⟨levelThreeTateTarget b, ‹_›, levelThreeTateQuotientMap ∘ e.symm, hq, hq₀, hcosets, htarget⟩

/-- Every ordinary three-torsion mark admits a surjective rational additive
map of geometric point groups with exactly the marked kernel. The map is the
Tate map composed with an actual rational change of variables, and the target
`j` is the reduced level-three target invariant. -/
theorem exists_levelThreeMarkedRationalIsogeny (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {r y : F} (h : W.toAffine.Nonsingular r y)
    (hP : addOrderOf (Affine.Point.some r y h) = 3) :
    ∃ (b : F) (hb : b ≠ 0) (h₁ : b + 1 ≠ 0),
      letI := levelThreeTateCurve_isElliptic hb h₁
      letI := levelThreeTateTarget_isElliptic hb h₁
      ∃ e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point,
      e (levelThreeTateMark (b := b)) = .some r y h ∧
      let t := levelThreeMarkedCoordinate W r
      let q := (levelThreeTateQuotientHom (b := b) hb h₁).comp e.symm.toAddMonoidHom
      q ∈ rationalHomSet F W (levelThreeTateTarget b) ∧
      Function.Surjective q ∧
      q.ker = AddSubgroup.zmultiples (Affine.Point.some r y h) ∧
      (levelThreeTateTarget b).j = (t + 1) ^ 4 / t := by
  obtain ⟨b, hb, h₁, e, he, _, hinv, hsurj, hzero, hcosets, htarget⟩ :=
    exists_levelThreeMarkedTatePointQuotient W hj h hP
  let : (levelThreeTateCurve b).IsElliptic := levelThreeTateCurve_isElliptic hb h₁
  let : (levelThreeTateTarget b).IsElliptic := levelThreeTateTarget_isElliptic hb h₁
  let q := (levelThreeTateQuotientHom (b := b) hb h₁).comp e.symm.toAddMonoidHom
  have happly (P : W.toAffine.Point) : q P = levelThreeTateQuotientMap (e.symm P) :=
    levelThreeTateQuotientHom_apply hb h₁ (e.symm P)
  have hrat : q ∈ rationalHomSet F W (levelThreeTateTarget b) :=
    comp_mem_rationalHomSet F W (levelThreeTateCurve b) (levelThreeTateTarget b)
      hinv (levelThreeTateQuotientHom_mem_rationalHomSet (b := b) hb h₁)
  refine ⟨b, hb, h₁, e, he, hrat, ?_, ?_, htarget⟩
  · intro P
    obtain ⟨Q, hQ⟩ := hsurj P
    exact ⟨Q, (happly Q).trans hQ⟩
  · ext P
    change q P = 0 ↔ _
    rw [happly P]
    change (levelThreeTateQuotientMap ∘ e.symm) P = 0 ↔ _
    rw [← hzero, hcosets, sub_zero]

end NewmanParity
