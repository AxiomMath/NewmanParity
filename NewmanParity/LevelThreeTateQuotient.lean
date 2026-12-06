module

public import NewmanParity.LevelThreeOrdinarySubgroups
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# The characteristic-two quotient of a normalized order-three mark

On `y² + xy + by = x³`, the rational point map from the coordinate sums
of the three translates has fibres equal to the cosets of the mark `(0,0)`.
-/

public section

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2]

/-- The normalized characteristic-two Tate form with its order-three point `(0,0)`. -/
def levelThreeTateCurve (b : F) : WeierstrassCurve F := ⟨1, 0, b, 0, 0⟩

omit [CharP F 2] in
/-- The coefficients of the normalized Tate form. -/
theorem levelThreeTateCurve_def (b : F) :
    levelThreeTateCurve b = ⟨1, 0, b, 0, 0⟩ := by
  unfold levelThreeTateCurve
  rfl

/-- The characteristic-two Vélu equation for the normalized Tate mark. -/
def levelThreeTateTarget (b : F) : WeierstrassCurve F := ⟨1, 0, b, b, b + b ^ 2⟩

omit [CharP F 2] in
/-- The coefficients of the normalized quotient equation. -/
theorem levelThreeTateTarget_def (b : F) :
    levelThreeTateTarget b = ⟨1, 0, b, b, b + b ^ 2⟩ := by
  unfold levelThreeTateTarget
  rfl

local macro "ring_char_two" : tactic => `(tactic| (ring_nf <;> reduce_mod_char! <;> ring))

/-- The characteristic-two discriminant of the normalized Tate form. -/
theorem levelThreeTateCurve_delta (b : F) :
    (levelThreeTateCurve b).Δ = b ^ 3 * (b + 1) := by
  rw [Δ_of_char_two, b₈_of_char_two]
  dsimp only [levelThreeTateCurve]
  ring

private theorem levelThreeTateTarget_delta (b : F) :
    (levelThreeTateTarget b).Δ = b * (b + 1) ^ 3 := by
  rw [Δ_of_char_two, b₈_of_char_two]
  dsimp only [levelThreeTateTarget]
  ring_char_two

/-- The normalized Tate model is smooth when `b` is nonzero and is not `1`. -/
theorem levelThreeTateCurve_isElliptic {b : F} (hb : b ≠ 0) (h1 : b + 1 ≠ 0) :
    (levelThreeTateCurve b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [levelThreeTateCurve_delta]
    exact mul_ne_zero (pow_ne_zero _ hb) h1)⟩

/-- The normalized Vélu equation is smooth under the same conditions as the source. -/
theorem levelThreeTateTarget_isElliptic {b : F} (hb : b ≠ 0) (h1 : b + 1 ≠ 0) :
    (levelThreeTateTarget b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [levelThreeTateTarget_delta]
    exact mul_ne_zero hb (pow_ne_zero _ h1))⟩

private theorem levelThreeTateTarget_j (b : F) [(levelThreeTateTarget b).IsElliptic] :
    (levelThreeTateTarget b).j = (b * (b + 1) ^ 3)⁻¹ := by
  rw [j_eq, c₄_of_char_two, levelThreeTateTarget_delta]
  simp [levelThreeTateTarget]

/-- The affine equation of the characteristic-two normalized Tate form. -/
theorem levelThreeTateCurve_equation (b x y : F) :
    (levelThreeTateCurve b).toAffine.Equation x y ↔ y ^ 2 + (x + b) * y + x ^ 3 = 0 := by
  rw [Affine.equation_iff]
  dsimp only [levelThreeTateCurve, toAffine]
  constructor <;> intro h <;> linear_combination (norm := ring_char_two) h

private theorem levelThreeTateTarget_equation (b x y : F) :
    (levelThreeTateTarget b).toAffine.Equation x y ↔
      y ^ 2 + (x + b) * y + x ^ 3 + b * x + b + b ^ 2 = 0 := by
  rw [Affine.equation_iff]
  dsimp only [levelThreeTateTarget, toAffine]
  constructor <;> intro h <;> linear_combination (norm := ring_char_two) h

/-- The first coordinate of the map for the normalized Tate mark. -/
def levelThreeTateQuotientX (b x : F) : F := x + b / x + b ^ 2 / x ^ 2

omit [CharP F 2] in
/-- The first affine coordinate formula in Tate variables. -/
theorem levelThreeTateQuotientX_def (b x : F) :
    levelThreeTateQuotientX b x = x + b / x + b ^ 2 / x ^ 2 := by
  unfold levelThreeTateQuotientX
  rfl

/-- The second coordinate of the map for the normalized Tate mark. -/
def levelThreeTateQuotientY (b x y : F) : F := (1 + b / x ^ 2) * y + b / x + b ^ 3 / x ^ 3

omit [CharP F 2] in
/-- The second affine coordinate formula in Tate variables. -/
theorem levelThreeTateQuotientY_def (b x y : F) :
    levelThreeTateQuotientY b x y = (1 + b / x ^ 2) * y + b / x + b ^ 3 / x ^ 3 := by
  unfold levelThreeTateQuotientY
  rfl

/-- Substitution of the quotient coordinates carries the target equation to a multiple
of the source equation. -/
theorem levelThreeTateQuotient_equation_relation (b x y : F) (hx : x ≠ 0) :
    let X := levelThreeTateQuotientX b x
    let Y := levelThreeTateQuotientY b x y
    Y ^ 2 + (X + b) * Y + X ^ 3 + b * X + b + b ^ 2 =
      (1 + b / x ^ 2) ^ 2 * (y ^ 2 + (x + b) * y + x ^ 3) := by
  dsimp only [levelThreeTateQuotientX, levelThreeTateQuotientY]
  field_simp
  ring_char_two

variable {b : F} [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]

omit [(levelThreeTateCurve b).IsElliptic] in
/-- The rational formulas carry a nonsingular source point off the marked kernel
to a nonsingular point on the target equation. -/
theorem levelThreeTateQuotient_nonsingular (x y : F)
    (hx : x ≠ 0) (h : (levelThreeTateCurve b).toAffine.Nonsingular x y) :
    (levelThreeTateTarget b).toAffine.Nonsingular
      (levelThreeTateQuotientX b x) (levelThreeTateQuotientY b x y) := by
  apply Affine.equation_iff_nonsingular.mp
  rw [levelThreeTateTarget_equation, levelThreeTateQuotient_equation_relation b x y hx,
    (levelThreeTateCurve_equation b x y).mp h.1, mul_zero]

variable [DecidableEq F]

/-- The marked point on the normalized source. -/
def levelThreeTateMark : (levelThreeTateCurve b).toAffine.Point :=
  .some 0 0
    (Affine.equation_iff_nonsingular.mp ((levelThreeTateCurve_equation b 0 0).mpr (by simp)))

omit [DecidableEq F] [(levelThreeTateTarget b).IsElliptic] in
/-- The actual normalized marked point is the affine origin. -/
theorem levelThreeTateMark_eq_some
    (h : (levelThreeTateCurve b).toAffine.Nonsingular 0 0) :
    levelThreeTateMark (b := b) = .some 0 0 h := by
  unfold levelThreeTateMark
  rfl

/-- The rational Tate quotient point map. Its affine formulas are used off the marked kernel. -/
def levelThreeTateQuotientMap :
    (levelThreeTateCurve b).toAffine.Point → (levelThreeTateTarget b).toAffine.Point
  | .zero => .zero
  | .some x y h => if hx : x = 0 then .zero else
      .some (levelThreeTateQuotientX b x) (levelThreeTateQuotientY b x y)
        (levelThreeTateQuotient_nonsingular x y hx h)

omit [(levelThreeTateCurve b).IsElliptic] in
/-- The Tate point map preserves the origin. -/
theorem levelThreeTateQuotientMap_zero :
    levelThreeTateQuotientMap (b := b) 0 = 0 := by
  unfold levelThreeTateQuotientMap
  rfl

omit [(levelThreeTateCurve b).IsElliptic] in
/-- An affine point goes to the origin of the quotient exactly on `x = 0`. -/
theorem levelThreeTateQuotientMap_some_eq_zero_iff {x y : F}
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y) :
    levelThreeTateQuotientMap (.some x y h) = 0 ↔ x = 0 := by
  change ((if hx : x = 0 then _ else _) = 0 ↔ x = 0)
  by_cases hx : x = 0
  · rw [dite_eq_left hx]
    exact iff_of_true rfl hx
  · rw [dite_eq_right hx]
    exact iff_of_false (Affine.Point.some_ne_zero _) hx

omit [(levelThreeTateTarget b).IsElliptic] in
/-- The normalized mark is killed by multiplication by three. -/
theorem three_nsmul_levelThreeTateMark :
    (3 : ℕ) • (levelThreeTateMark (b := b)) = 0 := by
  apply (isRoot_threeDivision_iff_nsmul_eq_zero _).mp
  rw [IsRoot.def]
  simp [Ψ₃, b₈, levelThreeTateCurve]

omit [(levelThreeTateTarget b).IsElliptic] in
/-- The normalized mark has exact order three. -/
theorem addOrderOf_levelThreeTateMark : addOrderOf (levelThreeTateMark (b := b)) = 3 :=
  addOrderOf_eq_prime three_nsmul_levelThreeTateMark (Affine.Point.some_ne_zero _)

private def tateCoords {W : WeierstrassCurve F} : W.toAffine.Point → F × F
  | .zero => (0, 0)
  | .some x y _ => (x, y)

omit [CharP F 2] [DecidableEq F] in
private theorem tateCoords_inj_of_ne_zero {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : tateCoords P = tateCoords Q) : P = Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hp =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some u v hq =>
      change (x, y) = (u, v) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl

omit [(levelThreeTateTarget b).IsElliptic] [DecidableEq F] in
private theorem tateMark_neg_eq : -levelThreeTateMark (b := b) =
    .some 0 b (Affine.equation_iff_nonsingular.mp
      ((levelThreeTateCurve_equation b 0 b).mpr (by ring_char_two))) := by
  unfold levelThreeTateMark
  rw [Affine.Point.neg_some]
  congr 1
  dsimp only [Affine.negY, levelThreeTateCurve, toAffine]
  ring_char_two

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem tateMark_double : levelThreeTateMark (b := b) + levelThreeTateMark (b := b) =
    -levelThreeTateMark (b := b) := by
  rw [← add_eq_zero_iff_eq_neg]
  convert three_nsmul_levelThreeTateMark (b := b) using 1
  abel

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem mem_tate_mark_iff {S : (levelThreeTateCurve b).toAffine.Point} :
    S ∈ AddSubgroup.zmultiples (levelThreeTateMark (b := b)) ↔
      S = 0 ∨ S = levelThreeTateMark ∨ S = -levelThreeTateMark := by
  let P := levelThreeTateMark (b := b)
  change S ∈ AddSubgroup.zmultiples P ↔ S = 0 ∨ S = P ∨ S = -P
  constructor
  · intro h
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
    have h3 : (3 : ℤ) • P = 0 := by exact_mod_cast three_nsmul_levelThreeTateMark (b := b)
    have he : k • P = (k % 3) • P := by
      conv_lhs => rw [← Int.emod_add_ediv_mul k 3]
      rw [add_zsmul, mul_zsmul, h3, smul_zero, add_zero]
    rw [he]
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with hk | hk | hk
    · exact Or.inl (by rw [hk, zero_zsmul])
    · exact Or.inr (Or.inl (by rw [hk, one_zsmul]))
    · exact Or.inr (Or.inr (by rw [hk, two_zsmul, tateMark_double]))
  · rintro (rfl | rfl | rfl)
    · exact (AddSubgroup.zmultiples P).zero_mem
    · exact AddSubgroup.mem_zmultiples P
    · exact (AddSubgroup.zmultiples P).neg_mem (AddSubgroup.mem_zmultiples P)

/-- The inverse image of the identity consists exactly of the actual marked subgroup. -/
theorem levelThreeTateQuotientMap_eq_zero_iff {S : (levelThreeTateCurve b).toAffine.Point} :
    levelThreeTateQuotientMap S = 0 ↔ S ∈ AddSubgroup.zmultiples (levelThreeTateMark (b := b)) := by
  rw [mem_tate_mark_iff]
  cases S with
  | zero =>
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  | some x y h =>
    change (if hx : x = 0 then _ else _) = 0 ↔ _
    rw [tateMark_neg_eq]
    by_cases hx : x = 0
    · subst x
      have he := (levelThreeTateCurve_equation b 0 y).mp h.1
      have hym : y * (y + b) = 0 := by linear_combination he
      rw [dite_eq_left rfl]
      refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
      rcases mul_eq_zero.mp hym with hy | hy
      · right; left
        subst y
        rfl
      · right; right
        have he' : y = b := by linear_combination (norm := ring_char_two) hy
        subst y
        rfl
    · rw [dite_eq_right hx]
      simp only [Affine.Point.some_ne_zero, levelThreeTateMark,
        Affine.Point.some.injEq, hx, false_and, or_self]

omit [(levelThreeTateTarget b).IsElliptic] [(levelThreeTateCurve b).IsElliptic] in
private theorem tateCoords_translate {x y c : F} (hx : x ≠ 0)
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y)
    (hc : (levelThreeTateCurve b).toAffine.Nonsingular 0 c) :
    let l := (y + c) / x
    let u := l ^ 2 + l + x
    tateCoords (Affine.Point.some x y h + Affine.Point.some 0 c hc) =
      (u, (l + 1) * u + c + b) := by
  rw [Affine.Point.add_of_X_ne hx]
  dsimp only [tateCoords]
  apply Prod.ext
  · simp only [Affine.addX, Affine.slope_of_X_ne hx, sub_zero, levelThreeTateCurve, toAffine]
    field_simp
    ring_char_two
  · simp only [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      Affine.slope_of_X_ne hx, sub_zero, levelThreeTateCurve, toAffine]
    field_simp
    ring_char_two

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem tateCoords_translate_mark {x y : F} (hx : x ≠ 0)
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y) :
    tateCoords (Affine.Point.some x y h + levelThreeTateMark (b := b)) =
      (b * y / x ^ 2, (y / x + 1) * (b * y / x ^ 2) + b) := by
  have ht := tateCoords_translate hx h
    (Affine.equation_iff_nonsingular.mp ((levelThreeTateCurve_equation b 0 0).mpr (by simp)))
  change tateCoords (Affine.Point.some x y h + levelThreeTateMark (b := b)) = _ at ht
  have he := (levelThreeTateCurve_equation b x y).mp h.1
  have hu : (y / x) ^ 2 + y / x + x = b * y / x ^ 2 := by
    field_simp
    linear_combination (norm := ring_char_two) he
  simpa only [add_zero, hu, zero_add] using ht

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem tateCoords_translate_neg_mark {x y : F} (hx : x ≠ 0)
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y) :
    tateCoords (Affine.Point.some x y h - levelThreeTateMark (b := b)) =
      (b * (y + b + x) / x ^ 2, ((y + b) / x + 1) * (b * (y + b + x) / x ^ 2)) := by
  rw [sub_eq_add_neg, tateMark_neg_eq, tateCoords_translate hx h]
  have he := (levelThreeTateCurve_equation b x y).mp h.1
  have hu : ((y + b) / x) ^ 2 + (y + b) / x + x = b * (y + b + x) / x ^ 2 := by
    field_simp
    linear_combination (norm := ring_char_two) he
  have hb : b + b = 0 := by ring_char_two
  rw [hu]
  exact congrArg (Prod.mk _) (by rw [add_assoc, hb, add_zero])

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem tateQuotient_formula_sum {x y : F} (hx : x ≠ 0)
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y) :
    let S := Affine.Point.some x y h
    let P := levelThreeTateMark (b := b)
    (levelThreeTateQuotientX b x, levelThreeTateQuotientY b x y) =
      tateCoords S + tateCoords (S + P) + tateCoords (S - P) - (0, b) := by
  dsimp only
  rw [tateCoords_translate_mark hx h, tateCoords_translate_neg_mark hx h]
  dsimp only [tateCoords]
  apply Prod.ext
  · change levelThreeTateQuotientX b x = x + b * y / x ^ 2 + b * (y + b + x) / x ^ 2 - 0
    unfold levelThreeTateQuotientX
    field_simp
    ring_char_two
  · change levelThreeTateQuotientY b x y =
      y + ((y / x + 1) * (b * y / x ^ 2) + b) +
        (((y + b) / x + 1) * (b * (y + b + x) / x ^ 2)) - b
    unfold levelThreeTateQuotientY
    field_simp
    ring_char_two

private theorem tateCoords_quotient_as_orbitSum {S : (levelThreeTateCurve b).toAffine.Point}
    (hS : levelThreeTateQuotientMap S ≠ 0) :
    let P := levelThreeTateMark (b := b)
    tateCoords (levelThreeTateQuotientMap S) =
      tateCoords S + tateCoords (S + P) + tateCoords (S - P) - (0, b) := by
  cases S with
  | zero => exact (hS rfl).elim
  | some x y h =>
    by_cases hx : x = 0
    · exact (hS (by rw [levelThreeTateQuotientMap, dite_eq_left hx]; rfl)).elim
    · rw [levelThreeTateQuotientMap, dite_eq_right hx]
      exact tateQuotient_formula_sum hx h

/-- Translation by the actual order-three mark does not change its quotient image. -/
theorem levelThreeTateQuotientMap_add_mark (S : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientMap (S + levelThreeTateMark (b := b)) = levelThreeTateQuotientMap S := by
  let P := levelThreeTateMark (b := b)
  change levelThreeTateQuotientMap (S + P) = levelThreeTateQuotientMap S
  have hp : P ∈ AddSubgroup.zmultiples P := AddSubgroup.mem_zmultiples P
  by_cases hS : levelThreeTateQuotientMap S = 0
  · exact (levelThreeTateQuotientMap_eq_zero_iff.mpr
      ((AddSubgroup.zmultiples P).add_mem (levelThreeTateQuotientMap_eq_zero_iff.mp hS) hp)).trans
        hS.symm
  · have ht : levelThreeTateQuotientMap (S + P) ≠ 0 := by
      intro h
      apply hS
      apply levelThreeTateQuotientMap_eq_zero_iff.mpr
      simpa only [add_sub_cancel_right] using (AddSubgroup.zmultiples P).sub_mem
        (levelThreeTateQuotientMap_eq_zero_iff.mp h) hp
    apply tateCoords_inj_of_ne_zero ht hS
    rw [tateCoords_quotient_as_orbitSum ht, tateCoords_quotient_as_orbitSum hS]
    change tateCoords (S + P) + tateCoords (S + P + P) + tateCoords (S + P - P) - (0, b) = _
    rw [add_sub_cancel_right, add_assoc S P P, show P + P = -P from tateMark_double,
      ← sub_eq_add_neg]
    abel

/-- Translation by the other generator likewise leaves the image unchanged. -/
theorem levelThreeTateQuotientMap_sub_mark (S : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientMap (S - levelThreeTateMark (b := b)) = levelThreeTateQuotientMap S := by
  simpa only [sub_add_cancel] using
    (levelThreeTateQuotientMap_add_mark (S - levelThreeTateMark (b := b))).symm

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem tateCubic_relation (x U : F) (hx : x ≠ 0) :
    levelThreeTateQuotientX b x = U ↔ x ^ 3 + U * x ^ 2 + b * x + b ^ 2 = 0 := by
  unfold levelThreeTateQuotientX
  constructor <;> intro h
  · field_simp at h
    linear_combination (norm := ring_char_two) h
  · field_simp
    linear_combination (norm := ring_char_two) h

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem tateBadMultiplier {x : F} (hx : x ≠ 0) (h : 1 + b / x ^ 2 = 0) :
    x ^ 2 = b ∧ levelThreeTateQuotientX b x = b := by
  have hx2 : x ^ 2 = b := by
    field_simp at h
    linear_combination (norm := ring_char_two) h
  refine ⟨hx2, (tateCubic_relation x b hx).mpr ?_⟩
  rw [show x ^ 3 = x * x ^ 2 by ring, hx2]
  ring_char_two

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem tateGoodMultiplier_at_b (hb : b ≠ 0) (h1 : b + 1 ≠ 0) :
    1 + b / b ^ 2 ≠ 0 := by
  intro hz
  have he : b ^ 2 = b := (tateBadMultiplier hb hz).1
  apply h1
  apply mul_left_cancel₀ hb
  linear_combination (norm := ring_char_two) he

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem exists_good_tateX [IsAlgClosed F] (hb : b ≠ 0) (h1 : b + 1 ≠ 0) (U : F) :
    ∃ x : F, x ≠ 0 ∧ levelThreeTateQuotientX b x = U ∧ 1 + b / x ^ 2 ≠ 0 := by
  by_cases h : U = b
  · subst U
    exact ⟨b, hb, (tateCubic_relation b b hb).mpr (by ring_char_two),
      tateGoodMultiplier_at_b hb h1⟩
  · let p : F[X] := X ^ 3 + C U * X ^ 2 + C b * X + C (b ^ 2)
    have hp : p.degree = 3 := by dsimp only [p]; compute_degree!
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p (by rw [hp]; decide)
    have he : x ^ 3 + U * x ^ 2 + b * x + b ^ 2 = 0 := by
      simpa only [IsRoot.def, p, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hx
    have hn : x ≠ 0 := by
      intro hzero
      subst x
      simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
        zero_add] at he
      exact pow_ne_zero 2 hb he
    have heq := (tateCubic_relation x U hn).mpr he
    exact ⟨x, hn, heq, fun hz ↦ h (heq.symm.trans (tateBadMultiplier hn hz).2)⟩

omit [(levelThreeTateTarget b).IsElliptic] [DecidableEq F] in
private theorem exists_good_tate_preimage [IsAlgClosed F] (hb : b ≠ 0) (h1 : b + 1 ≠ 0)
    {U V : F} (hUV : (levelThreeTateTarget b).toAffine.Nonsingular U V) :
    ∃ (x y : F) (_hxy : (levelThreeTateCurve b).toAffine.Nonsingular x y), x ≠ 0 ∧
      (1 + b / x ^ 2 ≠ 0) ∧ levelThreeTateQuotientX b x = U ∧
      levelThreeTateQuotientY b x y = V := by
  obtain ⟨x, hx, hX, hM⟩ := exists_good_tateX hb h1 U
  let y := (V - b / x - b ^ 3 / x ^ 3) / (1 + b / x ^ 2)
  have hY : levelThreeTateQuotientY b x y = V := by
    unfold levelThreeTateQuotientY
    rw [show (1 + b / x ^ 2) * y = V - b / x - b ^ 3 / x ^ 3 from by
      dsimp only [y]
      exact mul_div_cancel₀ _ hM]
    ring
  have he := levelThreeTateQuotient_equation_relation b x y hx
  dsimp only at he
  rw [hX, hY, (levelThreeTateTarget_equation b U V).mp hUV.1] at he
  refine ⟨x, y, Affine.equation_iff_nonsingular.mp
    ((levelThreeTateCurve_equation b x y).mpr ?_), hx, hM, hX, hY⟩
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hM)

/-- The rational map is surjective on geometric points. -/
theorem surjective_levelThreeTateQuotientMap [IsAlgClosed F] (hb : b ≠ 0) (h1 : b + 1 ≠ 0) :
    Function.Surjective (levelThreeTateQuotientMap (b := b)) := by
  intro T
  cases T with
  | zero => exact ⟨0, rfl⟩
  | some U V hUV =>
    obtain ⟨x, y, hs, hx, _, hX, hY⟩ := exists_good_tate_preimage hb h1 hUV
    refine ⟨.some x y hs, ?_⟩
    rw [levelThreeTateQuotientMap, dite_eq_right hx]
    congr 1

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem tateCubic_factors {x y v : F} (hx : x ≠ 0)
    (h : (levelThreeTateCurve b).toAffine.Equation x y) :
    let x₁ := b * y / x ^ 2
    let x₂ := b * (y + b + x) / x ^ 2
    (v + x) * (v + x₁) * (v + x₂) = v ^ 3 + levelThreeTateQuotientX b x * v ^ 2 +
      b * v + b ^ 2 := by
  let A := b * y / x ^ 2
  let B := b * (y + b + x) / x ^ 2
  have hs : A + B = b / x + b ^ 2 / x ^ 2 := by
    dsimp only [A, B]
    field_simp
    ring_char_two
  have hm : A * B = b ^ 2 / x := by
    dsimp only [A, B]
    field_simp
    linear_combination (norm := ring_char_two) b ^ 2 * (levelThreeTateCurve_equation b x y).mp h
  change (v + x) * (v + A) * (v + B) = _
  calc
    _ = (v + x) * (v^2 + (A + B) * v + A * B) := by ring
    _ = _ := by
      rw [hs, hm, levelThreeTateQuotientX]
      field_simp
      ring_char_two

omit [(levelThreeTateCurve b).IsElliptic] in
/-- Away from the kernel the point quotient is represented by its rational coordinate formulas. -/
theorem levelThreeTateQuotientMap_some {x y : F}
    (h : (levelThreeTateCurve b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) :
    levelThreeTateQuotientMap (Affine.Point.some x y h) =
      .some (levelThreeTateQuotientX b x) (levelThreeTateQuotientY b x y)
        (levelThreeTateQuotient_nonsingular x y hx h) := by
  rw [levelThreeTateQuotientMap, dite_eq_right hx]

omit [(levelThreeTateCurve b).IsElliptic] in
private theorem exists_tate_source_coordinates {Q : (levelThreeTateCurve b).toAffine.Point}
    (hQ : levelThreeTateQuotientMap Q ≠ 0) :
    ∃ (x y : F) (h : (levelThreeTateCurve b).toAffine.Nonsingular x y),
      x ≠ 0 ∧ Q = .some x y h := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    have hx : x ≠ 0 := by
      intro hx
      apply hQ
      rw [levelThreeTateQuotientMap, dite_eq_left hx]
      rfl
    exact ⟨x, y, h, hx, rfl⟩

omit [(levelThreeTateCurve b).IsElliptic] in
private theorem tateFiber_eq_at_goodX {S Q : (levelThreeTateCurve b).toAffine.Point}
    (hmap : levelThreeTateQuotientMap S = levelThreeTateQuotientMap Q)
    (hn : levelThreeTateQuotientMap S ≠ 0) {x : F}
    (hS : (tateCoords S).1 = x) (hQ : (tateCoords Q).1 = x) (hM : 1 + b / x ^ 2 ≠ 0) : S = Q := by
  obtain ⟨xS, yS, hs, hxS, rfl⟩ := exists_tate_source_coordinates hn
  obtain ⟨xQ, yQ, hq, hxQ, rfl⟩ := exists_tate_source_coordinates (hmap ▸ hn)
  change xS = x at hS
  change xQ = x at hQ
  subst xS
  subst xQ
  have he := congrArg (fun Z ↦ (tateCoords Z).2) hmap
  rw [levelThreeTateQuotientMap_some hs hxS, levelThreeTateQuotientMap_some hq hxQ] at he
  change levelThreeTateQuotientY b x yS = levelThreeTateQuotientY b x yQ at he
  unfold levelThreeTateQuotientY at he
  have hy : yS = yQ := mul_left_cancel₀ hM (by linear_combination he)
  subst yQ
  rfl

omit [(levelThreeTateCurve b).IsElliptic] in
private theorem tateFiber_eq_or_neg_at_sameX {S Q : (levelThreeTateCurve b).toAffine.Point}
    (hS : levelThreeTateQuotientMap S ≠ 0) (hQ : levelThreeTateQuotientMap Q ≠ 0)
    (hx : (tateCoords S).1 = (tateCoords Q).1) : S = Q ∨ S = -Q := by
  obtain ⟨x, y, hs, _, rfl⟩ := exists_tate_source_coordinates hS
  obtain ⟨u, v, hq, _, rfl⟩ := exists_tate_source_coordinates hQ
  change x = u at hx
  subst u
  exact Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by rw [Affine.Point.xRep_some,
    Affine.Point.xRep_some])

omit [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]
  [DecidableEq F] in
private theorem tate_goodX_of_target_b {x : F} (hx : x ≠ 0) (hM : 1 + b / x ^ 2 ≠ 0)
    (hX : levelThreeTateQuotientX b x = b) : x = b := by
  have hc := (tateCubic_relation x b hx).mp hX
  have hf : (x + b) * (x ^ 2 + b) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp hf with h | h
  · linear_combination (norm := ring_char_two) h
  · exfalso
    apply hM
    have he : x ^ 2 = b := by linear_combination (norm := ring_char_two) h
    rw [← he, div_self (pow_ne_zero _ hx)]
    ring_char_two

omit [(levelThreeTateTarget b).IsElliptic] in
private theorem tateMark_translates_ne (S : (levelThreeTateCurve b).toAffine.Point) :
    S + levelThreeTateMark (b := b) ≠ S - levelThreeTateMark := by
  let P := levelThreeTateMark (b := b)
  intro h
  have he : P = -P := add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  have hzero : P + P = 0 := add_eq_zero_iff_eq_neg.mpr he
  exact Affine.Point.some_ne_zero _ (neg_eq_zero.mp (tateMark_double.symm.trans hzero))

private theorem tateOrbit_of_goodRepresentative {x y : F}
    (hxy : (levelThreeTateCurve b).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hM : 1 + b / x ^ 2 ≠ 0)
    (Q : (levelThreeTateCurve b).toAffine.Point)
    (hQ : levelThreeTateQuotientMap Q = levelThreeTateQuotientMap (.some x y hxy)) :
    let R := Affine.Point.some x y hxy
    let P := levelThreeTateMark (b := b)
    Q = R ∨ Q = R + P ∨ Q = R - P := by
  let R := Affine.Point.some x y hxy
  let P := levelThreeTateMark (b := b)
  have hnR : levelThreeTateQuotientMap R ≠ 0 := by
    rw [levelThreeTateQuotientMap_some hxy hx]
    exact Affine.Point.some_ne_zero _
  have hnQ : levelThreeTateQuotientMap Q ≠ 0 := hQ.symm ▸ hnR
  have hP : levelThreeTateQuotientMap (R + P) = levelThreeTateQuotientMap R :=
    levelThreeTateQuotientMap_add_mark R
  have hmP : levelThreeTateQuotientMap (R - P) = levelThreeTateQuotientMap R :=
    levelThreeTateQuotientMap_sub_mark R
  let A := (tateCoords (R + P)).1
  let B := (tateCoords (R - P)).1
  have hA : A = b * y / x ^ 2 := congrArg Prod.fst (tateCoords_translate_mark hx hxy)
  have hB : B = b * (y + b + x) / x ^ 2 := congrArg Prod.fst (tateCoords_translate_neg_mark hx hxy)
  obtain ⟨u, v, huv, hu, hQr⟩ := exists_tate_source_coordinates hnQ
  have hU : levelThreeTateQuotientX b u = levelThreeTateQuotientX b x := by
    have he := congrArg (fun Z ↦ (tateCoords Z).1) hQ
    rw [hQr, levelThreeTateQuotientMap_some huv hu, levelThreeTateQuotientMap_some hxy hx] at he
    exact he
  have hc := (tateCubic_relation u _ hu).mp hU
  have hf := tateCubic_factors (b := b) (v := u) hx hxy.1
  dsimp only at hf
  rw [hc, ← hA, ← hB] at hf
  have hroot : u = x ∨ u = A ∨ u = B := by
    rw [mul_eq_zero, mul_eq_zero] at hf
    rcases hf with (h | h) | h
    · exact Or.inl (by linear_combination (norm := ring_char_two) h)
    · exact Or.inr (Or.inl (by linear_combination (norm := ring_char_two) h))
    · exact Or.inr (Or.inr (by linear_combination (norm := ring_char_two) h))
  have hQc : (tateCoords Q).1 = u := by rw [hQr]; rfl
  change Q = R ∨ Q = R + P ∨ Q = R - P
  by_cases hgood : 1 + b / u ^ 2 = 0
  · have hXb := (tateBadMultiplier hu hgood).2
    have hxb : x = b := tate_goodX_of_target_b hx hM (hU.symm.trans hXb)
    have hAB : A = B := by
      rw [hA, hB, hxb]
      field_simp [hxb ▸ hx]
      ring_char_two
    have hqA : u = A := by
      rcases hroot with h | h | h
      · exact (hM (h ▸ hgood)).elim
      · exact h
      · exact h.trans hAB.symm
    have hnp : levelThreeTateQuotientMap (R + P) ≠ 0 := hP.symm ▸ hnR
    have hnm : levelThreeTateQuotientMap (R - P) ≠ 0 := hmP.symm ▸ hnR
    have he : R - P = -(R + P) :=
      (tateFiber_eq_or_neg_at_sameX hnm hnp hAB.symm).resolve_left
        (Ne.symm (tateMark_translates_ne R))
    exact Or.inr
      ((tateFiber_eq_or_neg_at_sameX hnQ hnp (hQc.trans hqA)).imp id (·.trans he.symm))
  · rcases hroot with he | he | he
    · exact Or.inl (tateFiber_eq_at_goodX hQ hnQ (hQc.trans he) rfl hM)
    · exact Or.inr (Or.inl (tateFiber_eq_at_goodX (hQ.trans hP.symm) hnQ hQc he.symm hgood))
    · exact Or.inr (Or.inr (tateFiber_eq_at_goodX (hQ.trans hmP.symm) hnQ hQc he.symm hgood))

/-- The fibres of the rational quotient map are precisely cosets of the actual
order-three subgroup. -/
theorem levelThreeTateQuotientMap_eq_iff_sub_mem [IsAlgClosed F]
    (hb : b ≠ 0) (h1 : b + 1 ≠ 0) (S Q : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientMap S = levelThreeTateQuotientMap Q ↔
      S - Q ∈ AddSubgroup.zmultiples (levelThreeTateMark (b := b)) := by
  let P := levelThreeTateMark (b := b)
  constructor
  · intro he
    cases hq : levelThreeTateQuotientMap Q with
    | zero =>
      exact (AddSubgroup.zmultiples P).sub_mem (levelThreeTateQuotientMap_eq_zero_iff.mp
        (he.trans hq)) (levelThreeTateQuotientMap_eq_zero_iff.mp hq)
    | some U V huv =>
      obtain ⟨x, y, hxy, hx, hm, hX, hY⟩ := exists_good_tate_preimage hb h1 huv
      let R := Affine.Point.some x y hxy
      have hR : levelThreeTateQuotientMap R = .some U V huv := by
        rw [levelThreeTateQuotientMap_some hxy hx]
        congr 1
      have hmem (Z : (levelThreeTateCurve b).toAffine.Point)
          (heZ : levelThreeTateQuotientMap Z = .some U V huv) :
          Z - R ∈ AddSubgroup.zmultiples P := by
        have hs := tateOrbit_of_goodRepresentative hxy hx hm Z (heZ.trans hR.symm)
        change Z = R ∨ Z = R + P ∨ Z = R - P at hs
        rw [mem_tate_mark_iff]
        rcases hs with rfl | rfl | rfl
        · exact Or.inl (by abel)
        · exact Or.inr (Or.inl (by abel))
        · exact Or.inr (Or.inr (by abel))
      have hh := (AddSubgroup.zmultiples P).sub_mem (hmem S (he.trans hq)) (hmem Q hq)
      rwa [show S - R - (Q - R) = S - Q by abel] at hh
  · intro h
    obtain h | h | h := mem_tate_mark_iff.mp h
    · rw [sub_eq_zero.mp h]
    · change S - Q = P at h
      have he : S = Q + P := by rw [← h]; abel
      rw [he, levelThreeTateQuotientMap_add_mark]
    · change S - Q = -P at h
      have he : S = Q - P := by rw [← neg_neg P, ← h]; abel
      rw [he, levelThreeTateQuotientMap_sub_mark]

/-- Above each point of the target, there are exactly three geometric points. -/
theorem card_levelThreeTateQuotientMap_fiber [IsAlgClosed F]
    (hb : b ≠ 0) (h1 : b + 1 ≠ 0) (T : (levelThreeTateTarget b).toAffine.Point) :
    Nat.card {S : (levelThreeTateCurve b).toAffine.Point //
      levelThreeTateQuotientMap S = T} = 3 := by
  obtain ⟨R, hR⟩ := surjective_levelThreeTateQuotientMap hb h1 T
  let H := AddSubgroup.zmultiples (levelThreeTateMark (b := b))
  have hv (S : (levelThreeTateCurve b).toAffine.Point) :
      levelThreeTateQuotientMap S = T ↔ S - R ∈ H := by
    rw [← hR, levelThreeTateQuotientMap_eq_iff_sub_mem hb h1]
  let e : {S : (levelThreeTateCurve b).toAffine.Point // levelThreeTateQuotientMap S = T} ≃ H :=
    { toFun := fun S ↦ ⟨S - R, (hv S).mp S.property⟩
      invFun := fun Q ↦
        ⟨Q + R, (hv _).mpr (by simpa only [add_sub_cancel_right] using Q.property)⟩
      left_inv := fun S ↦ Subtype.ext (sub_add_cancel _ _)
      right_inv := fun Q ↦ Subtype.ext (add_sub_cancel_right _ _) }
  rw [Nat.card_congr e]
  exact (Nat.card_zmultiples _).trans addOrderOf_levelThreeTateMark

omit [(levelThreeTateCurve b).IsElliptic] [DecidableEq F] in
/-- The target of the normalized marked quotient has the reduced target `j`-invariant. -/
theorem levelThreeTateTarget_j_eq (hb : b ≠ 0) (h1 : b + 1 ≠ 0) :
    let t := levelThreeMarkedCoordinate (levelThreeTateCurve b) 0
    (levelThreeTateTarget b).j = (t + 1) ^ 4 / t := by
  rw [levelThreeTateTarget_j]
  simp only [levelThreeMarkedCoordinate_def, levelThreeTateCurve, zero_add, mul_zero, one_pow]
  field_simp
  ring_char_two

end NewmanParity
