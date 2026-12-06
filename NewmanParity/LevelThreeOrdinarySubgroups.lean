module

public import NewmanParity.EllipticThreeTorsion
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The source coordinate on ordinary geometric order-three marks

For a nonzero point of order three with abscissa `x`, put
`v = a₁ x + a₃` and `t = v / (v + a₁³)`. The three-division equation
identifies the discriminant with `v³(v+a₁³)` in characteristic two.
Consequently this coordinate identifies the actual subgroup lines of a fixed
ordinary curve with the entire fibre of `(t+1)⁴/t³` over its `j`-invariant.
-/

public section

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2]

/-- The characteristic-two level-three coordinate computed from the abscissa of
an order-three generator on an ordinary Weierstrass curve. -/
def levelThreeMarkedCoordinate (W : WeierstrassCurve F) (x : F) : F :=
  (W.a₁ * x + W.a₃) / (W.a₁ * x + W.a₃ + W.a₁ ^ 3)

omit [CharP F 2] in
/-- The marked coordinate in the coefficients of a Weierstrass equation. -/
theorem levelThreeMarkedCoordinate_def (W : WeierstrassCurve F) (x : F) :
    levelThreeMarkedCoordinate W x =
      (W.a₁ * x + W.a₃) / (W.a₁ * x + W.a₃ + W.a₁ ^ 3) := by
  unfold levelThreeMarkedCoordinate
  rfl

/-- The level-three coordinate does not depend on the Weierstrass coordinates:
`x'` on the changed curve corresponds to `u² x' + r` on the original curve. -/
theorem levelThreeMarkedCoordinate_variableChange (W : WeierstrassCurve F)
    (C : VariableChange F) (x' : F) :
    levelThreeMarkedCoordinate (C • W) x' =
      levelThreeMarkedCoordinate W ((C.u : F) ^ 2 * x' + C.r) := by
  let u : F := C.u
  let v : F := W.a₁ * (u ^ 2 * x' + C.r) + W.a₃
  have hu : u ≠ 0 := C.u.ne_zero
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h₁ : (C • W).a₁ = u⁻¹ * W.a₁ := by
    simp only [variableChange_a₁, u, Units.val_inv_eq_inv_val, h2, zero_mul, add_zero]
  have h₃ : (C • W).a₃ = u⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁) := by
    simp only [variableChange_a₃, u, Units.val_inv_eq_inv_val, h2, zero_mul, add_zero]
  have hnum : (C • W).a₁ * x' + (C • W).a₃ = u⁻¹ ^ 3 * v := by
    rw [h₁, h₃]
    dsimp only [v]
    field_simp
    ring
  unfold levelThreeMarkedCoordinate
  change ((C • W).a₁ * x' + (C • W).a₃) /
    (((C • W).a₁ * x' + (C • W).a₃) + (C • W).a₁ ^ 3) = v / (v + W.a₁ ^ 3)
  rw [hnum, h₁, mul_pow, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hu))]

private theorem three_ne_zero_charTwo : (3 : F) ≠ 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h3 : (3 : F) = 1 := by linear_combination h2
  rw [h3]
  exact one_ne_zero

private theorem levelThree_discriminant_identity (W : WeierstrassCurve F) (x : F) :
    (W.a₁ * x + W.a₃) ^ 3 * (W.a₁ * x + W.a₃ + W.a₁ ^ 3) =
      W.Δ + W.a₁ ^ 4 * W.Ψ₃.eval x := by
  simp only [WeierstrassCurve.Δ_of_char_two, Ψ₃, eval_add, eval_mul, eval_pow, eval_ofNat, eval_C,
    eval_X, WeierstrassCurve.b₂_of_char_two, WeierstrassCurve.b₄_of_char_two,
    WeierstrassCurve.b₆_of_char_two]
  linear_combination (2 * W.a₁ * x * W.a₃ ^ 3 + 3 * W.a₁ ^ 2 * W.a₃ ^ 2 * x ^ 2 +
    2 * W.a₁ ^ 3 * W.a₃ * x ^ 3 - W.a₁ ^ 4 * x ^ 4 - W.a₁ ^ 4 * W.b₈) *
      CharP.cast_eq_zero F 2

private theorem j_eq_threePower (W : WeierstrassCurve F) [W.IsElliptic] :
    W.j = (W.a₁ ^ 3) ^ 4 / W.Δ := by
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.c₄_of_char_two, div_eq_inv_mul]
  ring

private theorem div_add_one_charTwo (v a : F) (h : v + a ≠ 0) :
    v / (v + a) + 1 = a / (v + a) := by
  field_simp
  linear_combination v * CharP.cast_eq_zero F 2

private theorem j_formula_coordinate (v a : F) (hv : v ≠ 0) (ha : v + a ≠ 0) :
    (v / (v + a) + 1) ^ 4 / (v / (v + a)) ^ 3 = a ^ 4 / (v ^ 3 * (v + a)) := by
  rw [div_add_one_charTwo v a ha]
  field_simp

/-- An actual geometric three-division abscissa yields a nonzero coordinate in
the reduced source fibre of the elliptic curve. -/
theorem levelThreeMarkedCoordinate_mem_sourceFiber (W : WeierstrassCurve F) [W.IsElliptic]
    {x : F} (hx : W.Ψ₃.IsRoot x) :
    let t := levelThreeMarkedCoordinate W x
    t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = W.j := by
  dsimp only [levelThreeMarkedCoordinate]
  let v := W.a₁ * x + W.a₃
  let a := W.a₁ ^ 3
  change v / (v + a) ≠ 0 ∧ (v / (v + a) + 1) ^ 4 / (v / (v + a)) ^ 3 = W.j
  have hd : v ^ 3 * (v + a) = W.Δ := by
    simpa only [v, a, show W.Ψ₃.eval x = 0 from hx, mul_zero, add_zero] using
      levelThree_discriminant_identity W x
  have hn := isUnit_iff_ne_zero.mp W.isUnit_Δ
  have hv : v ≠ 0 := by
    intro hz
    simp only [hz, zero_pow (by decide : 3 ≠ 0), zero_mul] at hd
    exact hn hd.symm
  have ha : v + a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hd
    exact hn hd.symm
  refine ⟨div_ne_zero hv ha, ?_⟩
  rw [j_formula_coordinate v a hv ha, hd, j_eq_threePower]

private theorem coordinate_injective (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {x y : F} (hx : W.Ψ₃.IsRoot x) (hy : W.Ψ₃.IsRoot y)
    (hxy : levelThreeMarkedCoordinate W x = levelThreeMarkedCoordinate W y) : x = y := by
  let a := W.a₁ ^ 3
  let v := W.a₁ * x + W.a₃
  let w := W.a₁ * y + W.a₃
  have h₁ : W.a₁ ≠ 0 := fun h ↦ hj (W.j_eq_zero_of_char_two h)
  have ha : a ≠ 0 := pow_ne_zero _ h₁
  have hΔ := isUnit_iff_ne_zero.mp W.isUnit_Δ
  have hdv : v ^ 3 * (v + a) = W.Δ := by
    simpa only [v, a, show W.Ψ₃.eval x = 0 from hx, mul_zero, add_zero] using
      levelThree_discriminant_identity W x
  have hdw : w ^ 3 * (w + a) = W.Δ := by
    simpa only [w, a, show W.Ψ₃.eval y = 0 from hy, mul_zero, add_zero] using
      levelThree_discriminant_identity W y
  have hv : v + a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdv
    exact hΔ hdv.symm
  have hw : w + a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdw
    exact hΔ hdw.symm
  change v / (v + a) = w / (w + a) at hxy
  have he := (div_eq_div_iff hv hw).mp hxy
  have hvw : v * a = w * a := by linear_combination he
  have hvw' : v = w := (mul_right_cancel₀ ha) hvw
  have hmul : W.a₁ * x = W.a₁ * y := add_right_cancel hvw'
  exact mul_left_cancel₀ h₁ hmul

private theorem exists_coordinate_preimage (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) {t : F} (ht : t ≠ 0) (hf : (t + 1) ^ 4 / t ^ 3 = W.j) :
    ∃ x : F, W.Ψ₃.IsRoot x ∧ levelThreeMarkedCoordinate W x = t := by
  let a := W.a₁ ^ 3
  have h₁ : W.a₁ ≠ 0 := fun h ↦ hj (W.j_eq_zero_of_char_two h)
  have ha : a ≠ 0 := pow_ne_zero _ h₁
  have hΔ := isUnit_iff_ne_zero.mp W.isUnit_Δ
  have ht1 : t + 1 ≠ 0 := by
    intro hz
    simp only [hz, zero_pow (by decide : 4 ≠ 0), zero_div] at hf
    exact hj hf.symm
  let v := t * a / (t + 1)
  have hv : v ≠ 0 := div_ne_zero (mul_ne_zero ht ha) ht1
  have hvA : v + a = a / (t + 1) := by
    change t * a / (t + 1) + a = a / (t + 1)
    field_simp
    linear_combination t * CharP.cast_eq_zero F 2
  have hvAne : v + a ≠ 0 := hvA ▸ div_ne_zero ha ht1
  have he : v / (v + a) = t := by
    rw [hvA]
    dsimp only [v]
    field_simp
  have hdv : v ^ 3 * (v + a) = W.Δ := by
    rw [← he, j_formula_coordinate v a hv hvAne, j_eq_threePower] at hf
    have hcleared := (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hv) hvAne) hΔ).mp hf
    exact (mul_left_cancel₀ (pow_ne_zero 4 ha) hcleared).symm
  let x := (v - W.a₃) / W.a₁
  have hx : W.a₁ * x + W.a₃ = v := by
    dsimp only [x]
    field_simp
    ring
  refine ⟨x, ?_, ?_⟩
  · have hh := levelThree_discriminant_identity W x
    rw [hx, ← show a = W.a₁ ^ 3 from rfl, hdv] at hh
    have hmul : W.a₁ ^ 4 * W.Ψ₃.eval x = 0 := by linear_combination -hh
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ h₁)
  · unfold levelThreeMarkedCoordinate
    rw [hx]
    exact he

variable [DecidableEq F]

private noncomputable def threeDivisionRootsEquivSourceFiber (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) : ↥W.Ψ₃.roots.toFinset ≃ {t : F // t ≠ 0 ∧ (t+1)^4 / t^3 = W.j} := by
  have h3 : (3 : F) ≠ 0 := three_ne_zero_charTwo
  let f : ↥W.Ψ₃.roots.toFinset → {t : F // t ≠ 0 ∧ (t+1)^4 / t^3 = W.j} := fun x ↦
    ⟨levelThreeMarkedCoordinate W x,
      levelThreeMarkedCoordinate_mem_sourceFiber W ((mem_roots (W.Ψ₃_ne_zero h3)).mp
        (Multiset.mem_toFinset.mp x.property))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    exact coordinate_injective W hj
      ((mem_roots (W.Ψ₃_ne_zero h3)).mp (Multiset.mem_toFinset.mp x.property))
      ((mem_roots (W.Ψ₃_ne_zero h3)).mp (Multiset.mem_toFinset.mp y.property))
      (congrArg Subtype.val h)
  · intro t
    obtain ⟨x, hx, he⟩ := exists_coordinate_preimage W hj t.property.1 t.property.2
    exact ⟨⟨x, Multiset.mem_toFinset.mpr ((mem_roots (W.Ψ₃_ne_zero h3)).mpr hx)⟩, Subtype.ext he⟩

variable [IsAlgClosed F]

/-- On an ordinary elliptic curve over an algebraically closed characteristic-two field,
its actual order-three subgroups are in bijection with the reduced level-three source fibre. -/
noncomputable def levelThreeSubgroupsEquivSourceFiber (W : WeierstrassCurve F) [W.IsElliptic]
    (hj : W.j ≠ 0) : {H : AddSubgroup W.toAffine.Point // Nat.card H = 3} ≃
      {t : F // t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = W.j} :=
  (threeDivisionRootsEquivSubgroups W three_ne_zero_charTwo).symm.trans
    (threeDivisionRootsEquivSourceFiber W hj)

/-- The source-fibre equivalence evaluates on a marked generator by its actual abscissa. -/
theorem levelThreeSubgroupsEquivSourceFiber_apply_zmultiples (W : WeierstrassCurve F)
    [W.IsElliptic] (hj : W.j ≠ 0) {x y : F} (hxy : W.toAffine.Nonsingular x y)
    (hP : addOrderOf (Affine.Point.some x y hxy) = 3) :
    (levelThreeSubgroupsEquivSourceFiber W hj
      ⟨AddSubgroup.zmultiples (Affine.Point.some x y hxy), by rw [Nat.card_zmultiples, hP]⟩ : F) =
      levelThreeMarkedCoordinate W x := by
  have h3 : (3 : F) ≠ 0 := three_ne_zero_charTwo
  have hx : W.Ψ₃.IsRoot x := (isRoot_threeDivision_iff_nsmul_eq_zero hxy).mpr
    (hP ▸ addOrderOf_nsmul_eq_zero (Affine.Point.some x y hxy))
  let r : ↥W.Ψ₃.roots.toFinset :=
    ⟨x, Multiset.mem_toFinset.mpr ((mem_roots (W.Ψ₃_ne_zero h3)).mpr hx)⟩
  have he := threeDivisionRootsEquivSubgroups_eq_zmultiples W h3 r hxy
  let e := threeDivisionRootsEquivSubgroups W h3
  change (threeDivisionRootsEquivSourceFiber W hj
    (e.symm ⟨AddSubgroup.zmultiples (Affine.Point.some x y hxy), _⟩) : F) = _
  rw [← show e r = ⟨AddSubgroup.zmultiples (Affine.Point.some x y hxy), _⟩ from Subtype.ext he,
    Equiv.symm_apply_apply]
  rfl

end NewmanParity
