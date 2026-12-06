module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The four geometric subgroups of order three

The roots of the three-division polynomial are precisely the first
coordinates of the nonzero three-torsion points. Each first coordinate
identifies exactly one pair of opposite generators, hence one subgroup.
-/

public section

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F]

private def threeDen (W : WeierstrassCurve F) (x : F) : F :=
  4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆

private def threeNum (W : WeierstrassCurve F) (x : F) : F :=
  x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈

private theorem eval_threeDivision (W : WeierstrassCurve F) (x : F) :
    W.Ψ₃.eval x = x * threeDen W x - threeNum W x := by
  simp only [Ψ₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, threeDen, threeNum]
  ring

private theorem eval_derivative_threeDivision (W : WeierstrassCurve F) (x : F) :
    W.Ψ₃.derivative.eval x = 3 * threeDen W x := by
  simp [Ψ₃, derivative_add, derivative_mul, derivative_pow, threeDen]
  ring

private theorem threeDen_ne_zero_of_isRoot {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) (hx : W.Ψ₃.IsRoot x) : threeDen W x ≠ 0 := by
  have hnumden : threeDen W x ≠ 0 ∨ threeNum W x ≠ 0 :=
    Affine.den_duplication_ne_zero_or_num_duplication_ne_zero h
  intro he
  rcases hnumden with hden | hnum
  · exact hden he
  · apply hnum
    rw [IsRoot.def, eval_threeDivision, he, mul_zero, zero_sub, neg_eq_zero] at hx
    exact hx

variable [DecidableEq F]

/-- An affine point is killed by three exactly at a root of the three-division polynomial. -/
theorem isRoot_threeDivision_iff_nsmul_eq_zero {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) : W.Ψ₃.IsRoot x ↔
      (3 : ℕ) • (Affine.Point.some x y h) = 0 := by
  classical
  let P : W.toAffine.Point := .some x y h
  have hP : P ≠ 0 := Affine.Point.some_ne_zero h
  have hcoord : P.xRep = ![x, 1] := Affine.Point.xRep_some h
  have hthree : (3 : ℕ) • P = 0 ↔ P + P = -P := by
    rw [show (3 : ℕ) • P = (P + P) + P by abel, add_eq_zero_iff_eq_neg]
  change W.Ψ₃.IsRoot x ↔ (3 : ℕ) • P = 0
  rw [hthree]
  constructor
  · intro hx
    have hd := threeDen_ne_zero_of_isRoot h hx
    have hy : y ≠ W.toAffine.negY x y :=
      mt (Affine.den_duplication_eq_zero_iff h.1).mpr hd
    have hdiv : threeNum W x / threeDen W x = x := (div_eq_iff hd).mpr (by
      rw [IsRoot.def, eval_threeDivision, sub_eq_zero] at hx
      simpa only [mul_comm] using hx.symm)
    have hxy : (P + P).xRep = P.xRep := by
      rw [show (P + P).xRep = ![threeNum W x / threeDen W x, 1] from
        Affine.Point.xRep_add_self_of_Y_ne h hy, hdiv, hcoord]
    rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with he | he
    · exact (hP (add_left_cancel (by simpa only [add_zero] using he))).elim
    · exact he
  · intro he
    have hy : y ≠ W.toAffine.negY x y := by
      intro hneg
      have hz : P + P = 0 := Affine.Point.add_self_of_Y_eq hneg
      exact hP (neg_eq_zero.mp (he.symm.trans hz))
    have hd : threeDen W x ≠ 0 := fun hz ↦ hy ((Affine.den_duplication_eq_zero_iff h.1).mp hz)
    have hxy := congrArg Affine.Point.xRep he
    rw [show (P + P).xRep = ![threeNum W x / threeDen W x, 1] from
      Affine.Point.xRep_add_self_of_Y_ne h hy, Affine.Point.xRep_neg, hcoord,
      Matrix.vecCons_inj] at hxy
    rw [IsRoot.def, eval_threeDivision, sub_eq_zero]
    exact ((div_eq_iff hd).mp hxy.1).symm

variable [IsAlgClosed F]

omit [DecidableEq F] in
private theorem exists_threeAffineY (W : WeierstrassCurve F) [W.IsElliptic] (x : F) :
    ∃ y : F, W.toAffine.Nonsingular x y := by
  let f : F[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hdeg : f.degree = 2 := by
    dsimp only [f]
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  refine ⟨y, W.toAffine.equation_iff_nonsingular.mp ((W.toAffine.equation_iff x y).mpr ?_)⟩
  simp only [IsRoot.def, f, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    sub_eq_zero] at hy
  linear_combination hy

omit [DecidableEq F] in
/-- The three-division polynomial of an elliptic curve has simple roots if `3 ≠ 0`. -/
theorem separable_threeDivision (W : WeierstrassCurve F) [W.IsElliptic] (h3 : (3 : F) ≠ 0) :
    W.Ψ₃.Separable := by
  classical
  let _ := EuclideanDomain.gcdMonoid F[X]
  rw [separable_def, ← gcd_isUnit_iff, isUnit_iff_degree_eq_zero]
  by_contra h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (gcd W.Ψ₃ W.Ψ₃.derivative) h
  have hx' : W.Ψ₃.IsRoot x := eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left _ _) hx
  have hd : W.Ψ₃.derivative.eval x = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right _ _) hx
  obtain ⟨y, hy⟩ := exists_threeAffineY W x
  rw [eval_derivative_threeDivision] at hd
  exact (mul_ne_zero h3 (threeDen_ne_zero_of_isRoot hy hx')) hd

private noncomputable def threePoint (W : WeierstrassCurve F) [W.IsElliptic]
    (x : F) : W.toAffine.Point :=
  .some x (Classical.choose (exists_threeAffineY W x))
    (Classical.choose_spec (exists_threeAffineY W x))

omit [DecidableEq F] in
private theorem threePoint_xRep (W : WeierstrassCurve F) [W.IsElliptic] (x : F) :
    (threePoint W x).xRep = ![x, 1] := Affine.Point.xRep_some _

omit [DecidableEq F] in
private theorem threePoint_ne_zero (W : WeierstrassCurve F) [W.IsElliptic] (x : F) :
    threePoint W x ≠ 0 := Affine.Point.some_ne_zero _

private theorem three_nsmul_threePoint {W : WeierstrassCurve F} [W.IsElliptic] {x : F}
    (hx : W.Ψ₃.IsRoot x) : (3 : ℕ) • threePoint W x = 0 :=
  (isRoot_threeDivision_iff_nsmul_eq_zero _).mp hx

private theorem mem_zmultiples_three_cases {G : Type*} [AddGroup G] {P Q : G}
    (h3 : (3 : ℕ) • Q = 0) (h : P ∈ AddSubgroup.zmultiples Q) : P = 0 ∨ P = Q ∨ P = -Q := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have h3' : (3 : ℤ) • Q = 0 := by exact_mod_cast h3
  have he : k • Q = (k % 3) • Q := by
    conv_lhs => rw [← Int.emod_add_ediv_mul k 3]
    rw [add_zsmul, mul_zsmul, h3', smul_zero, add_zero]
  rw [he]
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk
  · simp [hk]
  · simp [hk]
  · right; right
    rw [hk, eq_neg_iff_add_eq_zero]
    simpa only [show (3 : ℤ) = 2 + 1 by decide, add_zsmul, one_zsmul] using h3'

/-- The four roots of the three-division polynomial parameterize the actual geometric
point subgroups of cardinality three by the first coordinate of a generator. -/
noncomputable def threeDivisionRootsEquivSubgroups (W : WeierstrassCurve F) [W.IsElliptic]
    (h3 : (3 : F) ≠ 0) :
    ↥W.Ψ₃.roots.toFinset ≃ {H : AddSubgroup W.toAffine.Point // Nat.card H = 3} := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hroot (x : ↥W.Ψ₃.roots.toFinset) : W.Ψ₃.IsRoot (x : F) :=
    (mem_roots (W.Ψ₃_ne_zero h3)).mp (Multiset.mem_toFinset.mp x.property)
  let f (x : ↥W.Ψ₃.roots.toFinset) : {H : AddSubgroup W.toAffine.Point // Nat.card H = 3} :=
    ⟨AddSubgroup.zmultiples (threePoint W x), (Nat.card_zmultiples _).trans
      (addOrderOf_eq_prime (three_nsmul_threePoint (hroot x)) (threePoint_ne_zero W x))⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have he : AddSubgroup.zmultiples (threePoint W x) = AddSubgroup.zmultiples (threePoint W y) :=
      congrArg Subtype.val hxy
    have hm : threePoint W x ∈ AddSubgroup.zmultiples (threePoint W y) :=
      he ▸ AddSubgroup.mem_zmultiples (threePoint W x)
    obtain h | h | h := mem_zmultiples_three_cases (three_nsmul_threePoint (hroot y)) hm
    · exact (threePoint_ne_zero W x h).elim
    all_goals
      apply Subtype.ext
      have hr := congrArg Affine.Point.xRep h
      simp only [Affine.Point.xRep_neg, threePoint_xRep, Matrix.vecCons_inj] at hr
      exact hr.1
  · intro H
    let _ : Finite H.val := Nat.finite_of_card_ne_zero (by rw [H.property]; decide)
    let _ : Nontrivial H.val := Finite.one_lt_card_iff_nontrivial.mp (by rw [H.property]; decide)
    obtain ⟨Q, hQ⟩ := exists_ne (0 : H.val)
    let P : W.toAffine.Point := Q.val
    have hP : P ≠ 0 := fun h ↦ hQ (Subtype.ext h)
    have horder : addOrderOf P = 3 := by
      have hd := H.val.addOrderOf_dvd_natCard Q.property
      rw [H.property, Nat.dvd_prime Nat.prime_three] at hd
      exact hd.resolve_left (fun h ↦ hP (AddMonoid.addOrderOf_eq_one_iff.mp h))
    have hp : (3 : ℕ) • P = 0 := horder ▸ addOrderOf_nsmul_eq_zero P
    have hspan : AddSubgroup.zmultiples P = H.val :=
      AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr Q.property) (by
        rw [Nat.card_zmultiples, horder, H.property])
    obtain ⟨x, y, hxy, he⟩ : ∃ x y, ∃ h : W.toAffine.Nonsingular x y, P = .some x y h := by
      cases hP' : P with
      | zero => exact (hP hP').elim
      | some x y h => exact ⟨x, y, h, rfl⟩
    have hx : W.Ψ₃.IsRoot x := (isRoot_threeDivision_iff_nsmul_eq_zero hxy).mpr (he ▸ hp)
    refine ⟨⟨x, Multiset.mem_toFinset.mpr ((mem_roots (W.Ψ₃_ne_zero h3)).mpr hx)⟩, ?_⟩
    apply Subtype.ext
    change AddSubgroup.zmultiples (threePoint W x) = H.val
    have hxr : (threePoint W x).xRep = P.xRep := by rw [threePoint_xRep, he, Affine.Point.xRep_some]
    obtain h | h := Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr
    · rw [h, hspan]
    · rw [h, AddSubgroup.zmultiples_neg, hspan]

/-- The subgroup attached to a root is generated by either affine point above it. -/
theorem threeDivisionRootsEquivSubgroups_eq_zmultiples (W : WeierstrassCurve F) [W.IsElliptic]
    (h3 : (3 : F) ≠ 0) (x : ↥W.Ψ₃.roots.toFinset) {y : F}
    (h : W.toAffine.Nonsingular (x : F) y) :
    (threeDivisionRootsEquivSubgroups W h3 x).val =
      AddSubgroup.zmultiples (Affine.Point.some (x : F) y h) := by
  change AddSubgroup.zmultiples (threePoint W x) = _
  have hx : (threePoint W x).xRep = (Affine.Point.some (x : F) y h).xRep := by
    rw [threePoint_xRep, Affine.Point.xRep_some]
  rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hx with he | he
  · rw [he]
  · rw [he, AddSubgroup.zmultiples_neg]

/-- Over an algebraically closed field of characteristic other than three, the actual
geometric point group of every elliptic curve has exactly four order-three subgroups.
In particular this holds for an ordinary elliptic curve in characteristic two. -/
theorem card_geometricOrderThreeSubgroups (W : WeierstrassCurve F) [W.IsElliptic]
    (h3 : (3 : F) ≠ 0) : Nat.card {H : AddSubgroup W.toAffine.Point // Nat.card H = 3} = 4 := by
  classical
  rw [← Nat.card_congr (threeDivisionRootsEquivSubgroups W h3), Nat.card_eq_fintype_card,
    Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots (separable_threeDivision W h3)),
    ← (IsAlgClosed.splits W.Ψ₃).natDegree_eq_card_roots, W.natDegree_Ψ₃ h3]

/-- In characteristic two, every elliptic curve has four geometric subgroup lines at three. -/
theorem card_geometricOrderThreeSubgroups_charTwo [CharP F 2]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    Nat.card {H : AddSubgroup W.toAffine.Point // Nat.card H = 3} = 4 := by
  apply card_geometricOrderThreeSubgroups
  intro h
  have hd := (CharP.cast_eq_zero_iff F 2 3).mp h
  norm_num at hd

end NewmanParity
