module

public import NewmanParity.LevelThreeTateQuotient
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# The group law for the characteristic-two Tate point map

On a source chord `y = m x + c`, the intersection cubic has coefficients
`A = m² + m`, `B = b m + c`, and `C = c² + b c`. Its images lie on the target
chord of slope `m + b B / C`. Vieta gives the third target abscissa, with
multiplicity. A translation avoiding finitely many exceptional fibres extends
the resulting addition formula to all geometric points.
-/

public section

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2]

local macro "ring_char_two" : tactic => `(tactic| (ring_nf <;> reduce_mod_char! <;> ring))

private def chordA (m : F) : F := m ^ 2 + m
private def chordB (b m c : F) : F := b * m + c
private def chordC (b c : F) : F := c ^ 2 + b * c

private theorem tate_equation_chord {b m c x : F}
    (h : (levelThreeTateCurve b).toAffine.Equation x (m * x + c)) :
    x ^ 3 + chordA m * x ^ 2 + chordB b m c * x + chordC b c = 0 := by
  have he := (levelThreeTateCurve_equation b x (m * x + c)).mp h
  unfold chordA chordB chordC
  linear_combination (norm := ring_char_two) he

private theorem tate_chord_vieta {b m c x y z : F} (hxy : x ≠ y)
    (hz : z = chordA m + x + y)
    (hₓ : x ^ 3 + chordA m * x ^ 2 + chordB b m c * x + chordC b c = 0)
    (hᵧ : y ^ 3 + chordA m * y ^ 2 + chordB b m c * y + chordC b c = 0) :
    chordB b m c = x * y + x * z + y * z ∧ chordC b c = x * y * z := by
  have hxy' : x + y ≠ 0 := by
    intro he
    apply hxy
    linear_combination (norm := ring_char_two) he
  have hB : chordB b m c = x * y + x * z + y * z := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (x + y) * (chordB b m c - (x * y + x * z + y * z)) = 0 by
      rw [hz]
      linear_combination (norm := ring_char_two) hₓ + hᵧ)).resolve_left hxy'
  refine ⟨hB, ?_⟩
  rw [hz] at hB ⊢
  linear_combination (norm := ring_char_two) hₓ - x * hB

private def chordDelta (b m c : F) : F := b * chordB b m c / chordC b c

private theorem tate_quotient_chord_y {b m c x : F} (hx : x ≠ 0)
    (hC : chordC b c ≠ 0)
    (h : x ^ 3 + chordA m * x ^ 2 + chordB b m c * x + chordC b c = 0) :
    levelThreeTateQuotientY b x (m * x + c) =
      (m + chordDelta b m c) * levelThreeTateQuotientX b x +
        (c + chordDelta b m c * chordA m + b ^ 3 / chordC b c) := by
  rw [levelThreeTateQuotientX_def, levelThreeTateQuotientY_def]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show x ^ 3 * (_ - _) = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
  calc
    _ = (chordDelta b m c * x + b ^ 3 / chordC b c) *
        (x ^ 3 + chordA m * x ^ 2 + chordB b m c * x + chordC b c) := by
      unfold chordDelta chordA chordB chordC at *
      rw [show c ^ 2 + b * c = c * (b + c) by ring] at hC ⊢
      obtain ⟨hc, hbc⟩ := mul_ne_zero_iff.mp hC
      field_simp
      ring_char_two
    _ = 0 := by rw [h, mul_zero]

private theorem tate_quotient_chord_x_sum {b m c x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hs : z = chordA m + x + y)
    (hB : chordB b m c = x * y + x * z + y * z) (hC : chordC b c = x * y * z) :
    levelThreeTateQuotientX b x + levelThreeTateQuotientX b y + levelThreeTateQuotientX b z =
      (m + chordDelta b m c) ^ 2 + (m + chordDelta b m c) := by
  have hδ : chordDelta b m c = b / x + b / y + b / z := by
    rw [chordDelta, hB, hC]
    field_simp
    ring
  have hX (v : F) : levelThreeTateQuotientX b v = v + b / v + (b / v) ^ 2 := by
    rw [levelThreeTateQuotientX_def, div_pow]
  simp only [hX, hδ]
  have hsum : x + y + z = m ^ 2 + m := by
    unfold chordA at hs
    linear_combination (norm := ring_char_two) hs
  linear_combination (norm := ring_char_two) hsum

omit [CharP F 2] in
private theorem point_some_exists_eq_of_coords {W : WeierstrassCurve F}
    {x y u v : F} (h : W.toAffine.Nonsingular x y) (hx : x = u) (hy : y = v) :
    ∃ h' : W.toAffine.Nonsingular u v, Affine.Point.some x y h = .some u v h' := by
  subst u v
  exact ⟨h, rfl⟩

variable [DecidableEq F]

omit [CharP F 2] [DecidableEq F] in
private theorem eq_line_at_secant {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    let m := (y₁ - y₂) / (x₁ - x₂)
    let c := y₁ - m * x₁
    y₁ = m * x₁ + c ∧ y₂ = m * x₂ + c := by
  dsimp
  constructor
  · ring
  · field_simp
    ring

private theorem secant_neg_add {W : WeierstrassCurve F} [W.IsElliptic]
    (ha₁ : W.a₁ = 1) (ha₂ : W.a₂ = 0) {x₁ x₂ y₁ y₂ m c : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) (hy₁ : y₁ = m * x₁ + c) (hy₂ : y₂ = m * x₂ + c) :
    ∃ h : W.toAffine.Nonsingular (chordA m + x₁ + x₂) (m * (chordA m + x₁ + x₂) + c),
      -(Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some _ _ h := by
  have hslope : W.toAffine.slope x₁ x₂ y₁ y₂ = m := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx), hy₁, hy₂]
    ring
  have habscissa : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) =
      chordA m + x₁ + x₂ := by
    rw [Affine.addX, hslope, chordA]
    change m ^ 2 + W.a₁ * m - W.a₂ - x₁ - x₂ = _
    rw [ha₁, ha₂]
    ring_char_two
  have hordinate : W.toAffine.negAddY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) =
      m * (chordA m + x₁ + x₂) + c := by
    rw [Affine.negAddY, habscissa, hslope, hy₁]
    ring
  obtain ⟨h, he⟩ := point_some_exists_eq_of_coords
    (Affine.nonsingular_negAdd h₁ h₂ fun hxy ↦ hx hxy.left) habscissa hordinate
  exact ⟨h, by rw [Affine.Point.add_of_X_ne' hx, neg_neg]; exact he⟩

variable {b : F} [(levelThreeTateCurve b).IsElliptic] [(levelThreeTateTarget b).IsElliptic]

omit [(levelThreeTateCurve b).IsElliptic] in
/-- The normalized Tate map respects negation. -/
theorem levelThreeTateQuotientMap_neg (P : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientMap (-P) = -levelThreeTateQuotientMap P := by
  cases P with
  | zero => simp only [← Affine.Point.zero_def, neg_zero, levelThreeTateQuotientMap_zero]
  | some x y h =>
    by_cases hx : x = 0
    · have hq := (levelThreeTateQuotientMap_some_eq_zero_iff h).mpr hx
      rw [Affine.Point.neg_some, hq, neg_zero, levelThreeTateQuotientMap_some_eq_zero_iff]
      exact hx
    · rw [Affine.Point.neg_some, levelThreeTateQuotientMap_some _ hx,
        levelThreeTateQuotientMap_some h hx, Affine.Point.neg_some, Affine.Point.some.injEq]
      constructor
      · rfl
      · simp only [Affine.negY, levelThreeTateCurve_def, levelThreeTateTarget_def,
          levelThreeTateQuotientX_def, levelThreeTateQuotientY_def]
        change (1 + b / x ^ 2) * (-y - 1 * x - b) + b / x + b ^ 3 / x ^ 3 =
          -((1 + b / x ^ 2) * y + b / x + b ^ 3 / x ^ 3) -
            1 * (x + b / x + b ^ 2 / x ^ 2) - b
        field_simp
        ring_char_two

private theorem tate_quotient_add_of_secant
    (P Q : (levelThreeTateCurve b).toAffine.Point)
    (hP : levelThreeTateQuotientMap P ≠ 0)
    (hQ : levelThreeTateQuotientMap Q ≠ 0)
    (hPQ : levelThreeTateQuotientMap (P + Q) ≠ 0)
    (hX : (levelThreeTateQuotientMap P).xRep ≠ (levelThreeTateQuotientMap Q).xRep) :
    levelThreeTateQuotientMap (P + Q) =
      levelThreeTateQuotientMap P + levelThreeTateQuotientMap Q := by
  cases P with
  | zero => exact (hP levelThreeTateQuotientMap_zero).elim
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (hQ levelThreeTateQuotientMap_zero).elim
    | some x₂ y₂ h₂ =>
      have hx₁ : x₁ ≠ 0 := fun he ↦ hP ((levelThreeTateQuotientMap_some_eq_zero_iff h₁).mpr he)
      have hx₂ : x₂ ≠ 0 := fun he ↦ hQ ((levelThreeTateQuotientMap_some_eq_zero_iff h₂).mpr he)
      have hx : x₁ ≠ x₂ := by
        intro he
        apply hX
        rw [levelThreeTateQuotientMap_some h₁ hx₁, levelThreeTateQuotientMap_some h₂ hx₂,
          Affine.Point.xRep_some, Affine.Point.xRep_some, he]
      let m := (y₁ - y₂) / (x₁ - x₂)
      let c := y₁ - m * x₁
      obtain ⟨hy₁, hy₂⟩ := eq_line_at_secant (y₁ := y₁) (y₂ := y₂) hx
      change y₁ = m * x₁ + c at hy₁
      change y₂ = m * x₂ + c at hy₂
      let z := chordA m + x₁ + x₂
      obtain ⟨h₃, hneg⟩ := secant_neg_add
        (show (levelThreeTateCurve b).a₁ = 1 by rw [levelThreeTateCurve_def])
        (show (levelThreeTateCurve b).a₂ = 0 by rw [levelThreeTateCurve_def]) h₁ h₂ hx hy₁ hy₂
      have hx₃ : z ≠ 0 := by
        intro he
        apply hPQ
        apply neg_eq_zero.mp
        rw [← levelThreeTateQuotientMap_neg, hneg]
        exact (levelThreeTateQuotientMap_some_eq_zero_iff h₃).mpr he
      have hC₁ := tate_equation_chord (b := b) (x := x₁) (m := m) (c := c) (hy₁ ▸ h₁.1)
      have hC₂ := tate_equation_chord (b := b) (x := x₂) (m := m) (c := c) (hy₂ ▸ h₂.1)
      obtain ⟨hB, hC⟩ := tate_chord_vieta hx (show z = chordA m + x₁ + x₂ from rfl) hC₁ hC₂
      have hC₀ : chordC b c ≠ 0 := hC ▸ mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃
      have hC₃ := tate_equation_chord (b := b) (x := z) (m := m) (c := c) h₃.1
      let m' := m + chordDelta b m c
      let c' := c + chordDelta b m c * chordA m + b ^ 3 / chordC b c
      let X₁ := levelThreeTateQuotientX b x₁
      let X₂ := levelThreeTateQuotientX b x₂
      let X₃ := levelThreeTateQuotientX b z
      have hX₁₂ : X₁ ≠ X₂ := by
        intro he
        apply hX
        rw [levelThreeTateQuotientMap_some h₁ hx₁, levelThreeTateQuotientMap_some h₂ hx₂,
          Affine.Point.xRep_some, Affine.Point.xRep_some]
        exact congrArg (fun u : F ↦ ![u, 1]) he
      have hY₁ : levelThreeTateQuotientY b x₁ y₁ = m' * X₁ + c' := by
        rw [hy₁]
        exact tate_quotient_chord_y hx₁ hC₀ hC₁
      have hY₂ : levelThreeTateQuotientY b x₂ y₂ = m' * X₂ + c' := by
        rw [hy₂]
        exact tate_quotient_chord_y hx₂ hC₀ hC₂
      have hY₃ : levelThreeTateQuotientY b z (m * z + c) = m' * X₃ + c' :=
        tate_quotient_chord_y hx₃ hC₀ hC₃
      have hX₃ : X₃ = chordA m' + X₁ + X₂ := by
        have hsum : X₁ + X₂ + X₃ = chordA m' :=
          tate_quotient_chord_x_sum hx₁ hx₂ hx₃ rfl hB hC
        linear_combination (norm := ring_char_two) hsum
      apply neg_injective
      rw [← levelThreeTateQuotientMap_neg, hneg, levelThreeTateQuotientMap_some h₃ hx₃,
        levelThreeTateQuotientMap_some h₁ hx₁, levelThreeTateQuotientMap_some h₂ hx₂]
      obtain ⟨h', he'⟩ := secant_neg_add
        (show (levelThreeTateTarget b).a₁ = 1 by rw [levelThreeTateTarget_def])
        (show (levelThreeTateTarget b).a₂ = 0 by rw [levelThreeTateTarget_def])
        (levelThreeTateQuotient_nonsingular x₁ y₁ hx₁ h₁)
        (levelThreeTateQuotient_nonsingular x₂ y₂ hx₂ h₂) hX₁₂ hY₁ hY₂
      rw [he', Affine.Point.some.injEq]
      exact ⟨hX₃, by rw [hY₃, hX₃]⟩

variable [IsAlgClosed F]

omit [DecidableEq F] [(levelThreeTateTarget b).IsElliptic] in
private theorem infinite_levelThreeTatePoints :
    Infinite (levelThreeTateCurve b).toAffine.Point := by
  refine Infinite.of_surjective (fun P : (levelThreeTateCurve b).toAffine.Point ↦ P.xRep 0) ?_
  intro x
  let f : F[X] := X ^ 2 + C (x + b) * X + C (x ^ 3)
  have hdeg : f.degree = 2 := by
    dsimp only [f]
    compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  have h : (levelThreeTateCurve b).toAffine.Nonsingular x y := by
    apply Affine.equation_iff_nonsingular.mp
    apply (levelThreeTateCurve_equation b x y).mpr
    simpa only [f, IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hy
  exact ⟨.some x y h, by rfl⟩

private theorem finite_levelThreeTateQuotientXRep_fibre
    (hb : b ≠ 0) (h₁ : b + 1 ≠ 0) (v : Fin 2 → F) :
    {P | (levelThreeTateQuotientMap (b := b) P).xRep = v}.Finite := by
  let q := levelThreeTateQuotientMap (b := b)
  have hf (T : (levelThreeTateTarget b).toAffine.Point) : {P | q P = T}.Finite := by
    apply Set.finite_coe_iff.mp
    apply Nat.finite_of_card_ne_zero
    change Nat.card {P // levelThreeTateQuotientMap P = T} ≠ 0
    rw [card_levelThreeTateQuotientMap_fiber hb h₁ T]
    decide
  let S := {P | (q P).xRep = v}
  change S.Finite
  by_cases hS : S.Nonempty
  · obtain ⟨P, hP⟩ := hS
    exact ((hf (q P)).union (hf (-q P))).subset (fun Q hQ ↦
      Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (hQ.trans hP.symm))
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact Set.finite_empty

/-- The explicit Tate quotient point map preserves addition.
The secant calculation applies after avoiding finitely many translates of
fibres of the quotient abscissa. The cases involving the kernel use the
actual coset-fibre theorem. -/
theorem levelThreeTateQuotientMap_add (hb : b ≠ 0) (h₁ : b + 1 ≠ 0)
    (P Q : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientMap (P + Q) =
      levelThreeTateQuotientMap P + levelThreeTateQuotientMap Q := by
  let q := levelThreeTateQuotientMap (b := b)
  change q (P + Q) = q P + q Q
  by_cases hP : q P = 0
  · have he : q (P + Q) = q Q := (levelThreeTateQuotientMap_eq_iff_sub_mem hb h₁ (P + Q) Q).mpr
      (by rw [add_sub_cancel_right]; exact levelThreeTateQuotientMap_eq_zero_iff.mp hP)
    rw [he, hP, zero_add]
  by_cases hQ : q Q = 0
  · have he : q (P + Q) = q P := (levelThreeTateQuotientMap_eq_iff_sub_mem hb h₁ (P + Q) P).mpr
      (by rw [add_comm P Q, add_sub_cancel_right]
          exact levelThreeTateQuotientMap_eq_zero_iff.mp hQ)
    rw [he, hQ, add_zero]
  by_cases hPQ : q (P + Q) = 0
  · have he : q P = q (-Q) := (levelThreeTateQuotientMap_eq_iff_sub_mem hb h₁ P (-Q)).mpr
      (by rw [sub_neg_eq_add]; exact levelThreeTateQuotientMap_eq_zero_iff.mp hPQ)
    have hen : q (-Q) = -q Q := levelThreeTateQuotientMap_neg Q
    rw [hPQ, he, hen, neg_add_cancel]
  let : Infinite (levelThreeTateCurve b).toAffine.Point := infinite_levelThreeTatePoints
  let v₀ := (0 : (levelThreeTateTarget b).toAffine.Point).xRep
  have hF (A : (levelThreeTateCurve b).toAffine.Point) (v : Fin 2 → F) :
      {R | (q (A + R)).xRep = v}.Finite :=
    (finite_levelThreeTateQuotientXRep_fibre hb h₁ v).preimage
      (fun _ _ _ _ he ↦ add_left_cancel he)
  have hfinite := (((((hF 0 v₀).union (hF Q v₀)).union (hF (P + Q) v₀)).union
    (hF 0 (q Q).xRep)).union (hF Q (q P).xRep)).union (hF 0 (q (P + Q)).xRep)
  obtain ⟨R, hR⟩ := hfinite.exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, zero_add] at hR
  obtain ⟨⟨⟨⟨⟨hR₀, hQR₀⟩, hPQR₀⟩, hRQ⟩, hQRP⟩, hRPQ⟩ := hR
  have hnz {A : (levelThreeTateCurve b).toAffine.Point} (he : (q A).xRep ≠ v₀) :
      q A ≠ 0 := fun hz ↦ he (congrArg Affine.Point.xRep hz)
  have h₁R : q (Q + R) = q Q + q R :=
    tate_quotient_add_of_secant Q R hQ (hnz hR₀) (hnz hQR₀) (Ne.symm hRQ)
  have h₂R : q (P + (Q + R)) = q P + q (Q + R) :=
    tate_quotient_add_of_secant P (Q + R) hP (hnz hQR₀)
      (add_assoc P Q R ▸ hnz hPQR₀) (Ne.symm hQRP)
  have h₃R : q ((P + Q) + R) = q (P + Q) + q R :=
    tate_quotient_add_of_secant (P + Q) R hPQ (hnz hR₀) (hnz hPQR₀) (Ne.symm hRPQ)
  apply add_right_cancel (b := q R)
  rw [← h₃R, add_assoc, h₂R, h₁R, ← add_assoc]

/-- The morphism of geometric point groups given by the explicit Tate formulas. -/
def levelThreeTateQuotientHom (hb : b ≠ 0) (h₁ : b + 1 ≠ 0) :
    (levelThreeTateCurve b).toAffine.Point →+ (levelThreeTateTarget b).toAffine.Point where
  toFun := levelThreeTateQuotientMap
  map_zero' := levelThreeTateQuotientMap_zero
  map_add' := levelThreeTateQuotientMap_add hb h₁

/-- The additive Tate map has the already specified rational affine formulas. -/
theorem levelThreeTateQuotientHom_apply (hb : b ≠ 0) (h₁ : b + 1 ≠ 0)
    (P : (levelThreeTateCurve b).toAffine.Point) :
    levelThreeTateQuotientHom hb h₁ P = levelThreeTateQuotientMap P := by
  unfold levelThreeTateQuotientHom
  rfl

end NewmanParity
