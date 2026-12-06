import NewmanParity.LevelThreeGeometricQuotient
import NewmanParity.PolynomialConstruction
import Mathlib.Tactic.FieldSimp

/-!
# Pullback of the source and target root conditions to the actual markings

For each order-three subgroup of an ordinary characteristic-two curve, the two
cleared evaluations are the source and target root tests on its point quotient.
The gcd selects precisely the marks for which both tests hold.
-/

open Polynomial WeierstrassCurve

namespace NewmanParity

variable {F : Type*} [Field F] [CharP F 2] [DecidableEq F] [IsAlgClosed F]

omit [DecidableEq F] [IsAlgClosed F] in
/-- The target invariant separates marks in an ordinary source fibre:
the target-to-source quotient is the square of the marked coordinate. -/
theorem levelThreeTargetInvariant_injective_on_sourceFiber {j : F} (hj : j ≠ 0) :
    Function.Injective (fun t : {t : F // t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = j} ↦
      ((t : F) + 1) ^ 4 / (t : F)) := by
  have hformula (t : {t : F // t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = j}) :
      ((t : F) + 1) ^ 4 / (t : F) = j * (t : F) ^ 2 := by
    have ht := t.property.1
    calc
      _ = (((t : F) + 1) ^ 4 / (t : F) ^ 3) * (t : F) ^ 2 := by field_simp
      _ = _ := congrArg (fun a : F ↦ a * (t : F) ^ 2) t.property.2
  intro a b he
  apply Subtype.ext
  have hs : (a : F) ^ 2 = (b : F) ^ 2 := by
    apply mul_left_cancel₀ hj
    simpa only [hformula] using he
  apply sub_eq_zero.mp
  have h₂ : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hz : ((a : F) - (b : F)) ^ 2 = 0 := by
    linear_combination hs + ((b : F) ^ 2 - (a : F) * (b : F)) * h₂
  by_contra h
  exact pow_ne_zero _ h hz

omit [CharP F 2] [DecidableEq F] [IsAlgClosed F] in
/-- Away from zero the reciprocal cleared polynomial tests the source invariant. -/
theorem eval₂_reciprocalJPolynomial_eq_zero_iff_source_of_ne_zero
    (f : ZMod 2 →+* F) {t : F} (ht : t ≠ 0) {P : (ZMod 2)[X]} (hP : P.Monic) :
    (reciprocalJPolynomial P).eval₂ f t = 0 ↔ P.eval₂ f ((t + 1) ^ 4 / t ^ 3) = 0 := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_eq_zero_iff f t⁻¹ (4 * P.natDegree) (clearedJPolynomial P)
    (natDegree_clearedJPolynomial hP).le
  simp only [invOf_eq_inv, inv_inv, ← reciprocalJPolynomial_eq_reflect] at h
  rw [h, eval₂_clearedJPolynomial f (inv_ne_zero ht), mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero ht))]
  have hs : (t⁻¹ + 1) ^ 4 / t⁻¹ = (t + 1) ^ 4 / t ^ 3 := by
    field_simp
    rw [add_comm (1 : F)]
  rw [hs]

/-- Each actual order-three line on an ordinary elliptic curve yields a
surjective point quotient with precisely its coset fibres. The normalized gcd
selects this line exactly when both endpoint invariants are roots. -/
theorem exists_levelThreeSubgroupQuotient_root_criteria (W : WeierstrassCurve F)
    [W.IsElliptic] (hj : W.j ≠ 0)
    (H : {H : AddSubgroup W.toAffine.Point // Nat.card H = 3})
    (f : ZMod 2 →+* F) {P : (ZMod 2)[X]} (hP : P.Monic) :
    ∃ (b : F) (hb : b ≠ 0) (h₁ : b + 1 ≠ 0),
      letI := levelThreeTateCurve_isElliptic hb h₁
      letI := levelThreeTateTarget_isElliptic hb h₁
      ∃ e : (levelThreeTateCurve b).toAffine.Point ≃+ W.toAffine.Point,
      let V := levelThreeTateTarget b
      let q := (levelThreeTateQuotientHom (b := b) hb h₁).comp e.symm.toAddMonoidHom
      let t : F := levelThreeSubgroupsEquivSourceFiber W hj H
      q ∈ rationalHomSet F W V ∧ Function.Surjective q ∧ q.ker = H.val ∧
      V.j = (t + 1) ^ 4 / t ∧
      ((clearedJPolynomial P).eval₂ f t = 0 ↔ P.eval₂ f V.j = 0) ∧
      ((reciprocalJPolynomial P).eval₂ f t = 0 ↔ P.eval₂ f W.j = 0) ∧
      ((edgePolynomial P).eval₂ f t = 0 ↔ P.eval₂ f V.j = 0 ∧ P.eval₂ f W.j = 0) := by
  let t := levelThreeSubgroupsEquivSourceFiber W hj H
  let : Finite H.val := Nat.finite_of_card_ne_zero (by rw [H.property]; decide)
  let : Nontrivial H.val := Finite.one_lt_card_iff_nontrivial.mp (by rw [H.property]; decide)
  obtain ⟨B, hB⟩ := exists_ne (0 : H.val)
  let A : W.toAffine.Point := B.val
  have hA : A ≠ 0 := fun he ↦ hB (Subtype.ext he)
  have horder : addOrderOf A = 3 := by
    have hd := H.val.addOrderOf_dvd_natCard B.property
    rw [H.property, Nat.dvd_prime Nat.prime_three] at hd
    exact hd.resolve_left (fun he ↦ hA (AddMonoid.addOrderOf_eq_one_iff.mp he))
  have hspan : AddSubgroup.zmultiples A = H.val :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr B.property) (by
      rw [Nat.card_zmultiples, horder, H.property])
  obtain ⟨r, y, h, he⟩ : ∃ r y, ∃ h : W.toAffine.Nonsingular r y, A = .some r y h := by
    cases hA' : A with
    | zero => exact (hA hA').elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  rw [he] at horder hspan
  have hcoord : levelThreeMarkedCoordinate W r = (t : F) := by
    let K : {K : AddSubgroup W.toAffine.Point // Nat.card K = 3} :=
      ⟨AddSubgroup.zmultiples (Affine.Point.some r y h), by rw [Nat.card_zmultiples, horder]⟩
    have heq : K = H := Subtype.ext hspan
    unfold K at heq
    rw [← levelThreeSubgroupsEquivSourceFiber_apply_zmultiples W hj h horder, heq]
  obtain ⟨b, hb, h₁, e, _, hrat, hsurj, hker, hVj⟩ :=
    exists_levelThreeMarkedRationalIsogeny W hj h horder
  let : (levelThreeTateTarget b).IsElliptic := levelThreeTateTarget_isElliptic hb h₁
  let V := levelThreeTateTarget b
  change V.j = (levelThreeMarkedCoordinate W r + 1) ^ 4 / levelThreeMarkedCoordinate W r at hVj
  rw [hcoord] at hVj
  have htarget : (clearedJPolynomial P).eval₂ f (t : F) = 0 ↔ P.eval₂ f V.j = 0 := by
    rw [eval₂_clearedJPolynomial f t.property.1, ← hVj, mul_eq_zero,
      or_iff_right (pow_ne_zero _ t.property.1)]
  have hsource : (reciprocalJPolynomial P).eval₂ f (t : F) = 0 ↔ P.eval₂ f W.j = 0 := by
    rw [eval₂_reciprocalJPolynomial_eq_zero_iff_source_of_ne_zero f t.property.1 hP, t.property.2]
  refine ⟨b, hb, h₁, e, hrat, hsurj, ?_, hVj, htarget, hsource, ?_⟩
  · simpa only [hspan] using hker
  · rw [eval₂_edgePolynomial_eq_zero_iff, htarget, hsource]

end NewmanParity
