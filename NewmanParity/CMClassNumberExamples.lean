import NewmanParity.CMReducedForms
import Mathlib.Tactic.NormNum.Prime

/-!
# Class numbers for the sample discriminants

We enumerate reduced integral forms via a bounded pair `(a,b)`, recover `c`
from the discriminant, and transport the count to the maximal-order ideal
class group by the classification of reduced forms.
-/

open NumberField

namespace NewmanParity

private abbrev ReducedIndex (B : ℕ) := Fin B × Fin (2 * B + 1)

private def reducedA {B : ℕ} (p : ReducedIndex B) : ℤ := (p.1.val : ℤ) + 1
private def reducedB {B : ℕ} (p : ReducedIndex B) : ℤ := (p.2.val : ℤ) - B
private def reducedC (D : ℕ) {B : ℕ} (p : ReducedIndex B) : ℤ :=
  (reducedB p ^ 2 + D) / (4 * reducedA p)

private theorem reducedA_pos {B : ℕ} (p : ReducedIndex B) : 0 < reducedA p := by
  unfold reducedA
  omega

private def IsReducedIndex (D : ℕ) {B : ℕ} (p : ReducedIndex B) : Prop :=
  -reducedA p < reducedB p ∧ reducedB p ≤ reducedA p ∧ reducedA p ≤ reducedC D p ∧
    reducedB p ^ 2 - 4 * reducedA p * reducedC D p = -(D : ℤ)

private instance (D B : ℕ) (p : ReducedIndex B) : Decidable (IsReducedIndex D p) := by
  unfold IsReducedIndex
  infer_instance

private def reducedIndices (D B : ℕ) : Finset (ReducedIndex B) :=
  Finset.univ.filter (IsReducedIndex D)

private theorem mem_reducedIndices {D B : ℕ} {p : ReducedIndex B} :
    p ∈ reducedIndices D B ↔ IsReducedIndex D p := by
  simp only [reducedIndices, Finset.mem_filter, Finset.mem_univ, true_and]

private def formOfReducedIndex {D B : ℕ} (p : reducedIndices D B) :
    {Q : PositiveCMForm D // Q.IsReduced} :=
  let h := mem_reducedIndices.mp p.property
  ⟨⟨reducedA p.val, reducedB p.val, reducedC D p.val, reducedA_pos p.val, h.2.2.2⟩,
    h.1, h.2.1, h.2.2.1⟩

private theorem formOfReducedIndex_injective {D B : ℕ} :
    Function.Injective (formOfReducedIndex (D := D) (B := B)) := by
  intro p q h
  have ha := congrArg (fun x : {Q : PositiveCMForm D // Q.IsReduced} ↦ x.val.a) h
  have hb := congrArg (fun x : {Q : PositiveCMForm D // Q.IsReduced} ↦ x.val.b) h
  change reducedA p.val = reducedA q.val at ha
  change reducedB p.val = reducedB q.val at hb
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    unfold reducedA at ha
    omega
  · apply Fin.ext
    unfold reducedB at hb
    omega

private theorem formOfReducedIndex_surjective {D B : ℕ}
    (hB : (D : ℤ) < 3 * ((B : ℤ) + 1) ^ 2) :
    Function.Surjective (formOfReducedIndex (D := D) (B := B)) := by
  intro Q
  have hQ := Q.property
  let R := Q.val
  have ha : R.a ≤ B := by
    by_contra! h
    have h' : (B : ℤ) + 1 ≤ R.a := by omega
    have hlt := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ R.a + B + 1 by omega)
    nlinarith [R.three_mul_a_sq_le hQ]
  have ha0 := R.a_pos
  have hb1 : -R.a < R.b := hQ.1
  have hb2 : R.b ≤ R.a := hQ.2.1
  let p : ReducedIndex B := (⟨(R.a - 1).toNat, by omega⟩, ⟨(R.b + B).toNat, by omega⟩)
  have hap : reducedA p = R.a := by unfold reducedA; dsimp only [p]; omega
  have hbp : reducedB p = R.b := by unfold reducedB; dsimp only [p]; omega
  have hcp : reducedC D p = R.c := by
    rw [reducedC, hap, hbp, show R.b ^ 2 + D = R.c * (4 * R.a) by linarith [R.disc],
      Int.mul_ediv_cancel _ (show 4 * R.a ≠ 0 by omega)]
  have hp : p ∈ reducedIndices D B := mem_reducedIndices.mpr (by
    simp only [IsReducedIndex, hap, hbp, hcp]
    exact ⟨hQ.1, hQ.2.1, hQ.2.2, R.disc⟩)
  exact ⟨⟨p, hp⟩, Subtype.ext (PositiveCMForm.ext hap hbp hcp)⟩

private def circularIndices (D B : ℕ) : Finset (ReducedIndex B) :=
  (reducedIndices D B).filter (fun p ↦ reducedA p = reducedC D p)

private theorem cmClassNumber_eq_card_reducedIndices {D B : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (hB : (D : ℤ) < 3 * ((B : ℤ) + 1) ^ 2) (hc : circularIndices D B = ∅) :
    cmClassNumber D = (reducedIndices D B).card := by
  classical
  let Cl := ClassGroup (𝓞 (CMField D))
  let e := Equiv.ofBijective _ ⟨@formOfReducedIndex_injective D B,
    formOfReducedIndex_surjective hB⟩
  let f (Q : {Q : PositiveCMForm D // Q.IsReduced}) : Cl := Q.val.idealClass hd hD hsq
  have hstrict (Q : {Q : PositiveCMForm D // Q.IsReduced}) : Q.val.a < Q.val.c := by
    refine lt_of_le_of_ne Q.property.2.2 ?_
    obtain ⟨p, rfl⟩ := formOfReducedIndex_surjective hB Q
    intro h
    have hp : p.val ∈ circularIndices D B := Finset.mem_filter.mpr ⟨p.property, h⟩
    rw [hc] at hp
    exact Finset.notMem_empty _ hp
  have hinj : Function.Injective f := by
    intro Q R h
    exact Subtype.ext (PositiveCMForm.eq_of_isReduced_of_idealClass_eq hd hD hsq
      Q.property R.property (hstrict Q) (hstrict R) h)
  have he := Nat.card_congr (e.trans (Equiv.ofBijective f
    ⟨hinj, surjective_reducedPositiveCMForm_idealClass D hd hD hsq⟩))
  simpa only [cmClassNumber, NumberField.classNumber, Nat.card_eq_fintype_card, Fintype.card_coe]
    using he.symm

/-- The discriminant `-23` has exactly three maximal-order ideal classes. -/
theorem cmClassNumber_23 : cmClassNumber 23 = 3 :=
  (cmClassNumber_eq_card_reducedIndices (B := 2) (by decide) (by decide)
    (show Nat.Prime 23 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

/-- The discriminant `-47` has exactly five maximal-order ideal classes. -/
theorem cmClassNumber_47 : cmClassNumber 47 = 5 :=
  (cmClassNumber_eq_card_reducedIndices (B := 3) (by decide) (by decide)
    (show Nat.Prime 47 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

/-- The discriminant `-71` has exactly seven maximal-order ideal classes. -/
theorem cmClassNumber_71 : cmClassNumber 71 = 7 :=
  (cmClassNumber_eq_card_reducedIndices (B := 4) (by decide) (by decide)
    (show Nat.Prime 71 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

/-- The discriminant `-95` has exactly eight maximal-order ideal classes. -/
theorem cmClassNumber_95 : cmClassNumber 95 = 8 :=
  (cmClassNumber_eq_card_reducedIndices (B := 5) (by decide) (by decide)
    (Nat.squarefree_mul_iff.mpr ⟨(by decide : Nat.Coprime 5 19),
      (show Nat.Prime 5 by decide).squarefree, (show Nat.Prime 19 by decide).squarefree⟩) (by decide) (by decide)).trans (by decide)

/-- The discriminant `-167` has exactly eleven maximal-order ideal classes. -/
theorem cmClassNumber_167 : cmClassNumber 167 = 11 :=
  (cmClassNumber_eq_card_reducedIndices (B := 7) (by decide) (by decide)
    (show Nat.Prime 167 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

/-- The discriminant `-311` has exactly nineteen maximal-order ideal classes. -/
theorem cmClassNumber_311 : cmClassNumber 311 = 19 :=
  (cmClassNumber_eq_card_reducedIndices (B := 10) (by decide) (by decide)
    (show Nat.Prime 311 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

/-- The discriminant `-359` has exactly nineteen maximal-order ideal classes. -/
theorem cmClassNumber_359 : cmClassNumber 359 = 19 :=
  (cmClassNumber_eq_card_reducedIndices (B := 10) (by decide) (by decide)
    (show Nat.Prime 359 by norm_num).squarefree (by decide) (by decide)).trans (by decide)

end NewmanParity
