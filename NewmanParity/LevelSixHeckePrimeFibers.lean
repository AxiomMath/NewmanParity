module

public import NewmanParity.LevelSixHeckePrimeCosets
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.Prime.Lemmas

/-!
# Local multiplicities in the reverse prime correspondence

A reverse matrix is admissible precisely when every coefficient of its raw image is divisible by
`p²`: only then can its image be divided by `p²` to recover a form of the
original discriminant. At a `p`-primitive target of discriminant divisible
by `p²`, exactly one line is admissible. At a target with all coefficients divisible by `p`,
admissibility is the isotropic-line condition on the form divided by `p`.
-/

public section

open Matrix

namespace NewmanParity

namespace CMFormCoefficients

/-- An integer is a divisor of the content if it divides every coefficient. -/
@[expose] def HasContent (Q : CMFormCoefficients ℤ) (s : ℤ) : Prop :=
  s ∣ Q.a ∧ s ∣ Q.b ∧ s ∣ Q.c

instance (Q : CMFormCoefficients ℤ) (s : ℤ) : Decidable (Q.HasContent s) := by
  unfold HasContent
  infer_instance

/-- Substitute the adjugate of the line representative, testing divisibility
of the resulting integral form before dividing any coefficient. -/
@[expose] def primeReverseAdmissible {p : ℕ} (Q : CMFormCoefficients ℤ)
    (t : Option (ZMod p)) : Prop :=
  (Q.substitute (levelSixHeckePrimeRepresentative p t).matrix.adjugate).HasContent ((p : ℤ) ^ 2)

/-- The affine polynomial on the line spanned by `(-t, 1)`. -/
@[expose] def onAffineLine {R : Type*} [CommRing R] (Q : CMFormCoefficients R) (t : R) : R :=
  Q.a * t ^ 2 - Q.b * t + Q.c

private theorem prime_dvd_sq_dvd_iff {p : ℕ} (hp : p.Prime) (z : ℤ) :
    (p : ℤ) ^ 2 ∣ (p : ℤ) * z ↔ (p : ℤ) ∣ z := by
  rw [pow_two, mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)]

@[simp] theorem primeReverseAdmissible_none {p : ℕ} (hp : p.Prime) (Q : CMFormCoefficients ℤ) :
    Q.primeReverseAdmissible (none : Option (ZMod p)) ↔
      (p : ℤ) ^ 2 ∣ Q.a ∧ (p : ℤ) ∣ Q.b := by
  unfold primeReverseAdmissible HasContent levelSixHeckePrimeRepresentative
  rw [Matrix.adjugate_fin_two_of]
  simp only [substitute, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', neg_zero, one_pow, zero_pow two_ne_zero, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  simp only [one_mul, dvd_mul_left, and_true]
  rw [mul_comm Q.b, prime_dvd_sq_dvd_iff hp]

@[simp] theorem primeReverseAdmissible_some {p : ℕ} (hp : p.Prime) (Q : CMFormCoefficients ℤ)
    (t : ZMod p) : Q.primeReverseAdmissible (some t) ↔
      (p : ℤ) ∣ Q.b - 2 * Q.a * (t.val : ℤ) ∧
        (p : ℤ) ^ 2 ∣ Q.onAffineLine (t.val : ℤ) := by
  unfold primeReverseAdmissible HasContent levelSixHeckePrimeRepresentative
  rw [Matrix.adjugate_fin_two_of, neg_zero]
  have hB : (Q.substitute (!![(p : ℤ), -(t.val : ℤ); 0, 1])).b =
      (p : ℤ) * (Q.b - 2 * Q.a * (t.val : ℤ)) := by simp [substitute]; ring
  have hC : (Q.substitute (!![(p : ℤ), -(t.val : ℤ); 0, 1])).c =
      Q.onAffineLine (t.val : ℤ) := by
    simp [substitute, onAffineLine, sub_eq_add_neg]
  rw [hB, prime_dvd_sq_dvd_iff hp, hC]
  exact and_iff_right (by simp [substitute])

private theorem card_of_unique_predicate {α : Type*} {P : α → Prop} (x : α)
    (hx : ∀ y, P y ↔ y = x) : Nat.card {y // P y} = 1 := by
  let : Subsingleton {y // P y} := ⟨fun a b ↦
    Subtype.ext (((hx a.val).mp a.property).trans ((hx b.val).mp b.property).symm)⟩
  exact Nat.card_of_subsingleton ⟨x, (hx x).mpr rfl⟩

private theorem intCast_four_ne_zero {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) :
    (4 : ZMod p) ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp₂
      ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  simpa only [show (4 : ZMod p) = 2 * 2 by norm_num] using mul_ne_zero h₂ h₂

/-- A `p`-primitive form with discriminant divisible by `p²` has exactly one
admissible reverse matrix. This uses `p²` integrality, not merely reduction mod `p`. -/
theorem card_primeReverseAdmissible_primitive {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) (hdisc : (p : ℤ) ^ 2 ∣ Q.discriminant)
    (hprim : ¬ Q.HasContent p) :
    Nat.card {t : Option (ZMod p) // Q.primeReverseAdmissible t} = 1 := by
  have hp : p.Prime := Fact.out
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have hred : b ^ 2 - 4 * a * c = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self _ two_ne_zero).trans hdisc)
    simpa [discriminant, a, b, c] using hh
  have hfour : (4 : ZMod p) ≠ 0 := intCast_four_ne_zero hp₂
  by_cases ha : a = 0
  · have hb : b = 0 := by simpa [ha, sq_eq_zero_iff] using hred
    have hc : c ≠ 0 := fun hc ↦ hprim
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc⟩
    have hB : (p : ℤ) ∣ Q.b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    have hA : (p : ℤ) ^ 2 ∣ Q.a := by
      have hn : ¬ (p : ℤ) ∣ 4 * Q.c := fun h ↦
        (mul_ne_zero hfour hc) (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
      apply hpi.pow_dvd_of_dvd_mul_right 2 hn
      have H := dvd_sub (pow_dvd_pow_of_dvd hB 2) hdisc
      rwa [discriminant, sub_sub_cancel, mul_comm 4 Q.a, mul_assoc] at H
    apply card_of_unique_predicate none
    intro t
    cases t with
    | none => simp [hp, hA, hB]
    | some t =>
      simp only [primeReverseAdmissible_some hp, reduceCtorEq, iff_false]
      intro h
      have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((dvd_pow_self _ two_ne_zero).trans h.2)
      have ht' : a * t ^ 2 - b * t + c = 0 := by
        simpa [onAffineLine, a, b, c, ZMod.natCast_val] using ht
      exact hc (by simpa [ha, hb] using ht')
  · have htwo : (2 : ZMod p) ≠ 0 := fun h ↦ hfour (by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num, h, zero_mul])
    have hden : 2 * a ≠ 0 := mul_ne_zero htwo ha
    apply card_of_unique_predicate (some (b / (2 * a)))
    intro t
    cases t with
    | none =>
      simp only [primeReverseAdmissible_none hp, reduceCtorEq, iff_false]
      exact fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((dvd_pow_self _ two_ne_zero).trans h.1))
    | some t =>
      have hd' : (p : ℤ) ∣ Q.b - 2 * Q.a * (t.val : ℤ) ↔ t = b / (2 * a) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id]
        change b - 2 * a * t = 0 ↔ _
        rw [sub_eq_zero, eq_div_iff hden, mul_comm t, eq_comm]
      simp only [primeReverseAdmissible_some hp, Option.some.injEq, ← hd']
      refine and_iff_left_of_imp fun h ↦ ?_
      have hn : ¬ (p : ℤ) ∣ 4 * Q.a := fun h ↦
        (mul_ne_zero hfour ha) (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
      apply hpi.pow_dvd_of_dvd_mul_left 2 hn
      have H := dvd_sub (pow_dvd_pow_of_dvd h 2) hdisc
      convert H using 1
      simp only [discriminant, onAffineLine]
      ring

/-- Isotropy of a reduced form on the prime correspondence line. -/
@[expose] def primeIsotropic {p : ℕ} (Q : CMFormCoefficients ℤ) : Option (ZMod p) → Prop
  | none => (Q.a : ZMod p) = 0
  | some t => (Q.a : ZMod p) * t ^ 2 - (Q.b : ZMod p) * t + (Q.c : ZMod p) = 0

/-- When one factor `p` is already in the form, the reverse criterion is exactly
isotropy of the quotient form, whether or not that form has further content. -/
theorem primeReverseAdmissible_scale_iff {p : ℕ} [Fact p.Prime] (Q : CMFormCoefficients ℤ)
    (t : Option (ZMod p)) :
    (Q.scale (p : ℤ)).primeReverseAdmissible t ↔ Q.primeIsotropic t := by
  have hp : p.Prime := Fact.out
  cases t with
  | none =>
    simp [primeReverseAdmissible_none hp, scale, primeIsotropic, prime_dvd_sq_dvd_iff hp,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  | some t =>
    rw [primeReverseAdmissible_some hp]
    have hb : (Q.scale (p : ℤ)).b - 2 * (Q.scale (p : ℤ)).a * (t.val : ℤ) =
        (p : ℤ) * (Q.b - 2 * Q.a * (t.val : ℤ)) := by simp only [scale]; ring
    have hc : (Q.scale (p : ℤ)).onAffineLine (t.val : ℤ) =
        (p : ℤ) * Q.onAffineLine (t.val : ℤ) := by simp only [scale, onAffineLine]; ring
    rw [hb, hc, prime_dvd_sq_dvd_iff hp, and_iff_right (dvd_mul_right _ _)]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [primeIsotropic, onAffineLine, ZMod.natCast_val, ZMod.cast_id]

private theorem discriminant_cast {p : ℕ} (Q : CMFormCoefficients ℤ) :
    (Q.discriminant : ZMod p) = (Q.b : ZMod p) ^ 2 - 4 * (Q.a : ZMod p) * (Q.c : ZMod p) := by
  unfold discriminant
  push_cast
  rfl

private theorem card_isotropic_quad {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) (ha : (Q.a : ZMod p) ≠ 0) :
    (Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} : ℤ) =
      1 + legendreSym p Q.discriminant := by
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have htwo : (2 : ZMod p) ≠ 0 := fun h ↦ intCast_four_ne_zero hp₂ (by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num, h, zero_mul])
  have hden : 2 * a ≠ 0 := mul_ne_zero htwo ha
  have heq (x : ZMod p) : Q.primeIsotropic (some x) ↔ (2 * a * x - b) ^ 2 = Q.discriminant := by
    change a * x ^ 2 - b * x + c = 0 ↔ _
    rw [discriminant_cast]
    change _ ↔ (2 * a * x - b) ^ 2 = b ^ 2 - 4 * a * c
    have hmul : 4 * a ≠ 0 := mul_ne_zero (intCast_four_ne_zero hp₂) ha
    constructor
    · intro h
      linear_combination 4 * a * h
    · intro h
      apply mul_left_cancel₀ hmul
      linear_combination h
  let e₁ : {t : Option (ZMod p) // Q.primeIsotropic t} ≃
      {x : ZMod p // Q.primeIsotropic (some x)} :=
    { toFun := fun ⟨t, h⟩ ↦ match t with
        | none => (ha h).elim
        | some x => ⟨x, h⟩
      invFun := fun ⟨x, h⟩ ↦ ⟨some x, h⟩
      left_inv := by
        rintro ⟨t, h⟩
        cases t with
        | none => exact (ha h).elim
        | some x => rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {x : ZMod p // Q.primeIsotropic (some x)} ≃
      {y : ZMod p // y ^ 2 = (Q.discriminant : ZMod p)} :=
    { toFun := fun ⟨x, h⟩ ↦ ⟨2 * a * x - b, (heq x).mp h⟩
      invFun := fun ⟨y, h⟩ ↦ ⟨(y + b) / (2 * a), (heq _).mpr (by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden, add_sub_cancel_right]; exact h)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        dsimp only
        rw [sub_add_cancel, mul_div_cancel_left₀ _ hden]
      right_inv := by
        intro y
        apply Subtype.ext
        dsimp only
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden, add_sub_cancel_right] }
  rw [Nat.card_congr (e₁.trans e₂)]
  rw [Nat.card_eq_fintype_card]
  change (Fintype.card ({y : ZMod p | y ^ 2 = (Q.discriminant : ZMod p)} : Set (ZMod p)) : ℤ) = _
  rw [← Set.toFinset_card, add_comm]
  exact legendreSym.card_sqrts p hp₂ Q.discriminant

private theorem card_eq_two_of_iff {α : Type*} {P : α → Prop} (x y : α) (hne : x ≠ y)
    (hxy : ∀ z, P z ↔ z = x ∨ z = y) : Nat.card {z // P z} = 2 := by
  let f : Bool → {z // P z} := fun b ↦ if b then ⟨y, (hxy _).mpr (Or.inr rfl)⟩
    else ⟨x, (hxy _).mpr (Or.inl rfl)⟩
  let e := Equiv.ofBijective f ⟨by
    intro a b h
    cases a <;> cases b <;> simp [f, hne, Ne.symm hne] at h ⊢, by
    rintro ⟨z, hz⟩
    rcases (hxy z).mp hz with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The isotropic projective-line count. The extra `p` is present exactly
when all three coefficients are zero modulo `p`. -/
theorem card_primeIsotropic {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) :
    (Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} : ℤ) =
      1 + legendreSym p Q.discriminant + (if Q.HasContent p then (p : ℤ) else 0) := by
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have hcontent : Q.HasContent p ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
    simp only [HasContent, ← ZMod.intCast_zmod_eq_zero_iff_dvd, a, b, c]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hl : legendreSym p Q.discriminant = 0 := by
        apply (legendreSym.eq_zero_iff p _).mpr
        rw [discriminant_cast]
        change b ^ 2 - 4 * a * c = 0
        simp [ha, hb]
      by_cases hc : c = 0
      · have hAll (t : Option (ZMod p)) : Q.primeIsotropic t := by
          cases t with
          | none => exact ha
          | some t => change a * t ^ 2 - b * t + c = 0; simp [ha, hb, hc]
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv hAll), Nat.card_eq_fintype_card]
        simp [hcontent, ha, hb, hc, hl, ZMod.card, add_comm]
      · have hOne : Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} = 1 := by
          apply card_of_unique_predicate none
          intro t
          cases t with
          | none => exact iff_of_true ha rfl
          | some t =>
            have hNo : ¬ Q.primeIsotropic (some t) := by
              change a * t ^ 2 - b * t + c ≠ 0
              simpa [ha, hb] using hc
            exact iff_of_false hNo (by simp)
        simp [hOne, hcontent, ha, hb, hc, hl]
    · have hl : legendreSym p Q.discriminant = 1 := by
        have hm : (Q.discriminant : ZMod p) = b ^ 2 := by
          rw [discriminant_cast]
          change b ^ 2 - 4 * a * c = b ^ 2
          simp [ha]
        apply (legendreSym.eq_one_iff p (by rw [hm]; exact pow_ne_zero _ hb)).mpr
        exact ⟨b, by simpa only [pow_two] using hm⟩
      have hTwo : Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} = 2 := by
        apply card_eq_two_of_iff none (some (c / b)) (by simp)
        intro t
        cases t with
        | none => exact iff_of_true ha (Or.inl rfl)
        | some t =>
          change a * t ^ 2 - b * t + c = 0 ↔ _
          simp only [ha, zero_mul, zero_sub, reduceCtorEq, Option.some.injEq, false_or]
          rw [neg_add_eq_sub, sub_eq_zero, eq_div_iff hb, mul_comm t, eq_comm]
      simp [hTwo, hcontent, ha, hb, hl]
  · simp [hcontent, ha, card_isotropic_quad hp₂ Q ha]

/-- For a form scaled by `p`, the reverse multiplicity is the Legendre term
plus one, with an additional `p` when its content is divisible by `p²`. -/
theorem card_primeReverseAdmissible_scale {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) :
    (Nat.card {t : Option (ZMod p) // (Q.scale (p : ℤ)).primeReverseAdmissible t} : ℤ) =
      1 + legendreSym p Q.discriminant + (if Q.HasContent p then (p : ℤ) else 0) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (Q.primeReverseAdmissible_scale_iff))]
  exact Q.card_primeIsotropic hp₂

end CMFormCoefficients

end NewmanParity
