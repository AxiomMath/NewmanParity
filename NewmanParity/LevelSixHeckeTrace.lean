module

public import NewmanParity.LevelSixHeckeReciprocity
import all NewmanParity.LevelSixHeckeReciprocity
import all NewmanParity.LevelSixOrientedTraces
import NewmanParity.LevelSixStabilizers

/-!
# Good-prime geometric Hecke action on the CM trace

Adjugate reversal counts the actual determinant edges above each target.
The compulsory line accounts for discriminant `-d p²`, the Legendre term
comes from targets divisible by `p`, and the additional `p` lines occur
only when a target is divisible by `p²` (so that `p² ∣ d`).
-/

public section

open UpperHalfPlane
open scoped BigOperators MatrixGroups

namespace NewmanParity

/-- The trace of the actual determinant operator, with the extended projective
stabilizer weight at each CM orbit. -/
noncomputable def levelSixDeterminantWeightedTrace {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (f : ℂ → ℂ) : ℂ :=
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  ∑ x : LevelSixCMOrbit hd, levelSixDeterminantHecke hn f ((Quotient.out x).point hd) /
    levelSixCMOrbitStabilizerCard hd x

private theorem levelSixCMOrbitJ_out {d : ℕ} (hd : 0 < d) (x : LevelSixCMOrbit hd) :
    levelSixCMOrbitJ hd x = levelSixAnalyticJ ((Quotient.out x).point hd) :=
  (congrArg (levelSixCMOrbitJ hd) (Quotient.out_eq x)).symm.trans
    (levelSixCMOrbitJ_mk hd (Quotient.out x))

/-- A pointwise formula for the determinant operator passes to the actual weighted trace. -/
theorem levelSixDeterminantWeightedTrace_eq_weightedTrace_of_pointwise_eq {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (f g : ℂ → ℂ)
    (h : ∀ z, levelSixDeterminantHecke hn f z = g (levelSixAnalyticJ z)) :
    levelSixDeterminantWeightedTrace hd hn f = levelSixWeightedTrace hd g := by
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixDeterminantWeightedTrace levelSixWeightedTrace
  apply Finset.sum_congr rfl
  intro x _
  rw [h, levelSixCMOrbitJ_out]

private noncomputable def orientedVal {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) : ℂ :=
  levelSixAnalyticJ ((Quotient.out x).val.point hd)

private theorem orientedVal_mk {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) :
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q) =
      levelSixAnalyticJ (Q.val.point hd) := by
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd (Quotient.out x) Q).mp
    (Quotient.out_eq x)
  change levelSixAnalyticJ ((Quotient.out x).val.point hd) = _
  rw [hg, LevelSixCMForm.point_gammaTransform, ← levelSixGammaPerm_apply,
    levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)]

private noncomputable def orientedSum {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (F : LevelSixOrientedCMOrbit hd β → ℂ) : ℂ :=
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  ∑ x : LevelSixOrientedCMOrbit hd β, F x

private theorem orientedVal_eq_extended {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (x : LevelSixOrientedCMOrbit hd β) :
    levelSixCMOrbitJ hd (levelSixOrientedCMOrbit_toExtended hd β x) = orientedVal hd x := by
  refine Quotient.inductionOn x ?_
  intro Q
  change levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val) =
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q)
  rw [levelSixCMOrbitJ_mk, orientedVal_mk]

private theorem orientedSum_eq_weightedTrace {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    orientedSum hd β (fun x ↦ f (orientedVal hd x)) = levelSixWeightedTrace hd f := by
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  rw [← levelSixOrientedWeightedTrace_eq_extended hd hD β hβ f]
  unfold orientedSum levelSixOrientedWeightedTrace
  apply Finset.sum_congr rfl
  intro x _
  rw [orientedVal_eq_extended]
  have h : levelSixOrientedCMOrbitStabilizerCard hd β x = 1 := by
    refine Quotient.inductionOn x ?_
    intro Q
    exact card_levelSixOrdinaryCMStabilizer hd Q.val
  rw [h, Nat.cast_one, div_one]

private theorem weightedTraceDet_eq_orientedSum {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hD : d ≡ 23 [MOD 24]) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    levelSixDeterminantWeightedTrace hd hn f =
      orientedSum hd β (fun x ↦ levelSixDeterminantHecke hn f ((Quotient.out x).val.point hd)) := by
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixDeterminantWeightedTrace orientedSum
  symm
  apply Fintype.sum_equiv
    (Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β hβ))
  intro x
  let y := levelSixOrientedCMOrbit_toExtended hd β x
  have hy : (Quotient.mk (levelSixCMOrbitRel hd) (Quotient.out x).val :
      LevelSixCMOrbit hd) = y := by
    change levelSixOrientedCMOrbit_toExtended hd β
      (Quotient.mk (levelSixOrientedCMOrbitRel hd β) (Quotient.out x)) = _
    exact congrArg (levelSixOrientedCMOrbit_toExtended hd β) (Quotient.out_eq x)
  have h := Quotient.exact (hy.trans (Quotient.out_eq y).symm)
  obtain ⟨g, hg⟩ := (levelSixCMOrbitRel_iff hd _ _).mp h
  have hc : levelSixCMOrbitStabilizerCard hd y = 1 := by
    refine Quotient.inductionOn y ?_
    intro Q
    exact card_levelSixCMStabilizer_split hd hD Q
  change levelSixDeterminantHecke hn f ((Quotient.out x).val.point hd) =
    levelSixDeterminantHecke hn f ((Quotient.out y).point hd) / levelSixCMOrbitStabilizerCard hd y
  rw [hc, Nat.cast_one, div_one, ← hg, levelSixDeterminantHecke_invariant hn f g]

private theorem prime_reversal_trace_sum {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) (f : ℂ → ℂ) :
    orientedSum hd β (fun x ↦ levelSixDeterminantHecke hp.pos f ((Quotient.out x).val.point hd)) =
      orientedSum (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)
        (fun y ↦ (Nat.card (LevelSixHeckePrimeReverseFiber hd hp (β := β) y) : ℂ) *
          f (orientedVal _ y)) := by
  classical
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let : NeZero p := ⟨hp.ne_zero⟩
  let hd' := Nat.mul_pos hd (pow_pos hp.pos 2)
  let β' : ZMod 12 := (p : ZMod 12) * β
  let : Finite (LevelSixOrientedCMOrbit hd' β') := finite_levelSixOrientedCMOrbit hd' β'
  let : Fintype (LevelSixOrientedCMOrbit hd' β') := Fintype.ofFinite _
  let : ∀ y : LevelSixOrientedCMOrbit hd' β', Fintype (LevelSixHeckePrimeReverseFiber hd hp y) :=
    fun y ↦ by
      unfold LevelSixHeckePrimeReverseFiber
      exact Fintype.ofFinite _
  let F : (LevelSixOrientedCMOrbit hd β × Option (ZMod p)) → ℂ := fun x ↦
    f (levelSixAnalyticJ ((levelSixHeckePrimeRepresentative p x.2).realMatrix hp.pos •
      (Quotient.out x.1).val.point hd))
  let G : ((y : LevelSixOrientedCMOrbit hd' β') × LevelSixHeckePrimeReverseFiber hd hp y) → ℂ :=
    fun x ↦ f (orientedVal hd' x.1)
  unfold orientedSum
  calc
    _ = ∑ x, F x := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      exact levelSixDeterminantHecke_eq_sum hp.pos (levelSixHeckePrimeCosetEquiv hp hc)
        (levelSixHeckePrimeRepresentative p) (levelSixHeckePrimeCosetEquiv_apply hp hc) f _
    _ = ∑ x, G x := by
      apply Fintype.sum_equiv (levelSixHeckePrimeReversal hd hp hc β) F G
      intro x
      exact congrArg f (levelSixHeckePrimeReversal_target hd hp hc β x).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x _
      simp [G, Nat.card_eq_fintype_card, nsmul_eq_mul]

private def orbitHasContent {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) (s : ℤ) : Prop :=
  (Quotient.out x).val.toPositiveCMForm.coefficients.HasContent s

private noncomputable instance {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) (s : ℤ) : Decidable (orbitHasContent hd x s) := by
  unfold orbitHasContent
  infer_instance

private theorem orbitHasContent_mk {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) (s : ℤ) :
    orbitHasContent hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q) s ↔
      Q.val.toPositiveCMForm.coefficients.HasContent s := by
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd (Quotient.out x) Q).mp
    (Quotient.out_eq x)
  change (Quotient.out x).val.toPositiveCMForm.coefficients.HasContent s ↔ _
  rw [hg, LevelSixCMForm.hasContent_gammaTransform_iff]

private def scaleOrientedForm {d s : ℕ} (hs : 0 < s) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) : LevelSixOrientedCMForm (d * s ^ 2) ((s : ZMod 12) * β) :=
  ⟨Q.val.scaleContent hs,
    (Q.val.orientation_scaleContent hs).trans (congrArg (_ * ·) Q.property)⟩

private theorem scale_orbit_rel_iff {d s : ℕ} (hd : 0 < d) (hs : 0 < s) {β : ZMod 12}
    (Q R : LevelSixOrientedCMForm d β) :
    levelSixOrientedCMOrbitRel (Nat.mul_pos hd (pow_pos hs 2)) ((s : ZMod 12) * β)
      (scaleOrientedForm hs Q) (scaleOrientedForm hs R) ↔ levelSixOrientedCMOrbitRel hd β Q R := by
  rw [levelSixOrientedCMOrbitRel_iff, levelSixOrientedCMOrbitRel_iff]
  change (∃ g : levelSixOrdinaryProjectiveGroup,
    g.val ((R.val.scaleContent hs).point _) = (Q.val.scaleContent hs).point _) ↔ _
  rw [LevelSixCMForm.point_scaleContent hd hs, LevelSixCMForm.point_scaleContent hd hs]

private noncomputable def scaleContentOrbitMap {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (β : ZMod 12) : LevelSixOrientedCMOrbit hd β →
      {y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hs 2)) ((s : ZMod 12) * β) //
        orbitHasContent _ y (s : ℤ)} := by
  let hd' := Nat.mul_pos hd (pow_pos hs 2)
  let β' := (s : ZMod 12) * β
  let F : LevelSixOrientedCMOrbit hd β → LevelSixOrientedCMOrbit hd' β' :=
    Quotient.map (scaleOrientedForm hs) fun {Q R} h ↦ (scale_orbit_rel_iff hd hs Q R).mpr h
  refine fun x ↦ ⟨F x, ?_⟩
  refine Quotient.inductionOn x ?_
  intro Q
  exact (orbitHasContent_mk hd' (scaleOrientedForm hs Q) s).mpr (Q.val.scaleContent_hasContent hs)

private theorem scaleContentOrbitMap_bijective {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hc : s.Coprime 6) (β : ZMod 12) : Function.Bijective (scaleContentOrbitMap hd hs β) := by
  let hd' := Nat.mul_pos hd (pow_pos hs 2)
  let β' := (s : ZMod 12) * β
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Q R h
    have hval := congrArg Subtype.val h
    have hrel : levelSixOrientedCMOrbitRel hd' β' (scaleOrientedForm hs Q)
        (scaleOrientedForm hs R) := Quotient.exact hval
    exact Quotient.sound ((scale_orbit_rel_iff hd hs Q R).mp hrel)
  · rintro ⟨x, hx⟩
    let Q := Quotient.out x
    let R := Q.val.factorContent hs hc hx
    have hR : R.scaleContent hs = Q.val := Q.val.scaleContent_factorContent hs hc hx
    have hβ : R.orientation = β := by
      have hm := R.orientation_scaleContent hs
      rw [hR, Q.property] at hm
      have hs' := zmod_twelve_sq_eq_one_of_coprime hc
      have hmul : (s : ZMod 12) * (s : ZMod 12) = 1 := by simpa only [pow_two] using hs'
      have hh := congrArg ((s : ZMod 12) * ·) hm
      simpa only [← mul_assoc, hmul, one_mul] using hh.symm
    let S : LevelSixOrientedCMForm d β := ⟨R, hβ⟩
    refine ⟨Quotient.mk _ S, Subtype.ext ?_⟩
    have hSQ : scaleOrientedForm hs S = Q := Subtype.ext hR
    change (Quotient.mk (levelSixOrientedCMOrbitRel hd' β') (scaleOrientedForm hs S) :
      LevelSixOrientedCMOrbit hd' β') = x
    rw [hSQ]
    exact Quotient.out_eq x

private theorem scaleContentOrbitMap_value {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (β : ZMod 12) (x : LevelSixOrientedCMOrbit hd β) :
    orientedVal (Nat.mul_pos hd (pow_pos hs 2)) (scaleContentOrbitMap hd hs β x).val =
      orientedVal hd x := by
  refine Quotient.inductionOn x ?_
  intro Q
  change orientedVal _ (Quotient.mk (levelSixOrientedCMOrbitRel _ _) (scaleOrientedForm hs Q)) =
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q)
  rw [orientedVal_mk, orientedVal_mk]
  change levelSixAnalyticJ ((Q.val.scaleContent hs).point _) = levelSixAnalyticJ (Q.val.point hd)
  rw [LevelSixCMForm.point_scaleContent hd hs]

private theorem orientedSum_content_subset {d e s : ℕ} (hd : 0 < d) (he : 0 < e)
    (hs : 0 < s) (hc : s.Coprime 6) (h : e = d * s ^ 2)
    {β β' : ZMod 12} (hβ : β' = (s : ZMod 12) * β) (f : ℂ → ℂ) :
    orientedSum he β' (fun y ↦ if orbitHasContent he y (s : ℤ) then f (orientedVal he y) else 0) =
      orientedSum hd β (fun x ↦ f (orientedVal hd x)) := by
  classical
  subst e β'
  let β' : ZMod 12 := (s : ZMod 12) * β
  let ι := LevelSixOrientedCMOrbit he β'
  let : Finite ι := finite_levelSixOrientedCMOrbit he β'
  let : Fintype ι := Fintype.ofFinite _
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let P : ι → Prop := fun y ↦ orbitHasContent he y (s : ℤ)
  let : Fintype (Subtype P) := Fintype.ofFinite _
  let E := Equiv.ofBijective _ (scaleContentOrbitMap_bijective hd hs hc β)
  unfold orientedSum
  change (∑ y : ι, if P y then f (orientedVal he y) else 0) = _
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun y ↦ by simp)]
  · symm
    apply Fintype.sum_equiv E
    intro x
    exact congrArg f (scaleContentOrbitMap_value hd hs β x).symm

private theorem prime_card_raw {d p : ℕ} [Fact p.Prime] (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) :
    (Nat.card {t : Option (ZMod p) //
      R.toPositiveCMForm.coefficients.primeReverseAdmissible t} : ℤ) =
      1 + (if R.toPositiveCMForm.coefficients.HasContent p then legendreSym p (-(d : ℤ)) else 0) +
        (if R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) then (p : ℤ) else 0) := by
  have hp : p.Prime := Fact.out
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h₂ : p ≠ 2 := fun h ↦ (by decide : ¬ Nat.Coprime 2 6) (h ▸ hc)
  by_cases h : R.toPositiveCMForm.coefficients.HasContent p
  · let S := R.factorContent hp.pos hc h
    have hR : S.toPositiveCMForm.coefficients.scale (p : ℤ) = R.toPositiveCMForm.coefficients := by
      rw [← LevelSixCMForm.coefficients_scaleContent hp.pos,
        LevelSixCMForm.scaleContent_factorContent]
    have hSq : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) ↔
        S.toPositiveCMForm.coefficients.HasContent p := by
      rw [← hR, pow_two, CMFormCoefficients.hasContent_scale_mul_iff _ hp']
    have hs := S.toPositiveCMForm.coefficients.card_primeReverseAdmissible_scale h₂
    rw [hR, PositiveCMForm.discriminant_coefficients] at hs
    simpa only [ite_eq_left h, hSq] using hs
  · have hDisc : (p : ℤ) ^ 2 ∣ R.toPositiveCMForm.coefficients.discriminant := by
      rw [PositiveCMForm.discriminant_coefficients, dvd_neg, Nat.cast_mul, Nat.cast_pow]
      exact dvd_mul_left _ _
    have hSq : ¬ R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) := fun hh ↦
      h ⟨(dvd_pow_self _ two_ne_zero).trans hh.1, (dvd_pow_self _ two_ne_zero).trans hh.2.1,
        (dvd_pow_self _ two_ne_zero).trans hh.2.2⟩
    have hs := R.toPositiveCMForm.coefficients.card_primeReverseAdmissible_primitive h₂ hDisc h
    simp [hs, h, hSq]

private theorem prime_card_contribution {d p : ℕ} [Fact p.Prime] (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (v : ℂ) :
    (Nat.card {t : Option (ZMod p) //
      R.toPositiveCMForm.coefficients.primeReverseAdmissible t} : ℂ) * v =
      v + (legendreSym p (-(d : ℤ)) : ℂ) *
        (if R.toPositiveCMForm.coefficients.HasContent p then v else 0) +
        (p : ℂ) * (if R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) then v else 0) := by
  have hs := prime_card_raw hc R
  by_cases h₁ : R.toPositiveCMForm.coefficients.HasContent p <;>
    by_cases h₂ : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) <;>
    simp only [h₁, h₂, ite_true, ite_false, mul_zero, add_zero] at hs ⊢ <;>
    have hs' := congrArg (fun t : ℤ ↦ (t : ℂ)) hs <;>
    push_cast at hs' <;>
    rw [hs'] <;> ring

private theorem prime_reversal_sum_by_content {d p : ℕ} (hd : 0 < d) [Fact p.Prime]
    (hc : p.Coprime 6) (β : ZMod 12) (f : ℂ → ℂ) :
    let hp : p.Prime := Fact.out
    let he := Nat.mul_pos hd (pow_pos hp.pos 2)
    let β' := (p : ZMod 12) * β
    orientedSum hd β (fun x ↦ levelSixDeterminantHecke hp.pos f ((Quotient.out x).val.point hd)) =
      orientedSum he β' (fun y ↦ f (orientedVal he y)) +
      (legendreSym p (-(d : ℤ)) : ℂ) *
        orientedSum he β' (fun y ↦ if orbitHasContent he y p then f (orientedVal he y) else 0) +
      (p : ℂ) * orientedSum he β'
        (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) := by
  dsimp only
  rw [prime_reversal_trace_sum hd (Fact.out : p.Prime) hc β f]
  unfold orientedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  exact prime_card_contribution hc (Quotient.out y).val _

/-- When `p² ∣ d`, the lower discriminant index in the prime recurrence is positive. -/
theorem levelSixHeckeLowerDiscriminant_pos {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (h : p ^ 2 ∣ d) : 0 < d / p ^ 2 :=
  Nat.div_pos (Nat.le_of_dvd hd h) (pow_pos hp 2)

private theorem split_lower_discriminant {d p : ℕ} (hD : d ≡ 23 [MOD 24]) (hc : p.Coprime 6)
    (h : p ^ 2 ∣ d) : d / p ^ 2 ≡ 23 [MOD 24] := by
  have hpmod := (Nat.mod_modEq p 24).of_dvd (show 6 ∣ 24 by decide)
  have hpc : (p % 24).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, hpmod.gcd_eq]
    exact hc
  have hs : ∀ a : ZMod 24, a.val.Coprime 6 → a ^ 2 = 1 := by decide
  have hsq : (p : ZMod 24) ^ 2 = 1 := hs _ (by simpa only [ZMod.val_natCast] using hpc)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hdv := congrArg (fun t : ℕ ↦ (t : ZMod 24)) (Nat.div_mul_cancel h)
  simp only [Nat.cast_mul, Nat.cast_pow, hsq, mul_one] at hdv
  exact hdv.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hD)

private theorem dvd_of_prime_sq_content {d p : ℕ} (hp : 0 < p) (R : LevelSixCMForm (d * p ^ 2))
    (h : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2)) : p ^ 2 ∣ d := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have H := congrArg CMFormCoefficients.discriminant (CMFormCoefficients.divide_scale_eq h)
  rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients,
    Nat.cast_mul, Nat.cast_pow] at H
  have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (d : ℤ) := by
    refine ⟨-(R.toPositiveCMForm.coefficients.divide ((p : ℤ) ^ 2)).discriminant, ?_⟩
    linear_combination H
  have hdv' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp')).mp hdv
  exact_mod_cast hdv'

private theorem prime_orientation_cases {p : ℕ} (hc : p.Coprime 6) :
    (p : ZMod 12) = 1 ∨ (p : ZMod 12) = 5 ∨ (p : ZMod 12) = 7 ∨ (p : ZMod 12) = 11 := by
  have h : ∀ a : ZMod 12, a ^ 2 = 1 → a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by decide
  exact h _ (zmod_twelve_sq_eq_one_of_coprime hc)

/-- The actual good-prime determinant trace at every split positive discriminant.
Both the ramified Legendre value and the lower-discriminant term are retained;
the latter is present exactly when `p² ∣ d`, not merely when `p ∣ d`. -/
theorem levelSixDeterminantWeightedTrace_prime {d p : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) [Fact p.Prime] (hc : p.Coprime 6) (f : ℂ → ℂ) :
    let hp : p.Prime := Fact.out
    levelSixDeterminantWeightedTrace hd hp.pos f =
      levelSixWeightedTrace (Nat.mul_pos hd (pow_pos hp.pos 2)) f +
        (legendreSym p (-(d : ℤ)) : ℂ) * levelSixWeightedTrace hd f +
        (if h : p ^ 2 ∣ d then
          (p : ℂ) * levelSixWeightedTrace (levelSixHeckeLowerDiscriminant_pos hd hp.pos h) f
        else 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let he := Nat.mul_pos hd (pow_pos hp.pos 2)
  have heD := levelSix_split_mul_sq hD hc
  have hor p' : p' = (p : ZMod 12) → p' = 1 ∨ p' = 5 ∨ p' = 7 ∨ p' = 11 := by
    rintro rfl
    exact prime_orientation_cases hc
  let β : ZMod 12 := (p : ZMod 12) * 1
  have hβ : β = (p : ZMod 12) := mul_one _
  rw [weightedTraceDet_eq_orientedSum hd hp.pos hD 1 (Or.inl rfl) f,
    prime_reversal_sum_by_content hd hc 1 f]
  change orientedSum he β (fun y ↦ f (orientedVal he y)) +
    (legendreSym p (-(d : ℤ)) : ℂ) *
      orientedSum he β (fun y ↦ if orbitHasContent he y (p : ℤ) then f (orientedVal he y) else 0) +
    (p : ℂ) * orientedSum he β
      (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) = _
  rw [orientedSum_eq_weightedTrace he heD β (hor β hβ) f,
    orientedSum_content_subset hd he hp.pos hc rfl (β := 1) rfl f,
    orientedSum_eq_weightedTrace hd hD 1 (Or.inl rfl) f]
  by_cases h : p ^ 2 ∣ d
  · rw [dite_eq_left h]
    have hl := levelSixHeckeLowerDiscriminant_pos hd hp.pos h
    have hlD := split_lower_discriminant hD hc h
    have hE : d * p ^ 2 = (d / p ^ 2) * (p ^ 2) ^ 2 := by
      calc
        d * p ^ 2 = ((d / p ^ 2) * p ^ 2) * p ^ 2 := by rw [Nat.div_mul_cancel h]
        _ = _ := by ring
    have hβ' : β = ((p ^ 2 : ℕ) : ZMod 12) * β := by
      rw [Nat.cast_pow, zmod_twelve_sq_eq_one_of_coprime hc, one_mul]
    have hh := orientedSum_content_subset hl he (pow_pos hp.pos 2) (hc.pow_left 2) hE hβ' f
    push_cast at hh
    rw [hh, orientedSum_eq_weightedTrace hl hlD β (hor β hβ) f]
  · rw [dite_eq_right h]
    have hh : orientedSum he β
        (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) = 0 := by
      unfold orientedSum
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right (fun he ↦ h (dvd_of_prime_sq_content hp.pos (Quotient.out y).val he))
    rw [hh, mul_zero]

end NewmanParity
