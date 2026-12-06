module

public import NewmanParity.LevelSixUnitResidual
import all NewmanParity.LevelSixUnitFixedPoints
import all NewmanParity.LevelSixOrientedTraces
import all NewmanParity.LevelSixStabilizers
import all NewmanParity.LevelSixOrdinaryEta
import all NewmanParity.LevelSixOrientations
import all NewmanParity.LevelSixCuspRepresentatives

/-!
# Grouping the ordinary moment into actual oriented Hauptmodul traces

For each signed matrix trace, the four allowed orientations lie above the
same extended orbits. Summing the ordinary coordinate over those four
lifts gives the original normalized Hauptmodul, with no extra factor.
-/

public section

open UpperHalfPlane ModularGroup
open scoped MatrixGroups BigOperators

namespace NewmanParity

private def orientationOne : LevelSixSplitOrientation := ⟨1, Or.inl rfl⟩
private def orientationTwo : LevelSixSplitOrientation := ⟨7, Or.inr (Or.inr (Or.inl rfl))⟩
private def orientationThree : LevelSixSplitOrientation := ⟨5, Or.inr (Or.inl rfl)⟩
private def orientationSix : LevelSixSplitOrientation := ⟨11, Or.inr (Or.inr (Or.inr rfl))⟩

private def orientationByIndex : Fin 4 → LevelSixSplitOrientation :=
  ![orientationOne, orientationTwo, orientationThree, orientationSix]

private noncomputable def orientationEquiv : Fin 4 ≃ LevelSixSplitOrientation := by
  refine Equiv.ofBijective orientationByIndex ⟨?_, ?_⟩
  · decide
  · rintro ⟨β, hβ⟩
    rcases hβ with (h | h | h | h) <;> subst β
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

private noncomputable def orbitEquivExtended {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : LevelSixSplitOrientation) : LevelSixOrientedCMOrbit hd β.val ≃ LevelSixCMOrbit hd :=
  Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β.val β.property)

private theorem orbitEquivExtended_apply_mk {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : LevelSixSplitOrientation) (Q : LevelSixOrientedCMForm d β.val) :
    orbitEquivExtended hd hD β ⟦Q⟧ = ⟦Q.val⟧ := rfl

private def translationT : CongruenceSubgroup.Gamma0 6 := gammaSixOfDvd T (by simp)

private def orientationFormTwo {d : ℕ} (hd : 0 < d)
    (Q : LevelSixOrientedCMForm d 1) : LevelSixOrientedCMForm d orientationTwo.val :=
  ⟨Q.val.atkinLehnerTwo hd, by
    rw [LevelSixCMForm.orientation_atkinLehnerTwo, Q.property, mul_one]; rfl⟩

private def orientationFormThree {d : ℕ} (hd : 0 < d)
    (Q : LevelSixOrientedCMForm d 1) : LevelSixOrientedCMForm d orientationThree.val :=
  ⟨Q.val.atkinLehnerThree hd, by
    rw [LevelSixCMForm.orientation_atkinLehnerThree, Q.property, mul_one]; rfl⟩

private def orientationFormSix {d : ℕ} (hd : 0 < d)
    (Q : LevelSixOrientedCMForm d 1) : LevelSixOrientedCMForm d orientationSix.val :=
  ⟨((Q.val.gammaTransform hd translationT).atkinLehnerThree hd).atkinLehnerTwo hd, by
    rw [LevelSixCMForm.orientation_atkinLehnerTwo, LevelSixCMForm.orientation_atkinLehnerThree,
      LevelSixCMForm.orientation_gammaTransform, Q.property, mul_one]
    decide⟩

private theorem orientationFormSix_point {d : ℕ} (hd : 0 < d)
    (Q : LevelSixOrientedCMForm d 1) :
    (orientationFormSix hd Q).val.point hd = levelSixFricke (Q.val.point hd) := by
  rw [orientationFormSix, LevelSixCMForm.point_atkinLehnerTwo,
    LevelSixCMForm.point_atkinLehnerThree, LevelSixCMForm.point_gammaTransform,
    levelSixFricke_eq_atkinLehner_comp]
  rfl

private theorem forms_eq_extended_atkin {d : ℕ} (hd : 0 < d) (b : Bool) {Q R : LevelSixCMForm d}
    (h : R.point hd = levelSixAtkinPerm b (Q.point hd)) :
    (Quotient.mk (levelSixCMOrbitRel hd) R : LevelSixCMOrbit hd) = ⟦Q⟧ :=
  Quotient.sound ((levelSixCMOrbitRel_iff hd R Q).mpr
    ⟨⟨levelSixAtkinPerm b, levelSixAtkinPerm_mem b⟩, h.symm⟩)

private theorem forms_eq_extended_fricke {d : ℕ} (hd : 0 < d) {Q R : LevelSixCMForm d}
    (h : R.point hd = levelSixFricke (Q.point hd)) :
    (Quotient.mk (levelSixCMOrbitRel hd) R : LevelSixCMOrbit hd) = ⟦Q⟧ := by
  let a := levelSixAtkinPerm false * levelSixAtkinPerm true * levelSixGammaPerm translationT
  have ha : a ∈ levelSixProjectiveGroup := levelSixProjectiveGroup.mul_mem
    (levelSixProjectiveGroup.mul_mem (levelSixAtkinPerm_mem false) (levelSixAtkinPerm_mem true))
    (levelSixGammaPerm_mem translationT)
  apply Quotient.sound ((levelSixCMOrbitRel_iff hd R Q).mpr ⟨⟨a, ha⟩, ?_⟩)
  rw [h, levelSixFricke_eq_atkinLehner_comp]
  simp only [a, Equiv.Perm.mul_apply, levelSixAtkinPerm_false_apply,
    levelSixAtkinPerm_true_apply, levelSixGammaPerm_apply]
  rfl

private theorem sum_oriented_lifts_X {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (q : LevelSixCMOrbit hd) :
    (∑ β : LevelSixSplitOrientation, levelSixOrientedCMOrbitX hd β.val
      ((orbitEquivExtended hd hD β).symm q)) = levelSixCMOrbitJ hd q := by
  obtain ⟨u, rfl⟩ := (orbitEquivExtended hd hD orientationOne).surjective q
  refine Quotient.inductionOn u ?_
  intro Q
  rw [orbitEquivExtended_apply_mk, levelSixCMOrbitJ_mk]
  let X (β : LevelSixSplitOrientation) :=
    levelSixOrientedCMOrbitX hd β.val ((orbitEquivExtended hd hD β).symm ⟦Q.val⟧)
  have hX (β : LevelSixSplitOrientation) (R : LevelSixOrientedCMForm d β.val)
      (hr : (Quotient.mk (levelSixCMOrbitRel hd) R.val : LevelSixCMOrbit hd) = ⟦Q.val⟧) :
      X β = levelSixOrdinaryX (R.val.point hd) := by
    unfold X
    rw [← hr, ← orbitEquivExtended_apply_mk hd hD β R]
    exact (congrArg (levelSixOrientedCMOrbitX hd β.val)
      ((orbitEquivExtended hd hD β).symm_apply_apply
        (Quotient.mk (levelSixOrientedCMOrbitRel hd β.val) R))).trans
        (levelSixOrientedCMOrbitX_mk hd β.val R)
  have ha := hX orientationOne Q rfl
  have hb := hX orientationTwo (orientationFormTwo hd Q) (forms_eq_extended_atkin hd false
    (Q := Q.val) (R := (orientationFormTwo hd Q).val) (by
      change (Q.val.atkinLehnerTwo hd).point hd = _
      rw [LevelSixCMForm.point_atkinLehnerTwo, levelSixAtkinPerm_false_apply]))
  have hc := hX orientationThree (orientationFormThree hd Q) (forms_eq_extended_atkin hd true
    (Q := Q.val) (R := (orientationFormThree hd Q).val) (by
      change (Q.val.atkinLehnerThree hd).point hd = _
      rw [LevelSixCMForm.point_atkinLehnerThree, levelSixAtkinPerm_true_apply]))
  have he := hX orientationSix (orientationFormSix hd Q)
    (forms_eq_extended_fricke hd (orientationFormSix_point hd Q))
  change (∑ β : LevelSixSplitOrientation, X β) = _
  rw [← Fintype.sum_equiv orientationEquiv (X ∘ orientationByIndex) X (fun i ↦ rfl),
    Fin.sum_univ_four]
  change X orientationOne + X orientationTwo + X orientationThree + X orientationSix = _
  rw [ha, hb, hc, he]
  change levelSixOrdinaryX (Q.val.point hd) +
    levelSixOrdinaryX ((Q.val.atkinLehnerTwo hd).point hd) +
    levelSixOrdinaryX ((Q.val.atkinLehnerThree hd).point hd) +
    levelSixOrdinaryX ((orientationFormSix hd Q).val.point hd) = _
  erw [orientationFormSix_point hd Q, LevelSixCMForm.point_atkinLehnerTwo,
    LevelSixCMForm.point_atkinLehnerThree]
  exact levelSixOrdinaryX_trace _

private theorem sum_oriented_orbit_X_eq_trace {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    [(β : LevelSixSplitOrientation) → Fintype (LevelSixOrientedCMOrbit hd β.val)] :
    (∑ β : LevelSixSplitOrientation, ∑ Q : LevelSixOrientedCMOrbit hd β.val,
      levelSixOrientedCMOrbitX hd β.val Q) = levelSixOrientedWeightedTrace hd 1 id := by
  let := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  rw [levelSixOrientedWeightedTrace_eq_extended hd hD 1 (Or.inl rfl)]
  unfold levelSixWeightedTrace
  calc
    _ = ∑ β : LevelSixSplitOrientation, ∑ Q : LevelSixCMOrbit hd,
        levelSixOrientedCMOrbitX hd β.val ((orbitEquivExtended hd hD β).symm Q) := by
      apply Fintype.sum_congr
      intro β
      exact Fintype.sum_equiv (orbitEquivExtended hd hD β) _ _
        (fun Q ↦ congrArg (levelSixOrientedCMOrbitX hd β.val) (Equiv.symm_apply_apply _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Q _
      rw [sum_oriented_lifts_X hd hD]
      have hc : levelSixCMOrbitStabilizerCard hd Q = 1 := by
        refine Quotient.inductionOn Q ?_
        exact card_levelSixCMStabilizer_split hd hD
      rw [hc, Nat.cast_one, div_one, id_eq]

/-- Group the actual ordinary orbit values by signed trace and add the
four orientations above each extended orbit to obtain the analytic trace. -/
theorem levelSixUnitFixedOrbit_sum_eq_weightedTrace {n : ℕ} (h6 : 6 ∣ n) :
    letI : Finite (LevelSixUnitTraceIndex n) := finite_levelSixUnitTraceIndex _
    letI : Fintype (LevelSixUnitTraceIndex n) := Fintype.ofFinite _
    letI : Finite (LevelSixUnitFixedOrbit n) := finite_levelSixUnitFixedOrbit _
    letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
    (∑ Q : LevelSixUnitFixedOrbit n, levelSixUnitFixedOrbitValue Q) =
      ∑ I : LevelSixUnitTraceIndex n, levelSixOrientedWeightedTrace I.discriminant_pos 1 id := by
  classical
  let : Finite (LevelSixUnitTraceIndex n) := finite_levelSixUnitTraceIndex _
  let : Fintype (LevelSixUnitTraceIndex n) := Fintype.ofFinite _
  let (I : LevelSixUnitTraceIndex n) (β : LevelSixSplitOrientation) :
      Finite (LevelSixOrientedCMOrbit I.discriminant_pos β.val) :=
    finite_levelSixOrientedCMOrbit _ _
  let (I : LevelSixUnitTraceIndex n) (β : LevelSixSplitOrientation) :
      Fintype (LevelSixOrientedCMOrbit I.discriminant_pos β.val) := Fintype.ofFinite _
  have hs := Fintype.sum_sigma (fun Q : LevelSixUnitFixedOrbit n ↦ levelSixUnitFixedOrbitValue Q)
  let G : Fintype (LevelSixUnitFixedOrbit n) := inferInstance
  let F : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  change (∑ Q ∈ @Finset.univ _ F, levelSixUnitFixedOrbitValue Q) = _
  rw [show F = G from Subsingleton.elim _ _]
  refine hs.trans ?_
  apply Fintype.sum_congr
  intro I
  rw [Fintype.sum_sigma (fun Q : (β : LevelSixSplitOrientation) ×
    LevelSixOrientedCMOrbit I.discriminant_pos β.val ↦ levelSixUnitFixedOrbitValue ⟨I, Q⟩)]
  exact sum_oriented_orbit_X_eq_trace I.discriminant_pos (I.split h6)

end NewmanParity
