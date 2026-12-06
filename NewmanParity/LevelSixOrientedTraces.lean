module

public import NewmanParity.LevelSixProjectiveCosets
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Oriented and extended level-six CM traces

The ordinary oriented trace uses `Γ₀(6)`-orbits of forms with fixed middle
coefficient modulo twelve, weighted by the *projective* `Γ₀(6)` stabilizers.
The extended trace sums over `Γ₀*(6)`-orbits using extended projective stabilizers.
For `d ≡ 23 (mod 24)` these definitions agree, since each extended orbit has one
ordinary orbit of a prescribed orientation and no extra stabilizers at that
orientation. No such equality is asserted for ramified orientations.
-/

public section

open UpperHalfPlane
open scoped BigOperators MatrixGroups

namespace NewmanParity

/-- The projective image of the integral level-six congruence group. -/
noncomputable def levelSixOrdinaryProjectiveGroup : Subgroup (Equiv.Perm ℍ) :=
  levelSixGammaPerm.range

private theorem levelSixGammaPerm_mem_ordinary (g : CongruenceSubgroup.Gamma0 6) :
    levelSixGammaPerm g ∈ levelSixOrdinaryProjectiveGroup := by
  exact ⟨g, rfl⟩

/-- The projective ordinary group consists exactly of the permutations from integral `Γ₀(6)`. -/
theorem mem_levelSixOrdinaryProjectiveGroup_iff (f : Equiv.Perm ℍ) :
    f ∈ levelSixOrdinaryProjectiveGroup ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, levelSixGammaPerm g = f := by
  constructor <;> intro h <;> exact h

private theorem levelSixOrdinaryProjectiveGroup_le :
    levelSixOrdinaryProjectiveGroup ≤ levelSixProjectiveGroup := by
  rintro _ ⟨g, rfl⟩
  exact levelSixGammaPerm_mem g

/-- The ordinary projective stabilizer of a level-six CM point. -/
noncomputable def levelSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Subgroup levelSixOrdinaryProjectiveGroup :=
  MulAction.stabilizer levelSixOrdinaryProjectiveGroup (Q.point hd)

/-- An ordinary projective element stabilizes the form exactly when it fixes the root. -/
theorem mem_levelSixOrdinaryCMStabilizer_iff {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : levelSixOrdinaryProjectiveGroup) : g ∈ levelSixOrdinaryCMStabilizer hd Q ↔
      g.val (Q.point hd) = Q.point hd := by
  rw [levelSixOrdinaryCMStabilizer, MulAction.mem_stabilizer_iff]
  rfl

private def levelSixOrdinaryCMStabilizer_inclusion {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : levelSixOrdinaryCMStabilizer hd Q) : levelSixCMStabilizer hd Q :=
  ⟨⟨g.val.val, levelSixOrdinaryProjectiveGroup_le g.val.property⟩,
    (mem_levelSixCMStabilizer_iff hd Q _).mpr
      ((mem_levelSixOrdinaryCMStabilizer_iff hd Q _).mp g.property)⟩

private theorem levelSixOrdinaryCMStabilizer_inclusion_injective {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) : Function.Injective (levelSixOrdinaryCMStabilizer_inclusion hd Q) := by
  intro g h he
  exact Subtype.ext (Subtype.ext (congrArg (fun f : levelSixCMStabilizer hd Q ↦ f.val.val) he))

/-- The ordinary projective stabilizer is finite. -/
theorem finite_levelSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Finite (levelSixOrdinaryCMStabilizer hd Q) := by
  have := finite_levelSixCMStabilizer hd Q
  exact Finite.of_injective _ (levelSixOrdinaryCMStabilizer_inclusion_injective hd Q)

/-- In a split discriminant progression the extended group introduces no extra stabilizers. -/
theorem card_levelSixOrdinaryCMStabilizer_eq_extended {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q) = Nat.card (levelSixCMStabilizer hd Q) := by
  apply Nat.card_congr (Equiv.ofBijective (levelSixOrdinaryCMStabilizer_inclusion hd Q) ⟨
    levelSixOrdinaryCMStabilizer_inclusion_injective hd Q, ?_⟩)
  intro g
  have hg := (mem_levelSixCMStabilizer_iff hd Q _).mp g.property
  obtain ⟨γ, hγ⟩ := levelSixProjective_is_gamma_of_same_orientation hd hD Q Q g.val hg rfl
  have hΓ : g.val.val ∈ levelSixOrdinaryProjectiveGroup := hγ ▸ levelSixGammaPerm_mem_ordinary γ
  refine ⟨⟨⟨g.val.val, hΓ⟩, (mem_levelSixOrdinaryCMStabilizer_iff hd Q _).mpr hg⟩, ?_⟩
  exact Subtype.ext (Subtype.ext rfl)

/-- Level-six forms of fixed orientation. -/
@[expose] def LevelSixOrientedCMForm (d : ℕ) (β : ZMod 12) :=
  { Q : LevelSixCMForm d // Q.orientation = β }

/-- The ordinary orbit relation on level-six forms of the prescribed orientation. -/
noncomputable def levelSixOrientedCMOrbitRel {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Setoid (LevelSixOrientedCMForm d β) :=
  Setoid.comap (fun Q ↦ Q.val.point hd) (MulAction.orbitRel levelSixOrdinaryProjectiveGroup ℍ)

/-- The `Γ₀(6)`-orbits of forms with the prescribed orientation. -/
@[expose] def LevelSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :=
  Quotient (levelSixOrientedCMOrbitRel hd β)

/-- Two forms of the prescribed orientation are related exactly when an
ordinary projective transformation carries the second point to the first. -/
theorem levelSixOrientedCMOrbitRel_iff {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q R : LevelSixOrientedCMForm d β) :
    levelSixOrientedCMOrbitRel hd β Q R ↔
      ∃ g : levelSixOrdinaryProjectiveGroup, g.val (R.val.point hd) = Q.val.point hd := by
  constructor <;> intro h <;> exact h

/-- Forget the orientation and enlarge the action to the extended projective group. -/
noncomputable def levelSixOrientedCMOrbit_toExtended {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → LevelSixCMOrbit hd :=
  Quotient.map Subtype.val fun {Q R} h ↦ by
    obtain ⟨g, hg⟩ := h
    exact (levelSixCMOrbitRel_iff hd Q.val R.val).mpr
      ⟨⟨g.val, levelSixOrdinaryProjectiveGroup_le g.property⟩, hg⟩

/-- Ordinary fixed-orientation CM orbits form a finite set for every discriminant. -/
theorem finite_levelSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Finite (LevelSixOrientedCMOrbit hd β) := by
  have := CongruenceSubgroup.instFiniteIndexGamma0 6
  unfold LevelSixOrientedCMOrbit levelSixOrientedCMOrbitRel
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  exact finite_cmPointOrbits_of_contains hd (fun Q : LevelSixOrientedCMForm d β ↦
    Q.val.toPositiveCMForm) (CongruenceSubgroup.Gamma0 6) levelSixOrdinaryProjectiveGroup
    (fun g ↦ levelSixGammaPerm_eq_toPerm g ▸ levelSixGammaPerm_mem_ordinary g)

/-- At split discriminants there is exactly one ordinary orbit of each orientation above
an extended orbit. -/
theorem levelSixOrientedCMOrbit_toExtended_bijective {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    Function.Bijective (levelSixOrientedCMOrbit_toExtended hd β) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Q R h
    have hQR : levelSixCMOrbitRel hd Q.val R.val := Quotient.exact h
    obtain ⟨g, hg⟩ := (levelSixCMOrbitRel_iff hd Q.val R.val).mp hQR
    obtain ⟨γ, hγ⟩ := levelSixProjective_is_gamma_of_same_orientation hd hD Q.val R.val g hg
      (Q.property.trans R.property.symm)
    have hΓ : g.val ∈ levelSixOrdinaryProjectiveGroup := hγ ▸ levelSixGammaPerm_mem_ordinary γ
    exact Quotient.sound ⟨⟨g.val, hΓ⟩, hg⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro Q
    obtain ⟨R, hR, hQR⟩ := Q.exists_levelSixCMOrbitRel_of_orientation hd hD β hβ
    refine ⟨Quotient.mk _ ⟨R, hR⟩, ?_⟩
    exact Quotient.sound hQR

/-- The denominator of the weighted trace, using the extended projective stabilizer. -/
noncomputable def levelSixCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) : LevelSixCMOrbit hd → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (levelSixCMStabilizer hd Q)) fun _ _ h ↦
    card_levelSixCMStabilizer_eq hd h

private theorem levelSixOrdinaryCMStabilizer_card_eq_of_rel {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    {Q R : LevelSixOrientedCMForm d β} (h : levelSixOrientedCMOrbitRel hd β Q R) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q.val) =
      Nat.card (levelSixOrdinaryCMStabilizer hd R.val) := by
  obtain ⟨g, hg⟩ := h
  unfold levelSixOrdinaryCMStabilizer
  change g • R.val.point hd = Q.val.point hd at hg
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (Nat.card_congr ((levelSixOrdinaryCMStabilizer hd R.val).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm

/-- The denominator of the oriented trace, using only the ordinary projective stabilizer. -/
noncomputable def levelSixOrientedCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (levelSixOrdinaryCMStabilizer hd Q.val)) fun _ _ h ↦
    levelSixOrdinaryCMStabilizer_card_eq_of_rel hd β h

/-- The extended projectively weighted trace of the given function of the eta Hauptmodul. -/
noncomputable def levelSixWeightedTrace {d : ℕ} (hd : 0 < d) (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  letI := Fintype.ofFinite (LevelSixCMOrbit hd)
  ∑ Q : LevelSixCMOrbit hd, f (levelSixCMOrbitJ hd Q) / levelSixCMOrbitStabilizerCard hd Q

/-- The weight in the ordinary fixed-orientation trace comes from the ordinary projective
stabilizer, but the Hauptmodul is the same analytic function. -/
noncomputable def levelSixOrientedWeightedTrace {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  letI := Fintype.ofFinite (LevelSixOrientedCMOrbit hd β)
  ∑ Q : LevelSixOrientedCMOrbit hd β,
    f (levelSixCMOrbitJ hd (levelSixOrientedCMOrbit_toExtended hd β Q)) /
      levelSixOrientedCMOrbitStabilizerCard hd β Q

/-- For the split progression, the ordinary fixed-orientation trace is precisely the extended
weighted trace. This applies to the eta Hauptmodul itself and to each Faber polynomial in it. -/
theorem levelSixOrientedWeightedTrace_eq_extended {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    levelSixOrientedWeightedTrace hd β f = levelSixWeightedTrace hd f := by
  have := finite_levelSixCMOrbit hd
  have := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite (LevelSixOrientedCMOrbit hd β)
  unfold levelSixOrientedWeightedTrace levelSixWeightedTrace
  apply Fintype.sum_equiv
    (Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β hβ))
  intro q
  refine Quotient.inductionOn q ?_
  intro Q
  change f (levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val)) /
      (Nat.card (levelSixOrdinaryCMStabilizer hd Q.val) : ℂ) =
    f (levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val)) /
      (Nat.card (levelSixCMStabilizer hd Q.val) : ℂ)
  rw [card_levelSixOrdinaryCMStabilizer_eq_extended hd hD]

end NewmanParity
