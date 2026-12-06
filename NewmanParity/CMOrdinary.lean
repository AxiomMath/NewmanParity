import NewmanParity.CMLevelSixIntegrality
import NewmanParity.CMLevelTwoPeriods
import NewmanParity.LevelTwoValuation
import Mathlib.GroupTheory.OrderOfElement

/-!
# The singular moduli are units at two

Along a split oriented class-group cycle the level-two coordinate is
nonincreasing in the actual value group. Since the sequence returns, no
strict decrease can occur. The only remaining values are the two endpoints,
both of which give a unit singular modulus.
-/

open NumberField UpperHalfPlane

namespace NewmanParity

private theorem perm_apply_eq_of_antitone_step {A B : Type*} [Finite A] [PartialOrder B]
    (e : Equiv.Perm A) (f : A → B) (h : ∀ a, f (e a) ≤ f a) (a : A) : f (e a) = f a := by
  have hle (n : ℕ) (b : A) : f ((e : A → A)^[n] b) ≤ f b := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (h _).trans ih
  have hn := orderOf_pos e
  obtain ⟨n, hne⟩ : ∃ n : ℕ, orderOf e = n + 1 := ⟨orderOf e - 1, by omega⟩
  have he := congrArg (fun g : Equiv.Perm A ↦ g a) (pow_orderOf_eq_one e)
  rw [hne] at he
  change (e ^ (n + 1) : Equiv.Perm A) a = a at he
  rw [show (e ^ (n + 1) : Equiv.Perm A) a = (e : A → A)^[n + 1] a from
    congrFun (Equiv.Perm.coe_pow _ _) _, Function.iterate_succ_apply] at he
  have hrev := hle n (e a)
  rw [he] at hrev
  exact le_antisymm (h a) hrev

section Cycles

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
variable (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11)

local notation "v₂" => complexTwoValuationSubring.valuation
local notation "C" => ClassGroup (𝓞 (CMField D))
local notation "e" => cmClassTwoStep hd hD hsq β hβ
local notation "z" => (fun A ↦ PositiveCMForm.point hd (cmClassTwoForm hd hD hsq β hβ A))
local notation "r" => (fun A ↦ levelTwoAnalyticR (z A))

/-- The class-level period evaluates to the actual singular modulus. -/
theorem cmClassTwoPeriod_modularJ (A : C) : modularJ (z A) = cmClassJ D A := by
  have hj := (cmClassTwoForm hd hD hsq β hβ A).cmClassJ_idealClass hd hD hsq
  rw [cmClassTwoForm_idealClass hd hD hsq β hβ A] at hj
  exact hj.symm

/-- The actual doubled level-two period evaluates to the next class's invariant. -/
theorem cmClassTwoPeriod_modularJ_scaleTwo (A : C) :
    modularJ (scalePoint 2 (by decide) (z A)) = cmClassJ D (e A) := by
  obtain ⟨g, _, hg⟩ := exists_cmClassTwoStep_smul hd hD hsq β hβ A
  calc
    _ = modularJ (g • scalePoint 2 (by decide) (z A)) := (modularJ_smul _ _).symm
    _ = modularJ (z (e A)) := congrArg modularJ hg
    _ = _ := cmClassTwoPeriod_modularJ hd hD hsq β hβ _

/-- The actual degree-two coordinates of consecutive class periods satisfy
the nondual quadratic relation. -/
theorem cmClassTwoPeriod_quadratic (A : C) :
    r (e A) ^ 2 = (r A ^ 2 + 48 * r A) * r (e A) + 4096 * r A := by
  obtain ⟨g, hg, hp⟩ := exists_cmClassTwoStep_smul hd hD hsq β hβ A
  have h := levelTwoAnalyticR_scaleTwo_quadratic (z A)
  change levelTwoAnalyticR (scalePoint 2 (by decide) (z A)) ^ 2 =
    (r A ^ 2 + 48 * r A) * levelTwoAnalyticR (scalePoint 2 (by decide) (z A)) + 4096 * r A at h
  have he : r (e A) = levelTwoAnalyticR (scalePoint 2 (by decide) (z A)) :=
    (congrArg levelTwoAnalyticR hp).symm.trans (levelTwoAnalyticR_smul g hg _)
  rw [he]
  exact h

private theorem cmClassTwoPeriod_bounds (A : C) :
    v₂ (4096 : ℂ) ≤ v₂ (r A) ∧ v₂ (r A) ≤ 1 := by
  apply levelTwoAnalyticR_valuation_bounds
  · rw [cmClassTwoPeriod_modularJ hd hD hsq β hβ]
    exact cmClassJ_isIntegral D hD hsq _
  · rw [cmClassTwoPeriod_modularJ_scaleTwo hd hD hsq β hβ]
    exact cmClassJ_isIntegral D hD hsq _

/-- The value of the level-two coordinate is unchanged around a split CM
class-group cycle. -/
theorem cmClassTwoPeriod_valuation_step (A : C) : v₂ (r (e A)) = v₂ (r A) := by
  apply perm_apply_eq_of_antitone_step e (fun A ↦ v₂ (r A)) _ A
  intro B
  exact levelTwoQuadratic_valuation_le (levelTwoAnalyticR_ne_zero _)
    (cmClassTwoPeriod_bounds hd hD hsq β hβ B).1
    (cmClassTwoPeriod_bounds hd hD hsq β hβ (e B)).2
    (cmClassTwoPeriod_quadratic hd hD hsq β hβ B)

/-- Both cycle orientations lie at the endpoints. A strictly interior
valuation would strictly decrease after one step, which is impossible. -/
theorem cmClassTwoPeriod_valuation_endpoint (A : C) :
    v₂ (r A) = 1 ∨ v₂ (r A) = v₂ (4096 : ℂ) := by
  obtain ⟨hlo, hhi⟩ := cmClassTwoPeriod_bounds hd hD hsq β hβ A
  rcases hhi.eq_or_lt with he | he
  · exact Or.inl he
  rcases hlo.eq_or_lt with hf | hf
  · exact Or.inr hf.symm
  have hlt := levelTwoQuadratic_valuation_lt (levelTwoAnalyticR_ne_zero _) hf he
    (cmClassTwoPeriod_quadratic hd hD hsq β hβ A)
  exact ((ne_of_lt hlt) (cmClassTwoPeriod_valuation_step hd hD hsq β hβ A)).elim

end Cycles

/-- Each classical singular modulus for the split fundamental discriminant
has unit valuation at the common place above two. -/
theorem cmClassJ_valuation_eq_one {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) : complexTwoValuationSubring.valuation (cmClassJ D A) = 1 := by
  let h₁ : (1 : ZMod 12) = 1 ∨ (1 : ZMod 12) = 5 ∨ (1 : ZMod 12) = 7 ∨ (1 : ZMod 12) = 11 :=
    Or.inl rfl
  rw [← cmClassTwoPeriod_modularJ hd hD hsq 1 h₁ A, modularJ_eq_levelTwoSourceJ]
  exact levelTwoSourceJ_valuation_eq_one_of_endpoint
    (cmClassTwoPeriod_valuation_endpoint hd hD hsq 1 h₁ A)

/-- Reduce the classical singular modulus of an ideal class at the actual
common place above two. -/
noncomputable def cmClassJResidue {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) : ComplexTwoResidue :=
  complexTwoResidueMap ⟨cmClassJ D A, cmClassJ_isIntegral D hD hsq A⟩

/-- No root contributed by the classical Hilbert class polynomial reduces
to zero at the chosen common place above two. -/
theorem cmClassJResidue_ne_zero {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (A : ClassGroup (𝓞 (CMField D))) : cmClassJResidue hD hsq A ≠ 0 :=
  (complexTwoResidueMap_ne_zero_iff _).mpr (cmClassJ_valuation_eq_one hd hD hsq A)

end NewmanParity
