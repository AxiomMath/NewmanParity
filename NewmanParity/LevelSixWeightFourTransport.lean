module

public import NewmanParity.LevelSixWeightFourEta
public import NewmanParity.LevelSixRamifiedDiagonalOrder
import all NewmanParity.LevelSixCMOrbits
import all NewmanParity.LevelSixProjectiveCosets
import Mathlib.Tactic.FieldSimp

/-!
# Normalized transport of the weight-four eta form

The transport is normalized to agree on positive scalar multiples of a
matrix. A projective symmetry fixes the form with this normalization.
Since the form is nonzero everywhere in the upper half-plane, a point
stabilizer acts on the tangent line by a square root of unity.
-/

public section

open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Weight-four transport normalized on the projective positive determinant group. -/
noncomputable def levelSixWeightFourTransport (A : GL (Fin 2) ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4 * f (A • z)

/-- Normalized transport is a right action of the positive determinant group. -/
theorem levelSixWeightFourTransport_mul (A B : GL (Fin 2) ℝ) (hB : 0 < B.det.val)
    (f : ℍ → ℂ) :
    levelSixWeightFourTransport (A * B) f =
      levelSixWeightFourTransport B (levelSixWeightFourTransport A f) := by
  funext z
  simp only [levelSixWeightFourTransport, denom_cocycle_σ, UpperHalfPlane.σ,
    ite_eq_left hB, ContinuousAlgEquiv.refl_apply, mul_smul, map_mul, Units.val_mul,
    Complex.ofReal_mul, mul_pow, mul_div_mul_comm]
  ring

private theorem levelSixWeightFourTransport_one (f : ℍ → ℂ) :
    levelSixWeightFourTransport 1 f = f := by
  funext z
  simp [levelSixWeightFourTransport, UpperHalfPlane.denom]

private theorem levelSixWeightFourTransport_gamma (g : CongruenceSubgroup.Gamma0 6) :
    levelSixWeightFourTransport ((g : SL(2, ℤ)) : GL (Fin 2) ℝ) levelSixWeightFourEta =
      levelSixWeightFourEta := by
  have hg := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  funext z
  rw [levelSixWeightFourTransport]
  change (((((g : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val : ℝ) : ℂ) ^ 2 /
    UpperHalfPlane.denom (g : SL(2, ℤ)) z ^ 4) * levelSixWeightFourEta ((g : SL(2, ℤ)) • z) = _
  rw [levelSixWeightFourEta_smul _ hg]
  have he := pow_ne_zero 4 (UpperHalfPlane.denom_ne_zero (g : SL(2, ℤ)) z)
  have hδ : (((g : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val : ℝ) = 1 := by simp
  rw [hδ, ofReal_one, one_pow]
  field_simp

private theorem levelSixWeightFourTransport_wTwo :
    levelSixWeightFourTransport levelSixW₂Matrix levelSixWeightFourEta = levelSixWeightFourEta := by
  funext z
  rw [levelSixWeightFourTransport, levelSixW₂Matrix_smul, levelSixWeightFourEta_atkinLehnerTwo]
  have hd : UpperHalfPlane.denom levelSixW₂Matrix z = 2 * (3 * (z : ℂ) - 1) := by
    simp [UpperHalfPlane.denom, levelSixW₂Matrix]
    ring
  have hd' := UpperHalfPlane.denom_ne_zero levelSixW₂Matrix z
  rw [hd] at hd'
  have h₀ : 3 * (z : ℂ) - 1 ≠ 0 := (mul_ne_zero_iff.mp hd').2
  rw [hd]
  norm_num [levelSixW₂Matrix]
  field_simp
  ring

private theorem levelSixWeightFourTransport_wThree :
    levelSixWeightFourTransport levelSixW₃Matrix levelSixWeightFourEta = levelSixWeightFourEta := by
  funext z
  rw [levelSixWeightFourTransport, levelSixW₃Matrix_smul, levelSixWeightFourEta_atkinLehnerThree]
  have hd : UpperHalfPlane.denom levelSixW₃Matrix z = 3 * (2 * (z : ℂ) - 1) := by
    simp [UpperHalfPlane.denom, levelSixW₃Matrix]
    ring
  have hd' := UpperHalfPlane.denom_ne_zero levelSixW₃Matrix z
  rw [hd] at hd'
  have h₀ : 2 * (z : ℂ) - 1 ≠ 0 := (mul_ne_zero_iff.mp hd').2
  rw [hd]
  norm_num [levelSixW₃Matrix]
  field_simp
  ring

/-- Each element of the actual extended group has a representative with
positive determinant preserving the normalized weight-four eta form. -/
theorem levelSixProjectiveGroup_exists_weightFourMatrix (g : levelSixProjectiveGroup) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ (∀ z : ℍ, A • z = g.val z) ∧
      levelSixWeightFourTransport A levelSixWeightFourEta = levelSixWeightFourEta := by
  obtain ⟨δ, b, c, hg⟩ := levelSixProjectiveGroup_normalForm g.property
  let A : GL (Fin 2) ℝ := (δ : SL(2, ℤ))
  let B : GL (Fin 2) ℝ := if b then levelSixW₂Matrix else 1
  let C : GL (Fin 2) ℝ := if c then levelSixW₃Matrix else 1
  have ha : 0 < A.det.val := by simp [A]
  have hb : 0 < B.det.val := by cases b <;> norm_num [B, levelSixW₂Matrix]
  have hc : 0 < C.det.val := by cases c <;> norm_num [C, levelSixW₃Matrix]
  have hb' : levelSixWeightFourTransport B levelSixWeightFourEta = levelSixWeightFourEta := by
    cases b
    · exact levelSixWeightFourTransport_one _
    · exact levelSixWeightFourTransport_wTwo
  have hc' : levelSixWeightFourTransport C levelSixWeightFourEta = levelSixWeightFourEta := by
    cases c
    · exact levelSixWeightFourTransport_one _
    · exact levelSixWeightFourTransport_wThree
  have hB (z : ℍ) : B • z = optionalAtkin false b z := by
    cases b <;> simp [B, optionalAtkin, levelSixAtkinPerm_false_apply, levelSixW₂Matrix_smul]
  have hC (z : ℍ) : C • z = optionalAtkin true c z := by
    cases c <;> simp [C, optionalAtkin, levelSixAtkinPerm_true_apply, levelSixW₃Matrix_smul]
  refine ⟨(A * B) * C, ?_, ?_, ?_⟩
  · simp only [map_mul, Units.val_mul]
    exact mul_pos (mul_pos ha hb) hc
  · intro z
    rw [mul_smul, mul_smul, hC, hB, hg, Equiv.Perm.mul_apply, levelSixGammaPerm_apply,
      levelSixAtkinRepresentative, Equiv.Perm.mul_apply]
    rfl
  · rw [levelSixWeightFourTransport_mul _ _ hc, levelSixWeightFourTransport_mul _ _ hb,
      levelSixWeightFourTransport_gamma δ, hb', hc']

private theorem hasDerivAt_realMobiusChart_det (A : GL (Fin 2) ℝ) (z : ℍ) :
    HasDerivAt (realMobiusChart A) ((A.det.val : ℂ) / UpperHalfPlane.denom A z ^ 2) (z : ℂ) := by
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let c : ℂ := A 1 0
  let d : ℂ := A 1 1
  let Z : ℂ := z
  have hN : HasDerivAt (fun w ↦ a * w + b) a Z := by
    simpa using (((hasDerivAt_id Z).const_mul a).add_const b)
  have hD : HasDerivAt (fun w ↦ c * w + d) c Z := by
    simpa using (((hasDerivAt_id Z).const_mul c).add_const d)
  have h := hN.div hD (denom_ne_zero A z)
  have he : (A.det.val : ℂ) = a * d - b * c := by
    change (((A.val.det : ℝ) : ℂ)) = _
    rw [Matrix.det_fin_two]
    push_cast
    rfl
  convert h using 1
  · rfl
  change (A.det.val : ℂ) / (c * Z + d) ^ 2 =
    (a * (c * Z + d) - (a * Z + b) * c) / (c * Z + d) ^ 2
  rw [he]
  congr 1
  ring

/-- The actual fixed multiplier is the positive determinant divided by
`(cz+d)²`. -/
theorem fixedMobiusMultiplier_eq_det_div_denom_sq {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z) :
    fixedMobiusMultiplier A z = (A.det.val : ℂ) / UpperHalfPlane.denom A z ^ 2 :=
  (hasDerivAt_realMobiusChart_fixed A hA z hz).unique (hasDerivAt_realMobiusChart_det A z)

/-- The derivative of a fixed symmetry preserving the actual nonzero
weight-four form is a square root of unity. -/
theorem fixedMobiusMultiplier_sq_eq_one_of_weightFour {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z)
    (hE : levelSixWeightFourTransport A levelSixWeightFourEta = levelSixWeightFourEta) :
    fixedMobiusMultiplier A z ^ 2 = 1 := by
  have hl := congrFun hE z
  rw [levelSixWeightFourTransport, hz] at hl
  rw [fixedMobiusMultiplier_eq_det_div_denom_sq hA z hz, div_pow, ← pow_mul]
  exact mul_right_cancel₀ (levelSixWeightFourEta_ne_zero z)
    (hl.trans (one_mul (levelSixWeightFourEta z)).symm)

/-- The actual extended level-six stabilizer has at most two elements. -/
theorem card_levelSixProjectiveStabilizer_le_two (z : ℍ) :
    Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) ≤ 2 := by
  classical
  let S := MulAction.stabilizer levelSixProjectiveGroup z
  choose A hA hAct hWeight using fun g : S ↦ levelSixProjectiveGroup_exists_weightFourMatrix g.val
  have hz (g : S) : A g • z = z := (hAct g z).trans g.property
  let ρ (g : S) := fixedMobiusMultiplier (A g) z
  have hsq (g : S) : ρ g ^ 2 = 1 :=
    fixedMobiusMultiplier_sq_eq_one_of_weightFour (hA g) z (hz g) (hWeight g)
  let f (g : S) : Bool := decide (ρ g = 1)
  have hInj : Function.Injective f := by
    intro g h hgh
    have he : ρ g = ρ h := by
      change decide (ρ g = 1) = decide (ρ h = 1) at hgh
      have hiff : ρ g = 1 ↔ ρ h = 1 := decide_eq_decide.mp hgh
      rcases sq_eq_one_iff.mp (hsq g) with h₁ | h₁
      · exact h₁.trans (hiff.mp h₁).symm
      · have hh : ρ h ≠ 1 := by
          intro h₂
          have h₀ := hiff.mpr h₂
          rw [h₁] at h₀
          norm_num at h₀
        exact h₁.trans (((sq_eq_one_iff.mp (hsq h)).resolve_left hh).symm)
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro w
    rw [← hAct g, ← hAct h]
    exact fixedMobius_smul_eq_of_multiplier_eq (hA g) (hA h) z (hz g) (hz h) he w
  exact (Nat.card_le_card_of_injective f hInj).trans_eq (by
    rw [Nat.card_eq_fintype_card]
    decide)

/-- The actual analytic order of the Hauptmodul at its fiber is one or two. -/
theorem analyticOrderAt_levelSixAnalyticJ_eq_one_or_two (z : ℍ) :
    let m := analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ)
    m = 1 ∨ m = 2 := by
  obtain ⟨m, hm, horder⟩ := exists_pos_order_levelSixAnalyticJ z
  have h := horder.symm.trans (analyticOrderAt_levelSixAnalyticJ_eq_card_stabilizer z)
  have he : m = Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) := by exact_mod_cast h
  have hlt := card_levelSixProjectiveStabilizer_le_two z
  rcases (show m = 1 ∨ m = 2 by omega) with h₁ | h₂
  · simp [horder, h₁]
  · simp [horder, h₂]

end NewmanParity
