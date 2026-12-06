import NewmanParity.CMLevelSixIntegrality
import NewmanParity.EtaReduction
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The actual CM eta coordinates are units above two

The Fricke reciprocal has an odd numerator, so integrality of the coordinate
and its reciprocal makes the coordinate a unit at any place above two.
The analytic symmetric identities can then be reduced on the actual CM values.
-/

open UpperHalfPlane

namespace NewmanParity

private theorem valuation_eq_one_of_eta_integrality {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)
    [CharP (IsLocalRing.ResidueField v.integer) 2]
    {t : ℂ} (ht : t ≠ 0) (hi : IsIntegral ℤ t)
    (hi' : IsIntegral ℤ ((3 : ℂ) ^ 6 / t)) : v t = 1 := by
  let V := v.integer
  let k := IsLocalRing.ResidueField V
  let ρ := IsLocalRing.residue V
  have h3 : ρ (3 : V) ≠ 0 := by
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have he : (3 : k) = 2 + 1 := by ring
    rw [map_ofNat, he, h2, zero_add]
    exact one_ne_zero
  have hv3 : v (3 : ℂ) = 1 := by
    have hu := (IsLocalRing.residue_ne_zero_iff_isUnit (3 : V)).mp h3
    simpa only [map_ofNat] using (Valuation.integer.integers v).one_of_isUnit hu
  have hlie {a : ℂ} (ha : IsIntegral ℤ a) : v a ≤ 1 :=
    (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp (ha.tower_top (A := V))
  have he : t * ((3 : ℂ) ^ 6 / t) = (3 : ℂ) ^ 6 := by field_simp [ht]
  have hv := congrArg v he
  rw [map_mul, map_pow, hv3, one_pow] at hv
  refine le_antisymm (hlie hi) ?_
  calc
    1 = v t * v ((3 : ℂ) ^ 6 / t) := hv.symm
    _ ≤ v t * 1 := mul_le_mul_of_nonneg_left (hlie hi') zero_le
    _ = v t := mul_one _

/-- Both actual level-three pullbacks at a level-six CM point are units at
every valuation of residue characteristic two. -/
theorem LevelSixCMForm.valuation_levelThree_values {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)
    [CharP (IsLocalRing.ResidueField v.integer) 2] :
    v (levelThreeAnalyticT (Q.point hd)) = 1 ∧
      v (levelThreeAnalyticT (scalePoint 2 (by decide) (Q.point hd))) = 1 := by
  obtain ⟨ht, hs, ht', hs'⟩ := Q.isIntegral_levelThree_values hd hD hsq
  exact ⟨valuation_eq_one_of_eta_integrality v (levelThreeAnalyticT_ne_zero _) ht ht',
    valuation_eq_one_of_eta_integrality v (levelThreeAnalyticT_ne_zero _) hs hs'⟩

/-- Reducing the actual two degeneracy pullbacks at a CM point gives the
level-six `J` value and its square after applying `x(t)=t+t⁻¹`, with multiplicities. -/
theorem LevelSixCMForm.etaPair_reduction {D : ℕ} (Q : LevelSixCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)
    [CharP (IsLocalRing.ResidueField v.integer) 2] :
    let z := Q.point hd
    let t₁ := levelThreeAnalyticT z
    let t₂ := levelThreeAnalyticT (scalePoint 2 (by decide) z)
    v (levelSixAnalyticU z) = 1 ∧ ∃ x₁ x₂ j : v.integer,
      (x₁ : ℂ) = t₁ + t₁⁻¹ ∧ (x₂ : ℂ) = t₂ + t₂⁻¹ ∧
      (j : ℂ) = levelSixAnalyticJ z ∧
      ({IsLocalRing.residue _ x₁, IsLocalRing.residue _ x₂} :
        Multiset (IsLocalRing.ResidueField v.integer)) =
        {IsLocalRing.residue _ j, (IsLocalRing.residue _ j) ^ 2} := by
  obtain ⟨h₁, h₂⟩ := Q.valuation_levelThree_values hd hD hsq v
  simpa only [levelSixAnalyticJ, div_eq_mul_inv] using
    etaPair_valuation v h₁ h₂ (levelThreeAnalyticT_mul_scalePoint_two (Q.point hd))
      (levelThreeAnalyticT_add_scalePoint_two (Q.point hd))

end NewmanParity
