module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Multiset.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.Ring

/-!
# The characteristic-two comparison of the eta coordinates

The two reductions of the level-three coordinates are the roots `U` and `U²`, with
multiplicities. Applying `x(t) = t + t⁻¹` maps these roots to the reduced level-six trace
coordinate and its Frobenius image.
-/

public section

namespace NewmanParity

private theorem pair_eq_of_sum_mul {K : Type*} [Field K] {x y a b : K}
    (hsum : x + y = a + b) (hmul : x * y = a * b) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hzero : (x - a) * (x - b) = 0 := by
    calc
      _ = x ^ 2 - (a + b) * x + a * b := by ring
      _ = 0 := by rw [← hsum, ← hmul]; ring
  rcases mul_eq_zero.mp hzero with hx | hx
  · have hx' := sub_eq_zero.mp hx
    exact Or.inl ⟨hx', add_left_cancel (hx' ▸ hsum)⟩
  · have hx' := sub_eq_zero.mp hx
    exact Or.inr ⟨hx', add_left_cancel (by simpa only [hx', add_comm a b] using hsum)⟩

/-- In characteristic two, the reduced symmetric identities determine the two values
of `t + t⁻¹`, counting multiplicity. -/
theorem etaPair_charTwo {K : Type*} [Field K] [CharP K 2] {t₁ t₂ U : K}
    (hprod : t₁ * t₂ = U ^ 3) (hsum : t₁ + t₂ = U ^ 2 + U) :
    ({t₁ + t₁⁻¹, t₂ + t₂⁻¹} : Multiset K) = {U + U⁻¹, (U + U⁻¹) ^ 2} := by
  have hs : t₁ + t₂ = U + U ^ 2 := hsum.trans (add_comm _ _)
  have hm : t₁ * t₂ = U * U ^ 2 := hprod.trans (by ring)
  have hFrob : U ^ 2 + (U ^ 2)⁻¹ = (U + U⁻¹) ^ 2 := by
    rw [add_pow_char _ _ 2, inv_pow]
  rcases pair_eq_of_sum_mul hs hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hFrob]
  · rw [hFrob, Multiset.pair_comm]

private theorem map_coe_unit_inv {R K : Type*} [CommRing R] [Field K]
    (ρ : R →+* K) (a : Rˣ) : ρ (↑a⁻¹ : R) = (ρ (a : R))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

/-- The symmetric eta identities are preserved by reduction to a characteristic-two residue
field. This is a statement about elements already known to be units in the ring of reduction. -/
theorem etaPair_reduction {R K : Type*} [CommRing R] [Field K] [CharP K 2]
    (ρ : R →+* K) (t₁ t₂ U : Rˣ)
    (hprod : (t₁ : R) * (t₂ : R) = (U : R) ^ 3)
    (hsum : (t₁ : R) + (t₂ : R) = (U : R) ^ 2 + 9 * (U : R)) :
    ({ρ ((t₁ : R) + (↑t₁⁻¹ : R)), ρ ((t₂ : R) + (↑t₂⁻¹ : R))} : Multiset K) =
      {ρ ((U : R) + 4 + 81 * (↑U⁻¹ : R)), (ρ ((U : R) + 4 + 81 * (↑U⁻¹ : R))) ^ 2} := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by ring, h2, zero_mul]
  have h9 : (9 : K) = 1 := by rw [show (9 : K) = 4 * 2 + 1 by ring, h2, mul_zero, zero_add]
  have h81 : (81 : K) = 1 := by rw [show (81 : K) = 40 * 2 + 1 by ring, h2, mul_zero, zero_add]
  have hm : ρ (t₁ : R) * ρ (t₂ : R) = (ρ (U : R)) ^ 3 := by
    simpa only [map_mul, map_pow] using congrArg ρ hprod
  have hs : ρ (t₁ : R) + ρ (t₂ : R) = (ρ (U : R)) ^ 2 + ρ (U : R) := by
    simpa only [map_add, map_mul, map_pow, map_ofNat, h9, one_mul] using congrArg ρ hsum
  simpa only [map_add, map_mul, map_ofNat, map_coe_unit_inv, h4, add_zero, h81, one_mul]
    using etaPair_charTwo hm hs


private theorem etaCube_valuation {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) {t₁ t₂ U : L} (h₁ : v t₁ = 1) (h₂ : v t₂ = 1)
    (hprod : t₁ * t₂ = U ^ 3) : v U = 1 := by
  have h := congrArg v hprod
  rw [map_mul, map_pow, h₁, h₂, mul_one] at h
  apply (pow_left_strictMonoOn₀ (M₀ := Γ₀) (show (3 : ℕ) ≠ 0 by decide)).injOn
    (show v U ∈ {x | (0 : Γ₀) ≤ x} from zero_le) (show (1 : Γ₀) ∈ {x | 0 ≤ x} from zero_le)
  simpa only [one_pow] using h.symm

private theorem exists_unit_of_valuation_eq_one {L Γ₀ : Type*}
    [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀) {x : L} (hx : v x = 1) :
    ∃ a : v.integerˣ, ((a : v.integer) : L) = x := by
  let y : v.integer := ⟨x, hx.le⟩
  obtain ⟨a, ha⟩ := ((Valuation.integer.integers v).isUnit_of_one' (x := y) hx)
  exact ⟨a, congrArg Subtype.val ha⟩

/-- If both level-three coordinates have valuation one, so does `U`. In residue
characteristic two the reductions of `t₁ + t₁⁻¹` and `t₂ + t₂⁻¹` are the reduction of
`U + 4 + 81U⁻¹` and its square, with multiplicities. The symmetric identities are taken
in the valued field, before reducing. -/
theorem etaPair_valuation {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) [CharP (IsLocalRing.ResidueField v.integer) 2] {t₁ t₂ U : L}
    (h₁ : v t₁ = 1) (h₂ : v t₂ = 1) (hprod : t₁ * t₂ = U ^ 3)
    (hsum : t₁ + t₂ = U ^ 2 + 9 * U) :
    v U = 1 ∧ ∃ x₁ x₂ j : v.integer, (x₁ : L) = t₁ + t₁⁻¹ ∧ (x₂ : L) = t₂ + t₂⁻¹ ∧
      (j : L) = U + 4 + 81 * U⁻¹ ∧
      ({IsLocalRing.residue _ x₁, IsLocalRing.residue _ x₂} :
        Multiset (IsLocalRing.ResidueField v.integer)) =
        {IsLocalRing.residue _ j, (IsLocalRing.residue _ j) ^ 2} := by
  have hU := etaCube_valuation v h₁ h₂ hprod
  obtain ⟨a, ha⟩ := exists_unit_of_valuation_eq_one v h₁
  obtain ⟨b, hb⟩ := exists_unit_of_valuation_eq_one v h₂
  obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one v hU
  have hp : (a : v.integer) * (b : v.integer) = (u : v.integer) ^ 3 := by
    apply Subtype.ext
    simpa only [Subring.coe_mul, Subring.coe_pow, ha, hb, hu] using hprod
  have coe_nine : ((9 : v.integer) : L) = 9 := map_ofNat v.integer.subtype 9
  have hs : (a : v.integer) + (b : v.integer) = (u : v.integer) ^ 2 + 9 * (u : v.integer) := by
    apply Subtype.ext
    simpa only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, coe_nine, ha, hb, hu] using hsum
  have hinv (c : v.integerˣ) : ((↑c⁻¹ : v.integer) : L) = ((c : v.integer) : L)⁻¹ :=
    map_coe_unit_inv v.integer.subtype c
  refine ⟨hU, (a : v.integer) + ↑a⁻¹, (b : v.integer) + ↑b⁻¹,
    (u : v.integer) + 4 + 81 * ↑u⁻¹, ?_, ?_, ?_, ?_⟩
  · simp only [Subring.coe_add, hinv, ha]
  · simp only [Subring.coe_add, hinv, hb]
  · have h4 : ((4 : v.integer) : L) = 4 := map_ofNat v.integer.subtype 4
    have h81 : ((81 : v.integer) : L) = 81 := map_ofNat v.integer.subtype 81
    simp only [Subring.coe_add, Subring.coe_mul, h4, h81, hinv, hu]
  · exact etaPair_reduction (IsLocalRing.residue v.integer) a b u hp hs

end NewmanParity
