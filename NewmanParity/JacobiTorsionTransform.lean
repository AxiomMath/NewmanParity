module

public import NewmanParity.JacobiSplitSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Level-six torsion evaluations of Zagier's Jacobi function

An ordinary cusp translates a real sixth torsion point to an integral
characteristic with even first numerator when the denominator is twelve.
On `Γ₀(6)` the elliptic lattice shift cancels the quadratic modular factor;
the remaining root of unity is exactly one.
-/

public section

open Complex ModularForm ModularGroup UpperHalfPlane
open scoped MatrixGroups ModularForm Real

namespace NewmanParity

/-- The actual value at a real sixth torsion point. -/
noncomputable def zagierJacobiSixTorsion (j : ℤ) (τ : ℍ) : ℂ :=
  zagierJacobiSix τ ((j : ℂ) / 6)

/-- The exact slash at an arbitrary integral cusp matrix, before the elliptic
argument has been shifted by its lattice. -/
theorem zagierJacobiSixTorsion_slash (j : ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    let a : ℂ := (γ 1 0 : ℂ) * (j : ℂ) / 6
    let b : ℂ := (γ 1 1 : ℂ) * (j : ℂ) / 6
    (zagierJacobiSixTorsion j ∣[(2 : ℤ)] γ) τ =
      exp (12 * π * I * a * b) *
        (exp (12 * π * I * a ^ 2 * (τ : ℂ)) * zagierJacobiSix τ (a * τ + b)) := by
  let c : ℂ := (γ 1 0 : ℂ)
  let d : ℂ := (γ 1 1 : ℂ)
  let J := denom γ τ
  let x : ℂ := (j : ℂ) / 6
  have hJ : J ≠ 0 := denom_ne_zero γ τ
  have hden : J = c * τ + d := by
    change denom γ τ = _
    rw [ModularGroup.denom_apply]
  have h := zagierJacobiSix_transform γ τ (J * x)
  rw [show J * x / J = x by field_simp] at h
  rw [SL_slash_apply, zpow_neg, zpow_ofNat]
  change zagierJacobiSix (γ • τ) x * (J ^ 2)⁻¹ = _
  rw [h]
  have hE : 12 * π * I * c * (J * x) ^ 2 / J =
      (12 * π * I * (c * x) * (d * x)) + (12 * π * I * (c * x) ^ 2 * (τ : ℂ)) := by
    field_simp [hJ]
    rw [hden]
    ring
  have harg : J * x = (c * x) * τ + d * x := by rw [hden]; ring
  change J ^ 2 * exp (12 * π * I * c * (J * x) ^ 2 / J) * _ * (J ^ 2)⁻¹ = _
  rw [hE, harg, exp_add]
  simp only [x, c, d, mul_div_assoc]
  field_simp [hJ]

private theorem intCast_gamma0_six_11_eq (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ l : ℤ, γ 1 1 = 1 + 6 * l ∨ γ 1 1 = -1 + 6 * l := by
  have hc : ((γ 1 0 : ℤ) : ZMod 6) = 0 := CongruenceSubgroup.Gamma0_mem.mp hγ
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hprod : ((γ 0 0 : ℤ) : ZMod 6) * ((γ 1 1 : ℤ) : ZMod 6) = 1 := by
    simpa only [map_sub, map_mul, map_one, Int.coe_castRingHom, hc, mul_zero, sub_zero] using
      congrArg (Int.castRingHom (ZMod 6)) hdet
  have hcheck : ∀ a d : ZMod 6, a * d = 1 → d = 1 ∨ d = -1 := by decide +kernel
  rcases hcheck _ _ hprod with hd | hd
  · have hz : ((γ 1 1 - 1 : ℤ) : ZMod 6) = 0 := by simp [Int.cast_sub, hd]
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact ⟨l, Or.inl (by omega)⟩
  · have hz : ((γ 1 1 + 1 : ℤ) : ZMod 6) = 0 := by simp [Int.cast_add, hd]
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    exact ⟨l, Or.inr (by omega)⟩

/-- Each of the six torsion evaluations has trivial multiplier on the
ordinary group `Γ₀(6)` in genuine weight two. -/
theorem zagierJacobiSixTorsion_slash_eq_self (j : ℤ) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    zagierJacobiSixTorsion j ∣[(2 : ℤ)] γ = zagierJacobiSixTorsion j := by
  ext τ
  let x : ℂ := (j : ℂ) / 6
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp hγ)
  obtain ⟨l, hl⟩ := intCast_gamma0_six_11_eq γ hγ
  let a : ℂ := (γ 1 0 : ℂ) * (j : ℂ) / 6
  let b : ℂ := (γ 1 1 : ℂ) * (j : ℂ) / 6
  have ha : a = ((k * j : ℤ) : ℂ) := by simp only [a, hk, Int.cast_mul]; push_cast; ring
  have h (u : ℂ) (hu : b = u + ((l * j : ℤ) : ℂ)) :
      (zagierJacobiSixTorsion j ∣[(2 : ℤ)] γ) τ = zagierJacobiSix τ u := by
    have harg : a * (τ : ℂ) + b = u + ((k * j : ℤ) : ℂ) * (τ : ℂ) + ((l * j : ℤ) : ℂ) := by
      rw [ha, hu]; ring
    have hE : 12 * π * I * a * b + (12 * π * I * a ^ 2 * (τ : ℂ) +
        (-(12 : ℂ) * π * I * (a ^ 2 * τ + 2 * a * u))) =
        ((-(k * (γ 1 1) * j ^ 2) +
          12 * k * l * j ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
      have hb : b = (γ 1 1 : ℂ) * (j : ℂ) / 6 := rfl
      rw [ha, show u = b - ((l * j : ℤ) : ℂ) from eq_sub_iff_add_eq.mpr hu.symm, hb]
      push_cast
      ring
    have hs := zagierJacobiSixTorsion_slash j γ τ
    change _ = exp (12 * π * I * a * b) *
      (exp (12 * π * I * a ^ 2 * (τ : ℂ)) * zagierJacobiSix τ (a * τ + b)) at hs
    rw [hs, harg, zagierJacobiSix_elliptic τ u (k * j) (l * j), ← ha,
      ← mul_assoc (exp (12 * π * I * a ^ 2 * (τ : ℂ))), ← exp_add,
      ← mul_assoc, ← exp_add, hE, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, one_mul]
  rcases hl with hl | hl
  · rw [h x (by simp only [b, x, hl, Int.cast_add, Int.cast_one, Int.cast_mul]; push_cast; ring)]
    rfl
  · have hB : b = -x + ((l * j : ℤ) : ℂ) := by
      simp only [b, x, hl, Int.cast_add, Int.cast_neg, Int.cast_one, Int.cast_mul]
      push_cast
      ring
    rw [h (-x) hB, zagierJacobiSix_neg_elliptic]
    rfl

end NewmanParity
