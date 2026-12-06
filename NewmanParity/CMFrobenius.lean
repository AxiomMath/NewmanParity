import NewmanParity.CMResidueSeparability
import NewmanParity.CMPrimeClassProducts

/-!
# Frobenius on the actual ordinary CM residue cycle

At a unit value of the level-two eta coordinate, the source and target
reduce to that coordinate and its square. The two possible choices of the
unit cycle translate by inverse prime classes; this avoids assuming an
orientation of the otherwise arbitrary common place above two.
-/

open NumberField UpperHalfPlane

namespace NewmanParity

private theorem residue_scaleTwo_eq_sq_of_unit (z : ℍ)
    (h₁ : IsIntegral ℤ (modularJ z))
    (h₂ : IsIntegral ℤ (modularJ (scalePoint 2 (by decide) z)))
    (hr : complexTwoValuationSubring.valuation (levelTwoAnalyticR z) = 1) :
    complexTwoResidueMap ⟨modularJ (scalePoint 2 (by decide) z), h₂⟩ =
      complexTwoResidueMap ⟨modularJ z, h₁⟩ ^ 2 := by
  let A := complexTwoValuationSubring
  let ρ := IsLocalRing.residue A
  let j₁ := complexIntegralToValuationSubring A ⟨modularJ z, h₁⟩
  let j₂ := complexIntegralToValuationSubring A ⟨modularJ (scalePoint 2 (by decide) z), h₂⟩
  let r : A := ⟨levelTwoAnalyticR z, (A.valuation_le_one_iff _).mp hr.le⟩
  have h0 : ρ r ≠ 0 := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    ((A.valuation_eq_one_iff r).mpr hr)
  have hsource : (r + 256) ^ 3 = j₁ * r ^ 2 := by
    apply Subtype.ext
    change (levelTwoAnalyticR z + 256) ^ 3 = modularJ z * levelTwoAnalyticR z ^ 2
    exact ((eq_div_iff (pow_ne_zero _ (levelTwoAnalyticR_ne_zero z))).mp
      (modularJ_eq_levelTwoSourceJ z)).symm
  have htarget : (r + 16) ^ 3 = j₂ * r := by
    apply Subtype.ext
    change (levelTwoAnalyticR z + 16) ^ 3 =
      modularJ (scalePoint 2 (by decide) z) * levelTwoAnalyticR z
    exact ((eq_div_iff (levelTwoAnalyticR_ne_zero z)).mp (modularJ_scaleTwo_eq_levelTwoTargetJ z)).symm
  have h256 : (256 : ComplexTwoResidue) = 0 := by
    rw [show (256 : ComplexTwoResidue) = 2 ^ 8 by norm_num, CharP.ofNat_eq_zero _ 2]
    norm_num
  have h16 : (16 : ComplexTwoResidue) = 0 := by
    rw [show (16 : ComplexTwoResidue) = 2 ^ 4 by norm_num, CharP.ofNat_eq_zero _ 2]
    norm_num
  have hs : (ρ r) ^ 3 = ρ j₁ * (ρ r) ^ 2 := by
    simpa only [map_mul, map_pow, map_add, map_ofNat, h256, add_zero] using congrArg ρ hsource
  have ht : (ρ r) ^ 3 = ρ j₂ * ρ r := by
    simpa only [map_mul, map_pow, map_add, map_ofNat, h16, add_zero] using congrArg ρ htarget
  change ρ j₂ = (ρ j₁) ^ 2
  rw [show ρ j₂ = (ρ r) ^ 2 from mul_right_cancel₀ h0 (ht.symm.trans (pow_succ _ _)),
    show ρ j₁ = ρ r from mul_right_cancel₀ (pow_ne_zero _ h0)
      (hs.symm.trans (pow_succ' _ _))]

section Cycles

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "j" => cmClassJResidue hD hsq
local notation "p₂" => cmSplitPrimeClass hD hsq 2 (by decide) 0

private theorem orientation_one' : (1 : ZMod 12) = 1 ∨
    (1 : ZMod 12) = 5 ∨ (1 : ZMod 12) = 7 ∨ (1 : ZMod 12) = 11 := Or.inl rfl

local notation "e₁" => cmClassTwoStep hd hD hsq 1 orientation_one'

private theorem cmClassTwoStep_orientation_cases :
    (∀ A : Cl, e₁ A = A * p₂) ∨ (∀ A : Cl, e₁ A = A / p₂) := by
  let Q := cmClassTwoForm hd hD hsq 1 orientation_one' (1 : Cl)
  have h₄ := cmClassTwoForm_level hd hD hsq 1 orientation_one' 1
  have h₂ : (2 : ℤ) ∣ Q.a := (show (2 : ℤ) ∣ 4 by decide).trans h₄
  have hroot := Q.orderConstant_root_mod hD 2 h₂
  have hclass (m : ℤ) (hm : (Q.orderConstant : ZMod 2) = m) :
      cmSplitPrimeClass hD hsq 2 (by decide) Q.orderConstant =
        cmSplitPrimeClass hD hsq 2 (by decide) m := by
    unfold cmSplitPrimeClass
    congr 1
    apply Units.ext
    simp only [coe_cmOrientedFractionalIdeal, cmOrientedIdeal_eq_of_eq_mod D hD hsq 2 _ _ hroot hm]
  have hc : (Q.orderConstant : ZMod 2) = 0 ∨ (Q.orderConstant : ZMod 2) = 1 :=
    (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _
  rcases hc with hc | hc
  · right
    intro A
    change A / cmSplitPrimeClass hD hsq 2 (by decide) Q.orderConstant = A / p₂
    rw [hclass 0 (by simpa only [Int.cast_zero] using hc)]
  · left
    intro A
    change A / cmSplitPrimeClass hD hsq 2 (by decide) Q.orderConstant = A * p₂
    rw [hclass 1 (by simpa only [Int.cast_one] using hc), div_eq_mul_inv,
      ← cmSplitPrimeClass_zero_eq_inv_one hD hsq 2 (by decide) (Or.inl rfl)]

private theorem iterate_eq_mul_pow (p : Cl) (e : Equiv.Perm Cl) (he : ∀ B, e B = B * p)
    (n : ℕ) (A : Cl) : (e : Cl → Cl)^[n] A = A * p ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', he, ih, pow_succ, mul_assoc]

private theorem mul_orientation_of_inverse (e : Equiv.Perm Cl) (p : Cl)
    (he : ∀ B, e B = B * p) (B : Cl) : e.symm B = B * p⁻¹ := by
  apply eq_mul_inv_iff_mul_eq.mpr
  simpa only [Equiv.apply_symm_apply] using (he (e.symm B)).symm

include hd in
/-- The `2^n`-power Frobenius on a CM singular modulus is either
translation by the `n`th power of the root-zero prime class at two, or
translation by its inverse. The choice is fixed along that cycle. -/
theorem cmClassJResidue_frobenius_power (A : Cl) :
    (∀ n : ℕ, j (A * p₂ ^ n) = j A ^ (2 ^ n)) ∨
      (∀ n : ℕ, j (A / p₂ ^ n) = j A ^ (2 ^ n)) := by
  obtain ⟨e, z, he, hJ, hJ₂, hv, hu⟩ := exists_cmClassJ_unit_cycle_with_orientation hd hD hsq A
  have hunit (n : ℕ) :
      complexTwoValuationSubring.valuation (levelTwoAnalyticR (z ((e : Cl → Cl)^[n] A))) = 1 := by
    induction n with
    | zero => exact hu
    | succ n ih => rw [Function.iterate_succ_apply', hv, ih]
  have hpow (n : ℕ) : j ((e : Cl → Cl)^[n] A) = j A ^ (2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      let B := (e : Cl → Cl)^[n] A
      have h₁ : IsIntegral ℤ (modularJ (z B)) := hJ B ▸ cmClassJ_isIntegral D hD hsq B
      have h₂ : IsIntegral ℤ (modularJ (scalePoint 2 (by decide) (z B))) :=
        hJ₂ B ▸ cmClassJ_isIntegral D hD hsq (e B)
      have hfrob := residue_scaleTwo_eq_sq_of_unit (z B) h₁ h₂ (hunit n)
      have hr₁ : complexTwoResidueMap ⟨modularJ (z B), h₁⟩ = j B :=
        congrArg complexTwoResidueMap (Subtype.ext (hJ B))
      have hr₂ : complexTwoResidueMap ⟨modularJ (scalePoint 2 (by decide) (z B)), h₂⟩ = j (e B) :=
        congrArg complexTwoResidueMap (Subtype.ext (hJ₂ B))
      rw [hr₁, hr₂, ih] at hfrob
      rw [Function.iterate_succ_apply', pow_succ, pow_mul]
      exact hfrob
  have hdir : (∀ B, e B = B * p₂) ∨ (∀ B, e B = B * p₂⁻¹) := by
    rcases cmClassTwoStep_orientation_cases hd hD hsq with hm | hm
    · rcases he with rfl | rfl
      · exact Or.inl hm
      · exact Or.inr (mul_orientation_of_inverse e₁ p₂ hm)
    · have hm' (B : Cl) : e₁ B = B * p₂⁻¹ := by rw [hm, div_eq_mul_inv]
      rcases he with rfl | rfl
      · exact Or.inr hm'
      · exact Or.inl (by simpa only [inv_inv] using mul_orientation_of_inverse e₁ p₂⁻¹ hm')
  rcases hdir with hm | hm
  · exact Or.inl (fun n ↦ iterate_eq_mul_pow p₂ e hm n A ▸ hpow n)
  · refine Or.inr fun n ↦ ?_
    have h := iterate_eq_mul_pow p₂⁻¹ e hm n A ▸ hpow n
    simpa only [div_eq_mul_inv, inv_pow] using h

end Cycles

end NewmanParity
