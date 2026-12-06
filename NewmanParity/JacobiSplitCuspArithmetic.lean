module

public import NewmanParity.JacobiEtaCuspSeries
public import NewmanParity.JacobiSplitModularForm
public import NewmanParity.CosetSlashExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bounded denominators at every split Jacobi cusp

At a cusp, the determinant-24 factorization sends the component parameter
`q₍₂₄₎` to a root of unity times a positive integral power of `q₍₅₇₆₎`.
After taking the fourth power, multiplication by one positive integer
clears both the matrix factor and the affine denominator.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm Function PowerSeries
open scoped MatrixGroups ModularForm Real BigOperators

namespace NewmanParity

/-- The holomorphic level-576 form after clearing the common odd denominator
of its width-one split coefficients. -/
noncomputable def splitJacobiOddClearedFourthForm :
    ModularForm (CongruenceSubgroup.Gamma0 576) 8 :=
  ((3 : ℂ)^6)^4 • splitJacobiEtaFourthModularForm

/-- Its integral expansion at infinity, retaining the genuine split series. -/
@[expose] noncomputable def splitJacobiOddClearedFourthSeries : PowerSeries ℤ :=
  (splitJacobiOddClearedSeries.expand 24 (by decide)) ^ 4

private theorem splitJacobiOddClearedFourthForm_apply (z : ℍ) :
    splitJacobiOddClearedFourthForm z = ((3 : ℂ)^6 * splitJacobiEta z)^4 := by
  rw [splitJacobiOddClearedFourthForm, ModularForm.smul_apply, smul_eq_mul,
    splitJacobiEtaFourthModularForm_apply, mul_pow]

private theorem splitLevel_period_one : (1 : ℝ) ∈
    ((CongruenceSubgroup.Gamma0 576 : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples _

/-- The formal all-degree series at infinity is the actual analytic expansion. -/
theorem map_splitJacobiOddClearedFourthSeries :
    PowerSeries.map (Int.castRingHom ℂ) splitJacobiOddClearedFourthSeries =
      qExpansion 1 splitJacobiOddClearedFourthForm := by
  ext m
  refine ModularFormClass.qExpansion_coeff_unique (f := splitJacobiOddClearedFourthForm)
    (c := fun j ↦ (PowerSeries.map (Int.castRingHom ℂ) splitJacobiOddClearedFourthSeries).coeff j)
    one_pos splitLevel_period_one ?_ m
  intro z
  have h := (hasSum_splitJacobiOddClearedSeries z).pow 4
  simpa only [PowerSeriesHasSum, splitJacobiOddClearedFourthSeries, map_pow, smul_eq_mul,
    splitJacobiOddClearedFourthForm_apply] using h

private theorem affine_qParam {a b d : ℤ} (ha : 0 < a) (hd : 0 < d) (had : a * d = 24)
    (z : ℍ) {w : ℍ} (hw : (w : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ)) :
    Periodic.qParam 24 (w : ℂ) =
      splitCuspRoot ^ (a * b) * Periodic.qParam 576 (z : ℂ) ^ (a.toNat ^ 2) := by
  rw [hw, splitCuspRoot, Periodic.qParam, Periodic.qParam, ← exp_intCast_mul,
    ← exp_natCast_mul, ← exp_add]
  congr 1
  have hcast : (a.toNat : ℂ) = (a : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg ha.le)
  have hprod : (a : ℂ) * (d : ℂ) = (24 : ℂ) := by exact_mod_cast had
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [hcast]
  field_simp [hd']
  linear_combination -24 * ((a : ℂ) * z + b) * hprod

private theorem map_rescale_powerSeries {A : Type*} [CommRing A]
    (c : A →+* ℂ) (v : A) (P : PowerSeries A) :
    PowerSeries.map c (PowerSeries.rescale v P) =
      PowerSeries.rescale (c v) (PowerSeries.map c P) := by
  ext n
  simp only [coeff_map, coeff_rescale, map_mul, map_pow]

private theorem splitEta_at (z : ℍ) :
    splitJacobiEta z = etaThetaComponent (scalePoint 24 (by decide) z) 1 := by
  rw [splitJacobiEta, splitJacobiScalar_eq_one, etaThetaComponent, mul_comm]
  rfl

/-- At every cusp, one nonzero rational integer clears the entire expansion
of the odd-cleared split fourth power over any coefficient ring lifting the
common root of unity. -/
theorem exists_splitJacobiOddClearedCuspLift {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) (hζ : c (ζ : A) = splitCuspRoot)
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 576) :
    ∃ b : ℕ, 0 < b ∧ ∃ P : PowerSeries A,
      PowerSeries.map c P = (b : ℂ) • qExpansion 576
        (cosetSlash (CongruenceSubgroup.Gamma0 576) splitJacobiOddClearedFourthForm q) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  let γ := g⁻¹
  obtain ⟨δ, a, t, d, w, ha, hd, had, _, hw, hscale, hdenom⟩ :=
    scalePoint_cusp_factor_affine 24 (by decide) γ
  obtain ⟨D, M, hD, hM⟩ := exists_etaThetaComponent_cusp_matrix c ζ hζ δ
  let u : Aˣ := ζ ^ (a * t)
  have hu : c (u : A) = splitCuspRoot ^ (a * t) := by
    change (↑(Units.map c.toMonoidHom (ζ ^ (a*t))) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    change (c (ζ : A)) ^ (a*t) = _
    rw [hζ]
  let k := a.toNat ^ 2
  have hk : k ≠ 0 := pow_ne_zero _ (by omega : a.toNat ≠ 0)
  let T (s : Fin 12) : PowerSeries A :=
    (PowerSeries.rescale (u : A)
      (PowerSeries.map (Int.castRingHom A) (etaThetaIntegralSeries s))).expand k hk
  let P : PowerSeries A := ∑ s, C (M 1 s) * T s
  let B : ℕ := d.toNat ^ 8 * D
  have hB : 0 < B := Nat.mul_pos (pow_pos (by omega : 0 < d.toNat) _) hD
  refine ⟨B, hB, P^4, ?_⟩
  let _ := CongruenceSubgroup.Gamma_normal 576
  let F : ModularForm (CongruenceSubgroup.Gamma 576) 8 :=
    cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 576) splitJacobiOddClearedFourthForm
      (QuotientGroup.mk g)
  have hper : (576 : ℝ) ∈
      (CongruenceSubgroup.Gamma 576 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  change PowerSeries.map c (P^4) = (B : ℂ) • qExpansion 576 F
  rw [← ModularForm.qExpansion_smul (by norm_num : (0 : ℝ) < 576) hper]
  ext n
  refine ModularFormClass.qExpansion_coeff_unique (f := (B : ℂ) • F)
    (c := fun j ↦ (PowerSeries.map c (P^4)).coeff j)
    (by norm_num : (0 : ℝ) < 576) hper ?_ n
  intro z
  have hq : Periodic.qParam 24 (w z : ℂ) =
      c (u : A) * Periodic.qParam 576 (z : ℂ)^k := by
    rw [hu]
    exact affine_qParam ha hd (by simpa using had) z (hw z)
  have hs (s : Fin 12) : PowerSeriesHasSum (PowerSeries.map c (T s))
      (Periodic.qParam 576 z) ((3 : ℂ)^6 * etaThetaComponent (w z) s) := by
    have h := hasSum_etaThetaIntegralSeries s (w z)
    rw [hq] at h
    have hcast : c.comp (Int.castRingHom A) = Int.castRingHom ℂ := by ext n <;> simp
    have hmap (Q : PowerSeries ℤ) : PowerSeries.map c (PowerSeries.map (Int.castRingHom A) Q) =
        PowerSeries.map (Int.castRingHom ℂ) Q := by
      change ((PowerSeries.map c).comp (PowerSeries.map (Int.castRingHom A))) Q = _
      rw [← PowerSeries.map_comp, hcast]
    simpa only [T, PowerSeries.map_expand, map_rescale_powerSeries, hmap]
      using (h.rescale.expand hk)
  let S₁ : ℂ := ∑ s, c (M 1 s) * ((3 : ℂ)^6 * etaThetaComponent (w z) s)
  have hP : PowerSeriesHasSum (PowerSeries.map c P) (Periodic.qParam 576 z) S₁ := by
    simpa only [P, S₁, map_sum, map_mul, PowerSeries.map_C] using
      PowerSeriesHasSum.sum Finset.univ (fun s _ ↦ (hs s).C_mul (c (M 1 s)))
  have htrans : (3 : ℂ)^6 * splitJacobiEta (γ • z) =
      jacobiDenom δ (w z)^2 * (Classical.choose (hM (w z))) * S₁ := by
    rw [splitEta_at, hscale]
    have h := (Classical.choose_spec (hM (w z))).2 1
    rw [h]
    simp only [S₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  have hcomp : ((B : ℂ) • F) z = S₁^4 := by
    have hC := (Classical.choose_spec (hM (w z))).1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hdcast : (d.toNat : ℂ) = (d : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg hd.le)
    change (B : ℂ) * cosetSlash _ splitJacobiOddClearedFourthForm (QuotientGroup.mk g) z = _
    rw [cosetSlash_mk, SL_slash_apply, splitJacobiOddClearedFourthForm_apply,
      htrans, mul_pow, mul_pow, ← pow_mul, hC, jacobiDenom_eq, hdenom]
    simp only [B, Nat.cast_mul, Nat.cast_pow, hdcast, zpow_neg, zpow_ofNat, div_pow]
    field_simp [hd', hD', denom_ne_zero γ z]
    dsimp only [γ]
    norm_num only [Nat.reduceMul]
    ring
  rw [hcomp]
  simpa only [PowerSeriesHasSum, map_pow, smul_eq_mul] using hP.pow 4

end NewmanParity
