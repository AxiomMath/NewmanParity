module

public import NewmanParity.LevelOneIntegral
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# The level-one Sturm bound after reduction

Subtract the constant coefficient times an integral Eisenstein monomial. The
result is a cusp form and can be divided by the discriminant, which has a
unit leading coefficient. This lowers both weight and order and proves the
level-one bound after reduction by induction.
-/

public section

namespace NewmanParity

open UpperHalfPlane ModularForm EisensteinSeries
open scoped MatrixGroups ENat

variable {A K : Type*} [CommRing A] [CommRing K] [IsDomain K]

private theorem constantCoeff_map_ringHom {B : Type*} [Semiring B] (φ : A →+* B)
    (F : PowerSeries A) : (PowerSeries.map φ F).constantCoeff = φ F.constantCoeff := rfl

private theorem map_intSeries (c : A →+* ℂ) (F : PowerSeries ℤ) :
    PowerSeries.map c (PowerSeries.map (Int.castRingHom A) F) =
      PowerSeries.map (Int.castRingHom ℂ) F := by
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, (c.comp (Int.castRingHom A)).eq_intCast']

private theorem exists_eisensteinMonomial_of_even (c : A →+* ℂ) {k : ℕ}
    (hk : Even k) (hk2 : k ≠ 2) :
    ∃ (e : ModularForm 𝒮ℒ (k : ℤ)) (E : PowerSeries A),
      PowerSeries.map c E = qExpansion 1 e ∧ E.constantCoeff = 1 := by
  have hk' : k % 2 = 0 := Nat.even_iff.mp hk
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, k = 4 * a + 6 * b := by
    by_cases h : k % 4 = 0
    · exact ⟨k / 4, 0, by omega⟩
    · exact ⟨(k - 6) / 4, 1, by omega⟩
  have hw : a * (4 : ℤ) + b * (6 : ℤ) = (k : ℤ) := by
    exact_mod_cast (by omega : a * 4 + b * 6 = k)
  refine ⟨ModularForm.mcast hw ((ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b)),
    PowerSeries.map (Int.castRingHom A) (E4SeriesInt ^ a * E6SeriesInt ^ b), ?_, ?_⟩
  · simp only [map_intSeries, map_mul, map_pow, map_E4SeriesInt_complex, map_E6SeriesInt_complex,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  · simp [constantCoeff_map_ringHom]

private theorem exists_factor_deltaSeries_of_constantCoeff_zero {F : PowerSeries A}
    (hF : F.constantCoeff = 0) : ∃ G : PowerSeries A, F = deltaSeries A * G := by
  obtain ⟨B, hB⟩ := PowerSeries.X_dvd_iff.mpr hF
  let U := etaProduct A ^ 24
  have hU : U.constantCoeff = 1 := by simp [U]
  refine ⟨B * U.invOfUnit 1, ?_⟩
  change F = PowerSeries.X * U * (B * U.invOfUnit 1)
  calc
    F = PowerSeries.X * B := hB
    _ = (PowerSeries.X * B) * (U * U.invOfUnit 1) := by
      rw [PowerSeries.mul_invOfUnit U 1 (by simpa using hU), mul_one]
    _ = _ := by ac_rfl

private theorem integral_discriminantEquiv {k : ℤ} {f : ModularForm 𝒮ℒ k}
    {c : A →+* ℂ} {F : PowerSeries A}
    (hF : PowerSeries.map c F = qExpansion 1 f) (hF0 : F.constantCoeff = 0)
    (hf0 : (qExpansion 1 f).coeff 0 = 0) :
    ∃ G : PowerSeries A,
      PowerSeries.map c G =
        qExpansion 1 (CuspForm.discriminantEquiv (ModularForm.toCuspForm f hf0)) ∧
        F = deltaSeries A * G := by
  obtain ⟨G, hG⟩ := exists_factor_deltaSeries_of_constantCoeff_zero hF0
  refine ⟨G, ?_, hG⟩
  have h := congrArg (PowerSeries.map c) hG
  change PowerSeries.map c F = PowerSeries.map c (deltaSeries A * G) at h
  rw [hF, map_mul, map_deltaSeries, ← qExpansion_discriminant_eq_deltaSeries,
    ModularForm.qExpansion_eq_qExpansion_discriminant_mul f hf0] at h
  have hne : qExpansion 1 ModularForm.discriminant ≠ 0 := by
    intro hz
    simpa [hz] using ModularForm.discriminant_qExpansion_coeff_one
  exact (mul_left_cancel₀ hne h).symm

private theorem order_deltaSeries (K : Type*) [CommRing K] [IsDomain K] :
    (deltaSeries K).order = 1 := by
  have hU : (etaProduct K ^ 24).order = 0 := by
    by_contra hz
    have h := PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hz
    simp at h
  rw [deltaSeries, PowerSeries.order_mul, PowerSeries.order_X, hU, add_zero]

omit [IsDomain K] in
private theorem reduction_eq_zero_of_form_eq_zero {k : ℤ} {f : ModularForm 𝒮ℒ k}
    {c : A →+* ℂ} (hc : Function.Injective c) (ρ : A →+* K) {F : PowerSeries A}
    (hF : PowerSeries.map c F = qExpansion 1 f) (hf : f = 0) : PowerSeries.map ρ F = 0 := by
  have h : F = 0 := PowerSeries.map_injective c hc (by simpa [hf, qExpansion_zero] using hF)
  simp [h]

private theorem sturm_levelOne_nat (c : A →+* ℂ) (hc : Function.Injective c) (ρ : A →+* K)
    (k : ℕ) (f : ModularForm 𝒮ℒ (k : ℤ))
    (F : PowerSeries A) (hF : PowerSeries.map c F = qExpansion 1 f)
    (hord : (↑(k / 12) : ℕ∞) < (PowerSeries.map ρ F).order) : PowerSeries.map ρ F = 0 := by
  induction k using Nat.strong_induction_on generalizing F with | _ k ih =>
  by_cases hk : Even k
  · by_cases hk2 : k = 2
    · subst k
      exact reduction_eq_zero_of_form_eq_zero hc ρ hF
        (rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero f)
    obtain ⟨e, E, hE, hE0⟩ := exists_eisensteinMonomial_of_even c hk hk2
    let a := F.constantCoeff
    let f' := f - c a • e
    let F' := F - PowerSeries.C a * E
    have hF' : PowerSeries.map c F' = qExpansion 1 f' := by
      let q := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL (k : ℤ)
      change PowerSeries.map c (F - PowerSeries.C a * E) = q (f - c a • e)
      rw [map_sub, map_sub, map_mul]
      simp only [q, ModularForm.qExpansionAddHom_apply, hF, hE, PowerSeries.map_C,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.smul_eq_C_mul]
    have hF'0 : F'.constantCoeff = 0 := by simp [F', hE0, a]
    have hf'0 : (qExpansion 1 f').coeff 0 = 0 := by
      rw [← hF', PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_map_ringHom, hF'0, map_zero]
    have ha : ρ a = 0 := by
      have h0 := PowerSeries.coeff_of_lt_order 0 ((Nat.cast_nonneg _).trans_lt hord)
      rwa [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_map_ringHom] at h0
    have hm : PowerSeries.map ρ F' = PowerSeries.map ρ F := by
      simp [F', ha]
    obtain ⟨G, hG, hfac⟩ := integral_discriminantEquiv hF' hF'0 hf'0
    have hfac' : PowerSeries.map ρ F = deltaSeries K * PowerSeries.map ρ G := by
      rw [← hm, hfac, map_mul, map_deltaSeries]
    rw [hfac']
    suffices PowerSeries.map ρ G = 0 by simp [this]
    set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm f' hf'0)
    by_cases hk12 : 12 ≤ k
    · have hcast : (k : ℤ) - 12 = ((k - 12 : ℕ) : ℤ) := by omega
      let g' := ModularForm.mcast hcast g
      have hG' : PowerSeries.map c G = qExpansion 1 g' := hG
      apply ih (k - 12) (by omega) g' G hG'
      have hdiv : k / 12 = (k - 12) / 12 + 1 := by omega
      rw [hfac', PowerSeries.order_mul, order_deltaSeries, add_comm 1,
        hdiv, Nat.cast_add, Nat.cast_one] at hord
      exact (ENat.add_lt_add_iff_right (ENat.natCast_ne_top 1)).mp hord
    · exact reduction_eq_zero_of_form_eq_zero hc ρ hG
        (rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero (by omega)) g)
  · have ho : Odd (k : ℤ) := by
      have ho' : Odd k := Nat.not_even_iff_odd.mp hk
      exact_mod_cast ho'
    exact reduction_eq_zero_of_form_eq_zero hc ρ hF (ModularForm.levelOne_odd_weight_eq_zero ho f)

/-- The level-one Sturm bound for a coefficient ring embedded in `ℂ` and a
reduction homomorphism to a domain. -/
theorem sturm_bound_reduction_levelOne (c : A →+* ℂ) (hc : Function.Injective c)
    (ρ : A →+* K) {k : ℤ} (f : ModularForm 𝒮ℒ k) (F : PowerSeries A)
    (hF : PowerSeries.map c F = qExpansion 1 f)
    (hord : (↑(k.toNat / 12) : ℕ∞) < (PowerSeries.map ρ F).order) :
    PowerSeries.map ρ F = 0 := by
  rcases lt_or_ge k 0 with hk | hk
  · exact reduction_eq_zero_of_form_eq_zero hc ρ hF
      (rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero hk) f)
  · lift k to ℕ using hk
    exact sturm_levelOne_nat c hc ρ k f F hF (by simpa using hord)

/-- The integral width-one expansion of a level-one form is zero modulo two
if all coefficients through `⌊k/12⌋` vanish modulo two. -/
theorem sturm_bound_modTwo_levelOne {k : ℤ} (f : ModularForm 𝒮ℒ k) (F : PowerSeries ℤ)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f)
    (hord : (↑(k.toNat / 12) : ℕ∞) < (PowerSeries.map (Int.castRingHom (ZMod 2)) F).order) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) F = 0 :=
  sturm_bound_reduction_levelOne (Int.castRingHom ℂ) Int.cast_injective
    (Int.castRingHom (ZMod 2)) f F hF hord

omit [IsDomain K] in
private theorem map_E4SeriesInt_charTwo (ρ : A →+* K) [CharP K 2] :
    PowerSeries.map ρ (PowerSeries.map (Int.castRingHom A) E4SeriesInt) = 1 := by
  let ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
  have hc : ρ.comp (Int.castRingHom A) = ι.comp (Int.castRingHom (ZMod 2)) := by
    ext n
    simp
  rw [← RingHom.comp_apply, ← PowerSeries.map_comp, hc, PowerSeries.map_comp,
    RingHom.comp_apply, map_E4SeriesInt_modTwo, map_one]

/-- At weight `12r` a level-one integral Fourier expansion reduces in
characteristic two to a polynomial of degree at most `r` in the discriminant.
The proof subtracts the constant coefficient times `E₄^(3r)` and divides by `Δ`. -/
theorem exists_polynomial_delta_of_levelOne_reduction (c : A →+* ℂ)
    (hc : Function.Injective c) (ρ : A →+* K) [CharP K 2] (r : ℕ)
    (f : ModularForm 𝒮ℒ (12 * (r : ℤ))) (F : PowerSeries A)
    (hF : PowerSeries.map c F = qExpansion 1 f) :
    ∃ P : Polynomial K, P.natDegree ≤ r ∧
      PowerSeries.map ρ F = P.eval₂ PowerSeries.C (deltaSeries K) := by
  induction r generalizing F with
  | zero =>
    let a := F.constantCoeff
    let e : ModularForm 𝒮ℒ (12 * ((0 : ℕ) : ℤ)) := ModularForm.mcast (by simp) (1 : ModularForm 𝒮ℒ 0)
    let f' := f - c a • e
    let F' := F - PowerSeries.C a
    have hF' : PowerSeries.map c F' = qExpansion 1 f' := by
      let q := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL
        (12 * ((0 : ℕ) : ℤ))
      change PowerSeries.map c (F - PowerSeries.C a) = q (f - c a • e)
      rw [map_sub, map_sub]
      simp only [q, ModularForm.qExpansionAddHom_apply, hF, PowerSeries.map_C,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        e, ModularForm.qExpansion_mcast, ModularForm.qExpansion_one, PowerSeries.smul_eq_C_mul,
        mul_one]
    have hF'0 : F'.constantCoeff = 0 := by simp [F', a]
    have hf'0 : (qExpansion 1 f').coeff 0 = 0 := by
      rw [← hF', PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_map_ringHom, hF'0, map_zero]
    obtain ⟨G, hG, hfac⟩ := integral_discriminantEquiv hF' hF'0 hf'0
    let g := CuspForm.discriminantEquiv (ModularForm.toCuspForm f' hf'0)
    have hg : g = 0 :=
      rank_zero_iff_forall_zero.mp (ModularForm.levelOne_neg_weight_rank_zero (by norm_num)) g
    have hzero := reduction_eq_zero_of_form_eq_zero hc ρ hG hg
    have hz : PowerSeries.map ρ F' = 0 := by rw [hfac, map_mul, hzero, mul_zero]
    refine ⟨Polynomial.C (ρ a), by simp, ?_⟩
    simpa only [F', map_sub, PowerSeries.map_C, sub_eq_zero, Polynomial.eval₂_C] using hz
  | succ r ih =>
    let a := F.constantCoeff
    let e : ModularForm 𝒮ℒ (12 * ((r + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (ModularForm.E₄.pow (3 * (r + 1)))
    let E := (PowerSeries.map (Int.castRingHom A) E4SeriesInt) ^ (3 * (r + 1))
    have hE : PowerSeries.map c E = qExpansion 1 e := by
      simp only [E, e, map_pow, map_intSeries, map_E4SeriesInt_complex,
        ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    have hE0 : E.constantCoeff = 1 := by simp [E, constantCoeff_map_ringHom]
    let f' := f - c a • e
    let F' := F - PowerSeries.C a * E
    have hF' : PowerSeries.map c F' = qExpansion 1 f' := by
      let q := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL (12 * ((r + 1 : ℕ) : ℤ))
      change PowerSeries.map c (F - PowerSeries.C a * E) = q (f - c a • e)
      rw [map_sub, map_sub, map_mul]
      simp only [q, ModularForm.qExpansionAddHom_apply, hF, hE, PowerSeries.map_C,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        PowerSeries.smul_eq_C_mul]
    have hF'0 : F'.constantCoeff = 0 := by simp [F', hE0, a]
    have hf'0 : (qExpansion 1 f').coeff 0 = 0 := by
      rw [← hF', PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_map_ringHom, hF'0, map_zero]
    obtain ⟨G, hG, hfac⟩ := integral_discriminantEquiv hF' hF'0 hf'0
    let g := CuspForm.discriminantEquiv (ModularForm.toCuspForm f' hf'0)
    have hw : 12 * ((r + 1 : ℕ) : ℤ) - 12 = 12 * (r : ℤ) := by push_cast; ring
    obtain ⟨Q, hQ, hGQ⟩ := ih (ModularForm.mcast hw g) G hG
    refine ⟨Polynomial.C (ρ a) + Polynomial.X * Q, ?_, ?_⟩
    · refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      refine (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_X]
      omega
    · have he : PowerSeries.map ρ F' = deltaSeries K * PowerSeries.map ρ G := by
        rw [hfac, map_mul, map_deltaSeries]
      have he' : PowerSeries.map ρ F - PowerSeries.C (ρ a) = deltaSeries K * PowerSeries.map ρ G := by
        simpa only [F', E, map_sub, map_mul, map_pow, PowerSeries.map_C,
          map_E4SeriesInt_charTwo ρ, one_pow, mul_one] using he
      rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        ← hGQ, ← he']
      abel

end NewmanParity
