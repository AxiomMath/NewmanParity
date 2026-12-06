module

public import NewmanParity.CMPrimeKernel

/-!
# Ideal class action of a cyclic period quotient

The cyclic quotient by `1/n` replaces the normalized fractional ideal `I`
by `I / (n, ω-m)`. Multiplying the enlarged periods by `n` gives `(nτ, 1)`.
-/

public section

open NumberField UpperHalfPlane
open scoped nonZeroDivisors

namespace NewmanParity

/-- The oriented level ideal as a unit of the fractional-ideal monoid. -/
noncomputable def cmOrientedFractionalIdeal (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) (hn : 0 < n) (m : ℤ) : CMFractionalIdeal D :=
  FractionalIdeal.mk0 (CMField D)
    ⟨cmOrientedIdeal D hD hsq n m,
      mem_nonZeroDivisors_iff_ne_zero.mpr (cmOrientedIdeal_ne_bot D hD hsq n hn m)⟩

/-- Coercion of the oriented fractional ideal recovers the actual integral ideal. -/
theorem coe_cmOrientedFractionalIdeal (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) (hn : 0 < n) (m : ℤ) :
    (cmOrientedFractionalIdeal D hD hsq n hn m : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) =
      cmOrientedIdeal D hD hsq n m := by
  rw [cmOrientedFractionalIdeal, FractionalIdeal.coe_mk0]

private theorem mem_fractionalIdeal_div_span_pair {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I : FractionalIdeal R⁰ K) (a b : R)
    (h : (Ideal.span {a, b} : Ideal R) ≠ ⊥) (x : K) :
    x ∈ I / (Ideal.span {a, b} : Ideal R) ↔
      x * algebraMap R K a ∈ I ∧ x * algebraMap R K b ∈ I := by
  rw [FractionalIdeal.mem_div_iff_of_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr h)]
  let f := LinearMap.toSpanSingleton R K x
  have hf (z : R) : z ∈ (I : Submodule R K).comap f ↔ x * algebraMap R K z ∈ I := by
    change f z ∈ I ↔ _
    rw [LinearMap.toSpanSingleton_apply, Algebra.smul_def, mul_comm]
  constructor
  · intro hx
    exact ⟨hx _ (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.subset_span (by simp))),
      hx _ (FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.subset_span (by simp)))⟩
  · rintro ⟨ha, hb⟩ _ hy
    obtain ⟨y, hyR, hey⟩ := (FractionalIdeal.mem_coeIdeal (R := R) R⁰).mp hy
    rw [← hey]
    apply (hf y).mp
    have hle : (Ideal.span {a, b} : Ideal R) ≤ (I : Submodule R K).comap f := by
      apply Ideal.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with he | hz
      · rw [he]
        exact (hf a).mpr ha
      · rw [Set.mem_singleton_iff.mp hz]
        exact (hf b).mpr hb
    exact hle hyR

/-- The image of the actual quotient ideal is the period lattice obtained
by adjoining the generator `1/n` of the selected cyclic subgroup. -/
theorem PositiveCMForm.mem_latticeImage_div_orientedIdeal {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) (hn : 0 < n) (hn24 : n ∣ 24) (hdiv : (n : ℤ) ∣ Q.a) (z : ℂ) :
    z ∈ cmLatticeImage D (Q.normalizedFractionalIdeal hd hD hsq /
      cmOrientedFractionalIdeal D hD hsq n hn Q.orderConstant) ↔
      z ∈ Submodule.span ℤ {(Q.point hd : ℂ), 1 / (n : ℂ)} := by
  let I := Q.normalizedFractionalIdeal hd hD hsq
  let f := cmComplexEmbedding D
  let P := cmOrientedFractionalIdeal D hD hsq n hn Q.orderConstant
  let Ω := cmOrderOmega D hD hsq - (Q.orderConstant : 𝓞 (CMField D))
  let τ := Q.point hd
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hΩ : f (algebraMap (𝓞 (CMField D)) (CMField D) Ω) = (Q.a : ℂ) * (τ : ℂ) := by
    change f ((cmOrderOmega D hD hsq : CMField D) - (Q.orderConstant : CMField D)) = _
    rw [coe_cmOrderOmega, map_sub, map_intCast, Q.embeddedOmega hd hD, add_sub_cancel_right]
  have hmem (x : CMField D) : x ∈ ((I / P : CMFractionalIdeal D) :
      FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ↔
        (n : ℂ) * f x ∈ cmPeriodSpan τ ∧ (Q.a : ℂ) * (τ : ℂ) * f x ∈ cmPeriodSpan τ := by
    rw [Units.val_div_eq_div_val, coe_cmOrientedFractionalIdeal]
    change x ∈ (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) /
      (Ideal.span {(n : 𝓞 (CMField D)), Ω} : Ideal (𝓞 (CMField D))) ↔ _
    rw [mem_fractionalIdeal_div_span_pair _ _ _ (cmOrientedIdeal_ne_bot D hD hsq n hn _)]
    have himage (y : CMField D) : y ∈ (I : FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ↔
        f y ∈ cmPeriodSpan τ := by
      rw [← Q.mem_latticeImage_normalizedFractionalIdeal hd hD hsq]
      exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨w, hw, hw'⟩ ↦ f.injective hw' ▸ hw⟩
    simp only [himage, map_mul, map_natCast, mul_comm (f x)]
    rw [show f (algebraMap (𝓞 (CMField D)) (CMField D)
      (cmOrderOmega D hD hsq - (Q.orderConstant : 𝓞 (CMField D)))) = _ from hΩ]
  rw [Q.mem_primeKernelSpan_iff hd n hn hdiv (Q.isCoprime_level_middle hD n hn24 hdiv)]
  change (∃ x, x ∈ ((I / P : CMFractionalIdeal D) :
    FractionalIdeal (𝓞 (CMField D))⁰ (CMField D)) ∧ f x = z) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).mp hx
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, _, hy⟩ := (Q.mem_latticeImage_normalizedFractionalIdeal hd hD hsq _).mpr h₁
    have hz : f (y / (n : CMField D)) = z := by
      change f y = (n : ℂ) * z at hy
      rw [map_div₀, map_natCast, hy, mul_comm, mul_div_cancel_right₀ _ hn']
    refine ⟨y / (n : CMField D), (hmem _).mpr ?_, hz⟩
    rw [hz]
    exact ⟨h₁, h₂⟩

/-- The ideal class of the normalized quotient period is translation by
the inverse of the selected oriented ideal class. -/
theorem PositiveCMForm.idealClass_scalePeriods {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) (hn : 0 < n) (hn24 : n ∣ 24) (hdiv : (n : ℤ) ∣ Q.a) :
    (Q.scalePeriods n (by exact_mod_cast hn) hdiv).idealClass hd hD hsq =
      Q.idealClass hd hD hsq /
        ClassGroup.mk (CMField D) (cmOrientedFractionalIdeal D hD hsq n hn Q.orderConstant) := by
  let R := Q.scalePeriods n (by exact_mod_cast hn) hdiv
  let I := Q.normalizedFractionalIdeal hd hD hsq
  let P := cmOrientedFractionalIdeal D hD hsq n hn Q.orderConstant
  let v : ℂˣ := Units.mk0 (n : ℂ) (Nat.cast_ne_zero.mpr hn.ne')
  simp only [PositiveCMForm.idealClass_eq_mk]
  change ClassGroup.mk (CMField D) (R.normalizedFractionalIdeal hd hD hsq) =
    ClassGroup.mk (CMField D) I / ClassGroup.mk (CMField D) P
  rw [← map_div, eq_comm, cmClass_mk_eq_iff_latticeHomothety]
  refine ⟨v, fun z ↦ ?_⟩
  rw [R.mem_latticeImage_normalizedFractionalIdeal hd hD hsq, mem_cmPeriodSpan]
  simp only [I, P, Q.mem_latticeImage_div_orientedIdeal hd hD hsq n hn hn24 hdiv,
    Submodule.mem_span_pair]
  have hR : (R.point hd : ℂ) = (n : ℂ) * (Q.point hd : ℂ) := by
    simpa only [Int.cast_natCast] using Q.point_scalePeriods hd (n : ℤ) (by exact_mod_cast hn) hdiv
  have hcalc (a b : ℤ) : (v : ℂ) * (a • (Q.point hd : ℂ) + b • (1 / (n : ℂ))) =
      (a : ℂ) * (R.point hd : ℂ) + (b : ℂ) := by
    rw [hR, zsmul_eq_mul, zsmul_eq_mul]
    change (n : ℂ) * _ = _
    rw [mul_add, mul_left_comm (n : ℂ) (a : ℂ), mul_left_comm (n : ℂ) (b : ℂ),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), mul_one]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨a, b, rfl⟩, hcalc a b⟩
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a, b, (hcalc a b).symm⟩

/-- Changing the integral lift of the eigenvalue does not change the oriented ideal. -/
theorem cmOrientedIdeal_eq_of_eq_mod (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D)
    (n : ℕ) (m k : ℤ) (hm : (m : ZMod n) ^ 2 - m + (cmShift D : ZMod n) = 0)
    (h : (m : ZMod n) = (k : ZMod n)) :
    cmOrientedIdeal D hD hsq n m = cmOrientedIdeal D hD hsq n k := by
  have hk : (k : ZMod n) ^ 2 - k + (cmShift D : ZMod n) = 0 := h ▸ hm
  obtain ⟨ρ, hρ, _, hM⟩ := cmOrientedIdeal_eq_ker D hD hsq n m hm
  obtain ⟨σ, hσ, _, hK⟩ := cmOrientedIdeal_eq_ker D hD hsq n k hk
  have he : ρ = σ := by
    ext x
    obtain ⟨y, rfl⟩ := (cmOrderEquivRingOfIntegers D hD hsq).surjective x
    rw [hρ, hσ, h]
  rw [hM, hK, he]

/-- For divisors of six, the selected fractional ideal depends only on the
orientation, not on the form representative of the ideal class. -/
theorem LevelSixCMForm.orientedFractionalIdeal_eq_of_orientation {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) (Q R : LevelSixCMForm D)
    (h : Q.orientation = R.orientation) (n : ℕ) (hn : 0 < n) (hn6 : n ∣ 6) :
    cmOrientedFractionalIdeal D hD hsq n hn Q.toPositiveCMForm.orderConstant =
      cmOrientedFractionalIdeal D hD hsq n hn R.toPositiveCMForm.orderConstant := by
  have hmod := Q.orderConstant_modSix_eq_of_orientation hD R h
  have he := congrArg (ZMod.castHom hn6 (ZMod n)) hmod
  simp only [map_intCast] at he
  have hnQ : (n : ℤ) ∣ Q.toPositiveCMForm.a :=
    (Int.natCast_dvd_natCast.mpr hn6).trans Q.level
  have hh := cmOrientedIdeal_eq_of_eq_mod D hD hsq n _ _
    (Q.toPositiveCMForm.orderConstant_root_mod hD n hnQ) he
  apply Units.ext
  rw [coe_cmOrientedFractionalIdeal, coe_cmOrientedFractionalIdeal, hh]

/-- The two and three degeneracies are specified by the same two prime classes
at every level-six form of the chosen orientation. -/
theorem LevelSixCMForm.idealClass_scalePeriods_of_orientation {D : ℕ}
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) (Q R : LevelSixCMForm D)
    (h : Q.orientation = R.orientation) (n : ℕ) (hn : 0 < n) (hn6 : n ∣ 6) :
    let hnQ : (n : ℤ) ∣ Q.toPositiveCMForm.a :=
      (Int.natCast_dvd_natCast.mpr hn6).trans Q.level
    (Q.toPositiveCMForm.scalePeriods n (by exact_mod_cast hn) hnQ).idealClass hd hD hsq =
      Q.toPositiveCMForm.idealClass hd hD hsq / ClassGroup.mk (CMField D)
        (cmOrientedFractionalIdeal D hD hsq n hn R.toPositiveCMForm.orderConstant) := by
  dsimp only
  rw [Q.toPositiveCMForm.idealClass_scalePeriods hd hD hsq n hn (hn6.trans (by decide)),
    Q.orientedFractionalIdeal_eq_of_orientation hD hsq R h n hn hn6]

end NewmanParity
