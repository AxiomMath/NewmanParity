module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Data.ZMod.Basic

/-!
# Formal eta products at the cusp

All eta products are taken as formal series; the fractional prefactors are
combined before forming the Laurent series.
-/

public section

open scoped LaurentSeries
open PowerSeries

namespace NewmanParity

/-- The product part of Dedekind's eta function, without its fractional
monomial prefactor. -/
@[expose] noncomputable def etaProduct (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.pentagonalSeries R

/-- Each coefficient of the eta product is the stabilization of the
corresponding coefficient in finite products. -/
theorem coeff_etaProduct_eventually_eq (R : Type*) [CommRing R] (n : ℕ) :
    ∀ᶠ s in Filter.atTop, (∏ k ∈ s, (1 - (X : PowerSeries R) ^ (k + 1))).coeff n =
      (etaProduct R).coeff n :=
  PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R n

@[simp] theorem constantCoeff_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).constantCoeff = 1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal R (0 : ℤ)
  rw [show pentagonal 0 = 0 by rw [pentagonal_def]; decide] at h
  simpa [etaProduct] using h

private theorem constantCoeff_expand (R : Type*) [CommRing R] {d : ℕ} (hd : d ≠ 0)
    (f : PowerSeries R) : (f.expand d hd).constantCoeff = f.constantCoeff := by
  simp only [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_expand,
    dvd_zero, ite_true, Nat.zero_div]

/-- The eta quotient's product part `R(q) = ∏ (1 - q^n)/(1 - q^(3n))`. -/
@[expose] noncomputable def etaRatio (R : Type*) [CommRing R] : PowerSeries R :=
  etaProduct R * ((etaProduct R).expand 3 (by decide)).invOfUnit 1

/-- The reciprocal of the product part of the eta quotient. -/
@[expose] noncomputable def etaRatioInv (R : Type*) [CommRing R] : PowerSeries R :=
  (etaProduct R).expand 3 (by decide) * (etaProduct R).invOfUnit 1

@[simp] theorem constantCoeff_etaRatio (R : Type*) [CommRing R] :
    (etaRatio R).constantCoeff = 1 := by
  simp [etaRatio, PowerSeries.constantCoeff_invOfUnit]

@[simp] theorem etaRatio_mul_etaRatioInv (R : Type*) [CommRing R] :
    etaRatio R * etaRatioInv R = 1 := by
  let a := etaProduct R
  let b := a.expand 3 (by decide)
  change (a * b.invOfUnit 1) * (b * a.invOfUnit 1) = 1
  calc
    _ = (a * a.invOfUnit 1) * (b.invOfUnit 1 * b) := by ac_rfl
    _ = 1 := by
      rw [PowerSeries.invOfUnit_mul b 1 (by simp [b, a]),
        PowerSeries.mul_invOfUnit a 1 (by simp [a]), one_mul]

/-- The expansion at infinity of the level-three eta coordinate `t`. -/
@[expose] noncomputable def levelThreeT (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 * ((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R)

/-- The expansion at infinity of the level-six eta coordinate `U`. -/
@[expose] noncomputable def levelSixU (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 *
    ((etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 : PowerSeries R) : LaurentSeries R)

/-- The first level-three coordinate with `q` replaced by `q²`. -/
noncomputable def levelThreeT2 (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-2) 1 *
    (((etaRatio R).expand 2 (by decide) ^ 12 : PowerSeries R) : LaurentSeries R)

/-- The product of the two pullbacks at infinity is the cube of the level-six eta coordinate. -/
theorem levelThreeT_mul_levelThreeT2 (R : Type*) [CommRing R] :
    levelThreeT R * levelThreeT2 R = levelSixU R ^ 3 := by
  unfold levelThreeT levelThreeT2 levelSixU
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single, ← PowerSeries.coe_mul, mul_pow,
    HahnSeries.single_pow, ← PowerSeries.coe_pow, mul_pow, ← pow_mul, ← pow_mul]
  norm_num

/-- The expansion at infinity of the reciprocal of `U`. -/
@[expose] noncomputable def levelSixUInv (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single 1 1 *
    ((etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4 : PowerSeries R) :
      LaurentSeries R)

/-- The series `U + 4 + 81/U` at infinity. -/
@[expose] noncomputable def levelSixJ (R : Type*) [CommRing R] : LaurentSeries R :=
  levelSixU R + 4 + 81 * levelSixUInv R

/-- The displayed reciprocal of the eta coordinate multiplies it to one. -/
theorem levelSixU_mul_levelSixUInv (R : Type*) [CommRing R] :
    levelSixU R * levelSixUInv R = 1 := by
  let A := etaRatio R
  let B := etaRatioInv R
  let e := PowerSeries.expand (R := R) 2 (by decide)
  have hAB : A * B = 1 := etaRatio_mul_etaRatioInv R
  have heAB : e A * e B = 1 := by rw [← map_mul, hAB, map_one]
  have hp : (A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hAB, heAB, one_pow, one_mul]
  unfold levelSixU levelSixUInv
  rw [mul_mul_mul_comm, HahnSeries.single_mul_single, ← PowerSeries.coe_mul]
  change HahnSeries.single (-1 + 1 : ℤ) (1 * 1 : R) *
    (((A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) : PowerSeries R) : LaurentSeries R) = 1
  simp [hp, HahnSeries.single_zero_one]

section CoefficientMaps

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem map_etaProduct (f : R →+* S) :
    PowerSeries.map f (etaProduct R) = etaProduct S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [etaProduct, -Int.coe_negOnePow]
  · rw [etaProduct, etaProduct, PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]

/-- A formal reciprocal with constant coefficient one commutes with coefficient maps. -/
theorem map_invOfUnit_one (f : R →+* S) (g : PowerSeries R)
    (h : g.constantCoeff = 1) :
    PowerSeries.map f (g.invOfUnit 1) = (PowerSeries.map f g).invOfUnit 1 := by
  let F := PowerSeries.map f
  let a := F (g.invOfUnit 1)
  let b := F g
  let c := b.invOfUnit 1
  have hab : a * b = 1 := by
    change F (g.invOfUnit 1) * F g = 1
    rw [← map_mul, PowerSeries.invOfUnit_mul g 1 (by simpa using h), map_one]
  have hb : b.constantCoeff = 1 := by
    simp only [b, F, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff g, h, map_one]
  have hbc : b * c = 1 := PowerSeries.mul_invOfUnit b 1 (by simpa using hb)
  change a = c
  calc
    a = a * (b * c) := by rw [hbc, mul_one]
    _ = c := by rw [← mul_assoc, hab, one_mul]

@[simp] theorem map_etaRatio (f : R →+* S) :
    PowerSeries.map f (etaRatio R) = etaRatio S := by
  unfold etaRatio
  rw [map_mul, map_etaProduct, map_invOfUnit_one f _ (by simp),
    PowerSeries.map_expand, map_etaProduct]

@[simp] theorem map_etaRatioInv (f : R →+* S) :
    PowerSeries.map f (etaRatioInv R) = etaRatioInv S := by
  unfold etaRatioInv
  rw [map_mul, map_invOfUnit_one f _ (constantCoeff_etaProduct R),
    PowerSeries.map_expand, map_etaProduct]

/-- Coefficientwise extension of a coefficient ring homomorphism to Laurent series. -/
noncomputable def mapLaurent (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun g := g.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom

@[simp] theorem coeff_mapLaurent (f : R →+* S) (g : LaurentSeries R) (n : ℤ) :
    (mapLaurent f g).coeff n = f (g.coeff n) := by
  rw [mapLaurent]
  exact HahnSeries.map_coeff g f n

@[simp] theorem mapLaurent_coe (f : R →+* S) (g : PowerSeries R) :
    mapLaurent f (g : LaurentSeries R) = (PowerSeries.map f g : LaurentSeries S) := by
  ext n
  simp [PowerSeries.coeff_coe, PowerSeries.coeff_map, apply_ite f]

@[simp] theorem mapLaurent_single (f : R →+* S) (n : ℤ) (r : R) :
    mapLaurent f (HahnSeries.single n r) = HahnSeries.single n (f r) :=
  HahnSeries.map_single f.toZeroHom

@[simp] theorem map_levelThreeT (f : R →+* S) :
    mapLaurent f (levelThreeT R) = levelThreeT S := by
  simp [levelThreeT]

@[simp] theorem map_levelSixU (f : R →+* S) :
    mapLaurent f (levelSixU R) = levelSixU S := by
  simp [levelSixU, PowerSeries.map_expand]

@[simp] theorem map_levelSixUInv (f : R →+* S) :
    mapLaurent f (levelSixUInv R) = levelSixUInv S := by
  simp [levelSixUInv, PowerSeries.map_expand]

@[simp] theorem map_levelSixJ (f : R →+* S) :
    mapLaurent f (levelSixJ R) = levelSixJ S := by
  simp only [levelSixJ, map_add, map_mul, map_ofNat, map_levelSixU, map_levelSixUInv]

end CoefficientMaps

private theorem pow_two_eq_expand (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 2 = x) a
  rw [← PowerSeries.map_frobenius_expand 2 (by decide), hf]
  exact congrFun PowerSeries.map_id _

/-- Over the binary field the level-six and level-three eta coordinates
have the same Laurent expansion at infinity. -/
theorem levelSixU_zmod_two_eq_levelThreeT : levelSixU (ZMod 2) = levelThreeT (ZMod 2) := by
  unfold levelSixU levelThreeT
  rw [← pow_two_eq_expand, ← pow_mul, ← pow_add]

/-- The pullback `t(q²)` is the Frobenius square of `t(q)` at the binary cusp. -/
theorem levelThreeT2_zmod_two_eq_levelThreeT_sq :
    levelThreeT2 (ZMod 2) = levelThreeT (ZMod 2) ^ 2 := by
  unfold levelThreeT2 levelThreeT
  rw [← pow_two_eq_expand, mul_pow, HahnSeries.single_pow, ← PowerSeries.coe_pow,
    ← pow_mul, ← pow_mul]
  norm_num

/-- The coefficient of `q⁻¹` in the level-three coordinate is one. -/
@[simp] theorem coeff_neg_one_levelThreeT (R : Type*) [CommRing R] :
    (levelThreeT R).coeff (-1) = 1 := by
  rw [levelThreeT, HahnSeries.coeff_single_mul, one_mul]
  change (((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R).coeff (↑(0 : ℕ) : ℤ)) = 1
  rw [LaurentSeries.coeff_coe_powerSeries]
  simp

/-- The level-three coordinate has no exponents below `-1`. -/
theorem coeff_levelThreeT_of_lt {R : Type*} [CommRing R] {n : ℤ} (hn : n < -1) :
    (levelThreeT R).coeff n = 0 := by
  rw [levelThreeT, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  exact ite_eq_left (show n - (-1) < 0 by omega)

/-- The Laurent expansion of `t` has a simple pole. -/
theorem order_levelThreeT (R : Type*) [CommRing R] [Nontrivial R] :
    (levelThreeT R).order = -1 := by
  have hc : (levelThreeT R).coeff (-1) ≠ 0 := by simp
  have h0 : levelThreeT R ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc)
  apply le_of_not_gt
  intro h
  apply HahnSeries.leadingCoeff_ne_zero.mpr h0
  rw [HahnSeries.leadingCoeff_eq]
  exact coeff_levelThreeT_of_lt h

/-- The Euler derivation `q d/dq` on a Laurent series. -/
noncomputable def eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.single 1 1 * LaurentSeries.derivative R f

@[simp] theorem coeff_eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) (n : ℤ) :
    (eulerTheta R f).coeff n = (n : R) * f.coeff n := by
  rw [eulerTheta, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, sub_add_cancel, Ring.choose_one_right]
  simp [zsmul_eq_mul]

private theorem coeff_square_of_not_two_dvd {f : PowerSeries (ZMod 2)} {n : ℕ}
    (h : ¬2 ∣ n) : (f ^ 2).coeff n = 0 := by
  rw [pow_two_eq_expand, PowerSeries.coeff_expand, ite_eq_right h]

/-- In characteristic two the Euler derivation fixes an even power of a
power series multiplied by an odd monomial. -/
theorem eulerTheta_single_one_mul_square (f : PowerSeries (ZMod 2)) {k : ℤ} (hk : Odd k) :
    eulerTheta (ZMod 2) (HahnSeries.single k 1 * ((f ^ 2 : PowerSeries _) : LaurentSeries _)) =
      HahnSeries.single k 1 * ((f ^ 2 : PowerSeries _) : LaurentSeries _) := by
  ext n
  rw [coeff_eulerTheta, HahnSeries.coeff_single_mul]
  by_cases hne : (n : ZMod 2) = 1
  · rw [hne, one_mul]
  · have hn : Even n := by
      apply ZMod.intCast_eq_zero_iff_even.mp
      by_contra hn
      exact hne ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hn)
    have hnk : Odd (n - k) := hn.sub_odd hk
    rw [one_mul, PowerSeries.coeff_coe]
    split_ifs with hlt
    · simp
    · have h2 : ¬2 ∣ (n - k).natAbs := by
        intro hd
        apply (Int.not_even_iff_odd.mpr hnk)
        exact Int.natAbs_even.mp (even_iff_two_dvd.mpr hd)
      rw [coeff_square_of_not_two_dvd h2, mul_zero]

/-- The Euler derivation fixes the reduced level-three coordinate. -/
theorem eulerTheta_levelThreeT_zmod_two :
    eulerTheta (ZMod 2) (levelThreeT (ZMod 2)) = levelThreeT (ZMod 2) := by
  unfold levelThreeT
  rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul]
  exact eulerTheta_single_one_mul_square _ (by decide)

private theorem levelSixJ_zmod_two :
    levelSixJ (ZMod 2) = levelThreeT (ZMod 2) + levelSixUInv (ZMod 2) := by
  let C : ZMod 2 →+* LaurentSeries (ZMod 2) := HahnSeries.C
  have h4 : (4 : LaurentSeries (ZMod 2)) = 0 := by
    rw [← map_ofNat C 4, show (4 : ZMod 2) = 0 by decide, map_zero]
  have h81 : (81 : LaurentSeries (ZMod 2)) = 1 := by
    rw [← map_ofNat C 81, show (81 : ZMod 2) = 1 by decide, map_one]
  simp [levelSixJ, levelSixU_zmod_two_eq_levelThreeT, h4, h81]

/-- The reduction of `J` is the sum of the two Fricke-related level-three coordinates. -/
theorem levelSixJ_zmod_two_eq_levelThreeT_add_inv :
    levelSixJ (ZMod 2) = levelThreeT (ZMod 2) + (levelThreeT (ZMod 2))⁻¹ := by
  have h := levelSixU_mul_levelSixUInv (ZMod 2)
  rw [levelSixU_zmod_two_eq_levelThreeT] at h
  have hi : levelSixUInv (ZMod 2) = (levelThreeT (ZMod 2))⁻¹ := by
    exact eq_inv_of_mul_eq_one_right h
  rw [levelSixJ_zmod_two, hi]

/-- The Euler derivation fixes the reciprocal of the reduced level-six coordinate. -/
theorem eulerTheta_levelSixUInv_zmod_two :
    eulerTheta (ZMod 2) (levelSixUInv (ZMod 2)) = levelSixUInv (ZMod 2) := by
  unfold levelSixUInv
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, ← mul_pow]
  exact eulerTheta_single_one_mul_square _ (by decide)

/-- The Euler derivation fixes the reduction of the level-six Hauptmodul. -/
theorem eulerTheta_levelSixJ_zmod_two :
    eulerTheta (ZMod 2) (levelSixJ (ZMod 2)) = levelSixJ (ZMod 2) := by
  ext n
  have ht := congrArg (fun f : LaurentSeries (ZMod 2) => f.coeff n)
    eulerTheta_levelThreeT_zmod_two
  have hi := congrArg (fun f : LaurentSeries (ZMod 2) => f.coeff n)
    eulerTheta_levelSixUInv_zmod_two
  simp only [coeff_eulerTheta] at ht hi
  simp [levelSixJ_zmod_two, coeff_eulerTheta, mul_add, ht, hi]

end NewmanParity
