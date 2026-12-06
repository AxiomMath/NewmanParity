module

public import NewmanParity.LevelSixCMOrbits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orientations of level-six CM forms

The residue of the middle coefficient modulo twelve is preserved by `Γ₀(6)`.
The degree-two and degree-three Atkin–Lehner operators act on it by multiplication
by seven and five, respectively. We use inverse substitution, divided by the
positive determinant to keep the discriminant fixed.
-/

public section

open UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The orientation of a level-six CM form, given by its middle coefficient. -/
@[expose] def LevelSixCMForm.orientation {d : ℕ} (Q : LevelSixCMForm d) : ZMod 12 := Q.b

/-- The square of the middle coefficient is the negative discriminant modulo twenty-four. -/
theorem LevelSixCMForm.square_middleCoeff {d : ℕ} (Q : LevelSixCMForm d) :
    (Q.b : ZMod 24) ^ 2 = -(d : ZMod 24) := by
  obtain ⟨k, hk⟩ := Q.level
  have h : Q.b ^ 2 - -(d : ℤ) = 24 * (k * Q.c) := by
    linear_combination Q.disc + 4 * Q.c * hk
  have h' := congrArg (Int.castRingHom (ZMod 24)) h
  apply sub_eq_zero.mp
  simpa [show (24 : ZMod 24) = 0 by decide] using h'

private theorem reduce_square_one_orientation (b : ZMod 24) (h : b ^ 2 = 1) :
    ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 1 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 5 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 7 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 11 := by
  revert b
  decide

/-- In the unramified split progression the two roots at each of two and three
are independent, giving exactly the four possible orientations. -/
theorem LevelSixCMForm.orientation_cases {d : ℕ} (hd : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) : Q.orientation = 1 ∨ Q.orientation = 5 ∨
      Q.orientation = 7 ∨ Q.orientation = 11 := by
  have hd' : (d : ZMod 24) = 23 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have h : (Q.b : ZMod 24) ^ 2 = 1 := by rw [Q.square_middleCoeff, hd']; decide
  simpa only [LevelSixCMForm.orientation, map_intCast] using
    reduce_square_one_orientation (Q.b : ZMod 24) h

/-- Multiplying a split discriminant by the square of an integer coprime to six stays
in the split progression. -/
theorem levelSix_split_mul_sq {d m : ℕ} (hd : d ≡ 23 [MOD 24]) (hm : m.Coprime 6) :
    d * m ^ 2 ≡ 23 [MOD 24] := by
  have hmod := (Nat.mod_modEq m 24).of_dvd (show 6 ∣ 24 by decide)
  have hcop : (m % 24).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
    exact hm
  have hsq : ∀ x : ZMod 24, x.val.Coprime 6 → x ^ 2 = 1 := by decide
  have h := hsq (m : ZMod 24) (by simpa only [ZMod.val_natCast] using hcop)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_pow, h, mul_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd

/-- Inverse substitution by an integral `Γ₀(6)` matrix preserves level six. -/
def LevelSixCMForm.gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : LevelSixCMForm d where
  toPositiveCMForm := Q.toPositiveCMForm.slTransform hd g
  level := by
    obtain ⟨k, hk⟩ := Q.level
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp g.property)
    simp only [PositiveCMForm.slTransform_a]
    use k * ((g : SL(2, ℤ)) 1 1) ^ 2 - Q.b * ((g : SL(2, ℤ)) 1 1) * l + 6 * Q.c * l ^ 2
    rw [hk, hl]
    ring

/-- The same integral transformation acts on the CM point. -/
theorem LevelSixCMForm.point_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) :
    (Q.gammaTransform hd g).point hd = (g : SL(2, ℤ)) • Q.point hd := by
  simpa only [LevelSixCMForm.point_toPositiveCMForm, gammaTransform] using
    Q.toPositiveCMForm.point_slTransform hd g

/-- The middle coefficient modulo twelve is invariant under `Γ₀(6)`. -/
theorem LevelSixCMForm.orientation_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : (Q.gammaTransform hd g).orientation = Q.orientation := by
  let A : SL(2, ℤ) := g
  obtain ⟨k, hk⟩ := Q.level
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have h₁ : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 + 2 * A 0 1 * A 1 0 := by
    linear_combination hdet
  simp only [LevelSixCMForm.orientation, gammaTransform, PositiveCMForm.slTransform_b]
  change ((-(2 * Q.a * A 1 1 * A 0 1) + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) -
      2 * Q.c * A 1 0 * A 0 0 : ℤ) : ZMod 12) = (Q.b : ZMod 12)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k * A 1 1 * A 0 1 - Q.b * A 0 1 * l + Q.c * l * A 0 0, ?_⟩
  change A 1 0 = 6 * l at hl
  rw [h₁, hk, hl]
  ring

private def levelSixCMLeadingQuotient {d : ℕ} (Q : LevelSixCMForm d) : ℤ := Q.a / 6

private theorem levelSixCMLeadingQuotient_spec {d : ℕ} (Q : LevelSixCMForm d) :
    Q.a = 6 * levelSixCMLeadingQuotient Q := by
  obtain ⟨k, hk⟩ := Q.level
  unfold levelSixCMLeadingQuotient
  rw [hk]
  omega

/-- Inverse substitution and division by two for the degree-two Atkin–Lehner map. -/
def LevelSixCMForm.atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    LevelSixCMForm d where
  a := 2 * Q.a + 6 * Q.b + 18 * Q.c
  b := -2 * Q.a - 5 * Q.b - 12 * Q.c
  c := 3 * levelSixCMLeadingQuotient Q + Q.b + 2 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 2) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := levelSixCMLeadingQuotient Q
    change (-2 * Q.a - 5 * Q.b - 12 * Q.c) ^ 2 -
      4 * (2 * Q.a + 6 * Q.b + 18 * Q.c) * (3 * k + Q.b + 2 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (4 * Q.a + 12 * Q.b + 36 * Q.c) * hk
  level := by
    let k := levelSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    refine ⟨2 * k + Q.b + 3 * Q.c, ?_⟩
    linear_combination 2 * hk

/-- Inverse substitution and division by three for the degree-three Atkin–Lehner map. -/
def LevelSixCMForm.atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    LevelSixCMForm d where
  a := 3 * Q.a + 6 * Q.b + 12 * Q.c
  b := -4 * Q.a - 7 * Q.b - 12 * Q.c
  c := 8 * levelSixCMLeadingQuotient Q + 2 * Q.b + 3 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 3) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := levelSixCMLeadingQuotient Q
    change (-4 * Q.a - 7 * Q.b - 12 * Q.c) ^ 2 -
      4 * (3 * Q.a + 6 * Q.b + 12 * Q.c) * (8 * k + 2 * Q.b + 3 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (16 * Q.a + 32 * Q.b + 64 * Q.c) * hk
  level := by
    let k := levelSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    refine ⟨3 * k + Q.b + 2 * Q.c, ?_⟩
    linear_combination 3 * hk

private theorem six_mul_coe_sub_ne_zero (z : ℍ) (r : ℝ) :
    6 * (z : ℂ) - (r : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.sub_im, Complex.mul_im] at hi
  linarith [z.im_pos]

/-- The degree-two transformation on forms agrees with its fractional linear map. -/
theorem LevelSixCMForm.point_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerTwo hd).point hd = levelSixAtkinLehnerTwo (Q.point hd) := by
  symm
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerTwo hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := levelSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast levelSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 2 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 2
  change _ * (levelSixAtkinLehnerTwo z : ℂ) ^ 2 + _ * (levelSixAtkinLehnerTwo z : ℂ) + _ = 0
  rw [coe_levelSixAtkinLehnerTwo]
  simp only [atkinLehnerTwo, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  change (2 * (Q.a : ℂ) + 6 * Q.b + 18 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) ^ 2 +
    (-2 * (Q.a : ℂ) - 5 * Q.b - 12 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) +
      (3 * (k : ℂ) + Q.b + 2 * Q.c) = 0
  field_simp [hden]
  linear_combination 2 * hq - (18 * (z : ℂ) ^ 2 - 12 * z + 2) * hk

/-- The degree-three transformation on forms agrees with its fractional linear map. -/
theorem LevelSixCMForm.point_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerThree hd).point hd = levelSixAtkinLehnerThree (Q.point hd) := by
  symm
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerThree hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := levelSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast levelSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 3 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 3
  change _ * (levelSixAtkinLehnerThree z : ℂ) ^ 2 + _ * (levelSixAtkinLehnerThree z : ℂ) + _ = 0
  rw [coe_levelSixAtkinLehnerThree]
  simp only [atkinLehnerThree, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
    Int.cast_ofNat]
  change (3 * (Q.a : ℂ) + 6 * Q.b + 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) ^ 2 +
    (-4 * (Q.a : ℂ) - 7 * Q.b - 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) +
      (8 * (k : ℂ) + 2 * Q.b + 3 * Q.c) = 0
  field_simp [hden]
  linear_combination 3 * hq - (48 * (z : ℂ) ^ 2 - 48 * z + 12) * hk

/-- The degree-two Atkin–Lehner map negates the orientation at two and fixes the one at three. -/
theorem LevelSixCMForm.orientation_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerTwo hd).orientation = 7 * Q.orientation := by
  obtain ⟨k, hk⟩ := Q.level
  have hb : (7 * Q.b : ℤ) - (-2 * Q.a - 5 * Q.b - 12 * Q.c) = 12 * (k + Q.b + Q.c) := by
    linear_combination 2 * hk
  change ((-2 * Q.a - 5 * Q.b - 12 * Q.c : ℤ) : ZMod 12) = 7 * (Q.b : ZMod 12)
  rw [← Int.cast_ofNat (R := ZMod 12) (n := 7), ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨_, hb⟩

/-- The degree-three Atkin–Lehner map fixes the orientation at two and negates the one at three. -/
theorem LevelSixCMForm.orientation_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerThree hd).orientation = 5 * Q.orientation := by
  obtain ⟨k, hk⟩ := Q.level
  have hb : (5 * Q.b : ℤ) - (-4 * Q.a - 7 * Q.b - 12 * Q.c) = 12 * (2 * k + Q.b + Q.c) := by
    linear_combination 4 * hk
  change ((-4 * Q.a - 7 * Q.b - 12 * Q.c : ℤ) : ZMod 12) = 5 * (Q.b : ZMod 12)
  rw [← Int.cast_ofNat (R := ZMod 12) (n := 5), ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨_, hb⟩

end NewmanParity
