module

public import NewmanParity.LevelSixCuspIndex
public import NewmanParity.LevelSixDeterminantCusps
import all NewmanParity.LevelSixCuspIndex
import all NewmanParity.LevelSixCuspRepresentatives
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.LevelSixDeterminantCusps
import all NewmanParity.LevelSixDeterminantCosets
import Mathlib.Tactic.Linarith

/-!
# Exact determinant coset indexing at infinity

A determinant coset is determined by its ordinary Hermite matrix and
its bounded level-six cusp translate. The width divides the upper-left
entry of the Hermite matrix. In these indices the effective denominator
is the lower-right entry times the width.
-/

public section

open Matrix ModularGroup UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- Hermite entries together with the exact cusp index for a determinant
coset. The level restriction is a divisibility test on `a`. -/
@[ext] structure LevelSixDeterminantCuspData (n : ℕ) where
  cusp : LevelSixCuspIndex
  a : ℕ
  b : ℕ
  d : ℕ
  a_pos : 0 < a
  b_lt_d : b < d
  det_eq : a * d = n
  width_dvd_a : cusp.width ∣ a

private def hermiteRepresentative (a b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; 0, d]

private theorem lowerLeft_mul_hermite (g : SL(2, ℤ)) (a b d : ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d) 1 0 = g 1 0 * a := by
  simp [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two]

private theorem hermite_unique {a b d A B D : ℤ} (g : SL(2, ℤ))
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hbd : b < d)
    (hA : 0 < A) (hB : 0 ≤ B) (hBD : B < D)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d =
      hermiteRepresentative A B D) : g = 1 ∧ a = A ∧ b = B ∧ d = D := by
  have h₁₀ : g 1 0 * a = 0 := by
    rw [← lowerLeft_mul_hermite g a b d, h]
    rfl
  have hz : g 1 0 = 0 := (mul_eq_zero.mp h₁₀).resolve_right ha.ne'
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hdet
  have h₀₀ : g 0 0 * a = A := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  have hgp : 0 < g 0 0 := pos_of_mul_pos_left (h₀₀.symm ▸ hA) ha.le
  have h₀₀' : g 0 0 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with hl | hr
    · exact hl.1
    · omega
  have h₁₁' : g 1 1 = 1 := by simpa only [h₀₀', one_mul] using hdet
  have hD : d = D := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two, hz, h₁₁'] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) h
  have h₀₁ : b + g 0 1 * d = B := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two, h₀₀'] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  have h₀₁' : g 0 1 = 0 := by
    rcases lt_trichotomy (g 0 1) 0 with hm | he | hp
    · have hs : g 0 1 ≤ -1 := by omega
      have hl := mul_le_mul_of_nonneg_right hs hd.le
      simp only [neg_one_mul] at hl
      omega
    · exact he
    · have hs : 1 ≤ g 0 1 := by omega
      have hl := mul_le_mul_of_nonneg_right hs hd.le
      simp only [one_mul] at hl
      omega
  refine ⟨?_, by simpa only [h₀₀', one_mul] using h₀₀,
    by simpa only [h₀₁', zero_mul, add_zero] using h₀₁, hD⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀₀', h₀₁', hz, h₁₁']

/-- The actual determinant representative associated with these cusp data. -/
@[expose] def LevelSixDeterminantCuspData.representative {n : ℕ}
    (x : LevelSixDeterminantCuspData n) : LevelSixDeterminantMatrix n where
  matrix := (x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * !![(x.a : ℤ), x.b; 0, x.d]
  determinant := by
    rw [Matrix.det_mul, x.cusp.matrix.det_coe, one_mul, Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact_mod_cast x.det_eq
  level := by
    change (6 : ℤ) ∣ ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) *
      hermiteRepresentative x.a x.b x.d) 1 0
    rw [lowerLeft_mul_hermite, x.cusp.dvd_lowerLeft_mul_iff]
    exact_mod_cast x.width_dvd_a

/-- The corresponding ordinary left coset. -/
@[expose] def LevelSixDeterminantCuspData.coset {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    LevelSixDeterminantCoset n := Quotient.mk _ x.representative

private theorem cuspData_injective {n : ℕ} :
    Function.Injective (LevelSixDeterminantCuspData.coset (n := n)) := by
  intro x y h
  obtain ⟨γ, hg⟩ := Quotient.exact h
  have hm : (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * y.representative.matrix =
      x.representative.matrix := congrArg LevelSixDeterminantMatrix.matrix hg
  let g := x.cusp.matrix⁻¹ * γ.val * y.cusp.matrix
  have he : (g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative y.a y.b y.d =
      hermiteRepresentative x.a x.b x.d := by
    have hr := congrArg ((x.cusp.matrix⁻¹ : SL(2, ℤ)).val * ·) hm
    change ((x.cusp.matrix⁻¹ : SL(2, ℤ)).val : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ.val : Matrix (Fin 2) (Fin 2) ℤ) *
        ((y.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative y.a y.b y.d)) =
      (x.cusp.matrix⁻¹ : SL(2, ℤ)).val *
        ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative x.a x.b x.d) at hr
    have h1 : (x.cusp.matrix⁻¹ : SL(2, ℤ)).val * x.cusp.matrix.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simpa only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (x.cusp.matrix⁻¹ : SL(2, ℤ)).val x.cusp.matrix.val, h1, Matrix.one_mul] using hr
  obtain ⟨h₁, ha, hb, hd⟩ := hermite_unique g (by exact_mod_cast y.a_pos)
    (by exact_mod_cast (Nat.zero_lt_of_lt y.b_lt_d)) (by positivity)
    (by exact_mod_cast y.b_lt_d) (by exact_mod_cast x.a_pos) (by positivity)
    (by exact_mod_cast x.b_lt_d) he
  have hγ : x.cusp.matrix * y.cusp.matrix⁻¹ = γ.val := by
    have h' := congrArg (fun δ : SL(2, ℤ) ↦ x.cusp.matrix * δ * y.cusp.matrix⁻¹) h₁
    simpa [g, ← mul_assoc] using h'.symm
  have hcp := x.cusp.eq_of_mul_inv_mem y.cusp (by
    rw [hγ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp γ.property))
  exact LevelSixDeterminantCuspData.ext hcp (by exact_mod_cast ha.symm)
    (by exact_mod_cast hb.symm) (by exact_mod_cast hd.symm)

private theorem cuspData_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (LevelSixDeterminantCuspData.coset (n := n)) := by
  intro C
  obtain ⟨A⟩ := C
  obtain ⟨g, a, b, d, ha, hd, hb, hbd, had, hmat⟩ := A.exists_triangular_reduction hn
  obtain ⟨p, γ, hg⟩ := exists_LevelSixCuspIndex g
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using hd.le
  have hpD : (6 : ℤ) ∣ p.matrix 1 0 * a := by
    have hh := A.level
    have hdiv : (6 : ℤ) ∣ γ.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp γ.property)
    have h₀ : g 1 0 = γ.val 1 0 * p.matrix 0 0 + γ.val 1 1 * p.matrix 1 0 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun Q : SL(2, ℤ) ↦ Q 1 0) hg
    have h₁ : (6 : ℤ) ∣ γ.val 1 1 * (p.matrix 1 0 * a) := by
      rw [hmat] at hh
      change (6 : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d) 1 0 at hh
      rw [lowerLeft_mul_hermite, h₀, add_mul] at hh
      have hfirst : (6 : ℤ) ∣ γ.val 1 0 * p.matrix 0 0 * a :=
        (dvd_mul_of_dvd_left hdiv _).mul_right _
      simpa only [add_sub_cancel_left, mul_assoc] using dvd_sub hh hfirst
    have hdet := γ.val.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hmul : (6 : ℤ) ∣ (γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0) * (p.matrix 1 0 * a) := by
      rw [sub_mul, mul_assoc, mul_assoc]
      exact dvd_sub (dvd_mul_of_dvd_right h₁ _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _)
    simpa only [hdet, one_mul] using hmul
  let x : LevelSixDeterminantCuspData n := ⟨p, a, b, d, by exact_mod_cast ha,
    by exact_mod_cast hbd, by exact_mod_cast had, by
      exact_mod_cast (p.dvd_lowerLeft_mul_iff a).mp hpD⟩
  refine ⟨x, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
  have hAx : γ • x.representative = A := by
    apply LevelSixDeterminantMatrix.ext
    rw [x.representative.smul_matrix, hmat, hg, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rfl
  simp only [← hAx, inv_smul_smul]

/-- The exact cusp data and the ordinary determinant cosets are in bijection. -/
noncomputable def levelSixDeterminantCuspDataEquiv {n : ℕ} (hn : 0 < n) :
    LevelSixDeterminantCuspData n ≃ LevelSixDeterminantCoset n :=
  Equiv.ofBijective _ ⟨cuspData_injective, cuspData_surjective hn⟩

@[simp] theorem levelSixDeterminantCuspDataEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : LevelSixDeterminantCuspData n) : levelSixDeterminantCuspDataEquiv hn x = x.coset := by
  rfl

/-- The diagonal factor at these exact cusp data has the indicated rational
slope and the combined triangular and cusp translation. -/
theorem LevelSixDeterminantCuspData.diagonalFactor_eq {n : ℕ} (hn : 0 < n)
    (x : LevelSixDeterminantCuspData n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn x.coset z = levelSixAnalyticJ z -
      levelSixAnalyticJ (ofComplex
        (((x.a : ℂ) * (z : ℂ) + (x.b : ℂ) + (x.d : ℂ) * x.cusp.val.2.val) /
          ((x.d : ℂ) * x.cusp.width))) := by
  rw [LevelSixDeterminantCuspData.coset, levelSixDeterminantDiagonalFactor_mk]
  have hcoord := x.representative.analytic_cusp_coordinate_of_factorization (g := x.cusp.matrix)
    (a := x.a) (b := x.b) (d := x.d) (j := x.cusp.val.2.val) hn
    (by exact_mod_cast x.a_pos) (by exact_mod_cast (Nat.zero_lt_of_lt x.b_lt_d))
    x.cusp.width_pos rfl (fun τ ↦ ?_) z
  · simpa only [Int.cast_natCast] using congrArg (levelSixAnalyticJ z - ·) hcoord
  · change levelSixAnalyticJ (cuspTranslate x.cusp.val • τ) = _
    rw [cuspTranslate, mul_smul, levelSixAnalyticJ_cuspRepresentative_width]
    rfl

end NewmanParity
