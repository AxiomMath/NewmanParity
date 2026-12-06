module

public import NewmanParity.LevelSixDiagonalResidue
public import NewmanParity.LevelSixTwistedWitnessCount
import all NewmanParity.LevelSixTwistFixedForms
import all NewmanParity.LevelSixFixedMobius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Pairing fixed raw matrices by positive adjugation

Positive lower-left normalization replaces the adjugate by its negative.
The two denominators at a common fixed point are negatives of conjugates.
At an unramified point the paired differential residues sum to `n - r²/e`.
-/

public section

open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace NewmanParity

private def LevelSixDeterminantMatrix.positiveAdjugate {m : ℕ}
    (M : LevelSixDeterminantMatrix m) : LevelSixDeterminantMatrix m := by
  refine ⟨-M.matrix.adjugate, ?_, ?_⟩
  · rw [Matrix.det_neg, show Fintype.card (Fin 2) = 2 by decide, Matrix.det_adjugate,
      show Fintype.card (Fin 2) - 1 = 1 by decide, pow_one, M.determinant]
    norm_num
  · rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
    change (6 : ℤ) ∣ -(-M.matrix 1 0)
    simpa only [neg_neg] using M.level

private theorem LevelSixDeterminantMatrix.positiveAdjugate_realMatrix_right_act {m : ℕ}
    (M : LevelSixDeterminantMatrix m) (hm : 0 < m) (w : ℍ) :
    M.realMatrix hm • (M.positiveAdjugate.realMatrix hm • w) = w := by
  rw [← LevelSixDeterminantMatrix.realMatrix_mul_smul hm hm M M.positiveAdjugate]
  apply LevelSixDeterminantMatrix.realMatrix_smul_eq_self_of_eq_smul_one _ _ (-(m : ℤ))
  change M.matrix * (-M.matrix.adjugate) = _
  rw [Matrix.mul_neg, Matrix.mul_adjugate, M.determinant]
  exact neg_smul (m : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) |>.symm

private theorem LevelSixDeterminantMatrix.positiveAdjugate_realMatrix_left_act {m : ℕ}
    (M : LevelSixDeterminantMatrix m) (hm : 0 < m) (w : ℍ) :
    M.positiveAdjugate.realMatrix hm • (M.realMatrix hm • w) = w := by
  rw [← LevelSixDeterminantMatrix.realMatrix_mul_smul hm hm M.positiveAdjugate M]
  apply LevelSixDeterminantMatrix.realMatrix_smul_eq_self_of_eq_smul_one _ _ (-(m : ℤ))
  change (-M.matrix.adjugate) * M.matrix = _
  rw [Matrix.neg_mul, Matrix.adjugate_mul, M.determinant]
  exact neg_smul (m : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) |>.symm

/-- The positive adjugate of a normalized moving fixed matrix is again a
normalized moving fixed matrix in the same branch. -/
noncomputable def LevelSixNormalizedTwistedFixed.positiveAdjugate {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LevelSixNormalizedTwistedFixed hn z) : LevelSixNormalizedTwistedFixed hn z := by
  let hm := Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn
  refine ⟨M.atTwo, M.atThree, M.raw.positiveAdjugate, ?_, ?_, ?_, ?_⟩
  · change 0 < (-M.raw.matrix.adjugate) 1 0
    rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
    change 0 < -(-M.raw.matrix 1 0)
    simpa only [neg_neg] using M.lowerLeft_pos
  · intro i
    fin_cases i
    · change _ ∣ (-M.raw.matrix.adjugate) 0 0
      rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
      exact dvd_neg.mpr (M.diag_dvd 1)
    · change _ ∣ (-M.raw.matrix.adjugate) 1 1
      rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
      exact dvd_neg.mpr (M.diag_dvd 0)
  · exact (congrArg (M.raw.positiveAdjugate.realMatrix hm • ·) M.fixes).symm.trans
      (M.raw.positiveAdjugate_realMatrix_left_act hm z)
  · intro h
    apply M.moving
    funext w
    have he := congrFun h (M.raw.realMatrix hm • w)
    rw [M.raw.positiveAdjugate_realMatrix_left_act] at he
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm

private theorem LevelSixDeterminantMatrix.positiveAdjugate_involutive {m : ℕ}
    (M : LevelSixDeterminantMatrix m) : M.positiveAdjugate.positiveAdjugate = M := by
  apply LevelSixDeterminantMatrix.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LevelSixDeterminantMatrix.positiveAdjugate, Matrix.adjugate_fin_two]

/-- Positive adjugation is a true involution on the fixed raw matrices. -/
theorem LevelSixNormalizedTwistedFixed.positiveAdjugate_involutive {n : ℕ}
    {hn : 0 < n} {z : ℍ} :
    Function.Involutive (LevelSixNormalizedTwistedFixed.positiveAdjugate (hn := hn) (z := z)) := by
  intro M
  apply LevelSixNormalizedTwistedFixed.ext
  · rfl
  · rfl
  · exact heq_of_eq M.raw.positiveAdjugate_involutive

private theorem LevelSixDeterminantMatrix.realMatrix_denom_complex {m : ℕ}
    (M : LevelSixDeterminantMatrix m) (hm : 0 < m) (w : ℂ) :
    UpperHalfPlane.denom (M.realMatrix hm) w = (M.matrix 1 0 : ℂ) * w + (M.matrix 1 1 : ℂ) := by
  change (((M.matrix 1 0 : ℤ) : ℝ) : ℂ) * w + (((M.matrix 1 1 : ℤ) : ℝ) : ℂ) = _
  push_cast
  rfl

private theorem LevelSixNormalizedTwistedFixed.denominator_identities {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LevelSixNormalizedTwistedFixed hn z) :
    let m := levelSixAtkinDegree M.atTwo M.atThree * n
    let hm := Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn
    let A := M.raw.realMatrix hm
    let B := M.positiveAdjugate.raw.realMatrix hm
    let ell := UpperHalfPlane.denom A z
    let mu := UpperHalfPlane.denom A (conj (z : ℂ))
    ell * mu = (m : ℂ) ∧
    ell + mu = (M.raw.matrix 0 0 : ℂ) + (M.raw.matrix 1 1 : ℂ) ∧
    UpperHalfPlane.denom B z = -mu ∧ UpperHalfPlane.denom B (conj (z : ℂ)) = -ell := by
  dsimp only
  let hm := Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn
  let A := M.raw.realMatrix hm
  let a : ℂ := M.raw.matrix 0 0
  let b : ℂ := M.raw.matrix 0 1
  let c : ℂ := M.raw.matrix 1 0
  let d : ℂ := M.raw.matrix 1 1
  let Z : ℂ := z
  let m := levelSixAtkinDegree M.atTwo M.atThree * n
  have hₙ : 0 < A.det.val := by
    dsimp only [A]
    rw [M.raw.realMatrix_det]
    exact_mod_cast hm
  have hfix := congrArg (fun v : ℍ ↦ (v : ℂ)) M.fixes
  rw [M.raw.coe_realMatrix_smul] at hfix
  have hf : a * Z + b = Z * (c * Z + d) :=
    (div_eq_iff (M.raw.denom_ne_zero hm z)).mp hfix
  have he : a * 1 + b - Z * (c * 1 + d) = (c * conj Z + d) * (1 - Z) := by
    have h := (fixedMobius_equations A hₙ z M.fixes 1).1
    unfold UpperHalfPlane.num at h
    rw [M.raw.realMatrix_denom_complex, M.raw.realMatrix_denom_complex] at h
    exact h
  have hlin : a - d = c * (Z + conj Z) := by
    have hh : (a - d - c * (Z + conj Z)) * (1 - Z) = 0 := by
      linear_combination he - hf
    have hne : 1 - Z ≠ 0 := by
      intro hh'
      have hi : (1 : ℂ) = (z : ℂ) := sub_eq_zero.mp hh'
      have hzero := congrArg Complex.im hi
      simp only [Complex.one_im] at hzero
      exact z.im_pos.ne' hzero.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hne)
  have hdet : a * d - b * c = (m : ℂ) := by
    have hd := M.raw.determinant
    rw [Matrix.det_fin_two] at hd
    dsimp only [a, b, c, d]
    exact_mod_cast hd
  have hmu : c * conj Z + d = a - c * Z := by linear_combination -hlin
  have hell : c * Z + d = a - c * conj Z := by linear_combination -hlin
  simp only [LevelSixDeterminantMatrix.realMatrix_denom_complex]
  change (c * Z + d) * (c * conj Z + d) = _ ∧
    c * Z + d + (c * conj Z + d) = a + d ∧ _ ∧ _
  refine ⟨?_, by linear_combination -hlin, ?_, ?_⟩
  · rw [hmu]
    linear_combination c * hf + hdet
  · change ((M.raw.positiveAdjugate.matrix 1 0 : ℤ) : ℂ) * Z +
      ((M.raw.positiveAdjugate.matrix 1 1 : ℤ) : ℂ) = -(c * conj Z + d)
    simp only [LevelSixDeterminantMatrix.positiveAdjugate,
      Matrix.adjugate_fin_two, Matrix.neg_apply]
    change ((-(-M.raw.matrix 1 0) : ℤ) : ℂ) * Z + ((-M.raw.matrix 0 0 : ℤ) : ℂ) = _
    simp only [neg_neg, Int.cast_neg]
    change c * Z + -a = _
    linear_combination -hlin
  · change ((M.raw.positiveAdjugate.matrix 1 0 : ℤ) : ℂ) * conj Z +
      ((M.raw.positiveAdjugate.matrix 1 1 : ℤ) : ℂ) = -(c * Z + d)
    simp only [LevelSixDeterminantMatrix.positiveAdjugate,
      Matrix.adjugate_fin_two, Matrix.neg_apply]
    change ((-(-M.raw.matrix 1 0) : ℤ) : ℂ) * conj Z + ((-M.raw.matrix 0 0 : ℤ) : ℂ) = _
    simp only [neg_neg, Int.cast_neg]
    change c * conj Z + -a = _
    linear_combination -hlin

/-- A single simple-residue term after resolution into the stabilizer
witnesses. At an unramified point this is the actual kernel residue. -/
noncomputable def LevelSixNormalizedTwistedFixed.simpleWeightFourResidue {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LevelSixNormalizedTwistedFixed hn z) : ℂ :=
  let A := M.raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn)
  let ρ := fixedMobiusMultiplier A z
  (n : ℂ) * ρ ^ 2 / (1 - ρ)

private theorem LevelSixNormalizedTwistedFixed.denom_ne_conj {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LevelSixNormalizedTwistedFixed hn z) :
    let A := M.raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn)
    UpperHalfPlane.denom A z ≠ UpperHalfPlane.denom A (conj (z : ℂ)) := by
  dsimp only
  rw [M.raw.realMatrix_denom_complex, M.raw.realMatrix_denom_complex]
  intro h
  have hc : (M.raw.matrix 1 0 : ℂ) ≠ 0 := by exact_mod_cast M.lowerLeft_pos.ne'
  exact cayley_conj_ne z z (mul_left_cancel₀ hc (add_right_cancel h))

/-- For the positive `J′` normalization, pairing simple residue terms of
positive adjugates yields the exact weight `n - r²/e`. -/
theorem LevelSixNormalizedTwistedFixed.simpleWeightFourResidue_add_positiveAdjugate {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LevelSixNormalizedTwistedFixed hn z) :
    M.simpleWeightFourResidue + M.positiveAdjugate.simpleWeightFourResidue =
      (n : ℂ) - ((M.raw.matrix 0 0 : ℂ) + (M.raw.matrix 1 1 : ℂ)) ^ 2 /
        (levelSixAtkinDegree M.atTwo M.atThree : ℂ) := by
  let e := levelSixAtkinDegree M.atTwo M.atThree
  let hp := Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn
  let A := M.raw.realMatrix hp
  let B := M.positiveAdjugate.raw.realMatrix hp
  let ell := UpperHalfPlane.denom A z
  let mu := UpperHalfPlane.denom A (conj (z : ℂ))
  obtain ⟨hprod, htrace, hBz, hBc⟩ := M.denominator_identities
  change ell * mu = ((e * n : ℕ) : ℂ) at hprod
  simp only [Nat.cast_mul] at hprod
  change ell + mu = (M.raw.matrix 0 0 : ℂ) + (M.raw.matrix 1 1 : ℂ) at htrace
  change UpperHalfPlane.denom B z = -mu at hBz
  change UpperHalfPlane.denom B (conj (z : ℂ)) = -ell at hBc
  have hell : ell ≠ 0 := denom_ne_zero A z
  have he : (e : ℂ) ≠ 0 := by exact_mod_cast (levelSixAtkinDegree_pos M.atTwo M.atThree).ne'
  have hmu : mu ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact (mul_ne_zero he (by exact_mod_cast hn.ne')) hprod.symm
  have hne : ell ≠ mu := M.denom_ne_conj
  change (n : ℂ) * (UpperHalfPlane.denom A (conj (z : ℂ)) / ell) ^ 2 /
        (1 - UpperHalfPlane.denom A (conj (z : ℂ)) / ell) +
      (n : ℂ) * (UpperHalfPlane.denom B (conj (z : ℂ)) / UpperHalfPlane.denom B z) ^ 2 /
        (1 - UpperHalfPlane.denom B (conj (z : ℂ)) / UpperHalfPlane.denom B z) = _
  rw [hBc, hBz, neg_div_neg_eq, ← htrace]
  change (n : ℂ) * (mu / ell) ^ 2 / (1 - mu / ell) +
    (n : ℂ) * (ell / mu) ^ 2 / (1 - ell / mu) = n - (ell + mu) ^ 2 / (e : ℂ)
  have hp₀ : ell - mu ≠ 0 := sub_ne_zero.mpr hne
  have hm₀ : 1 - mu / ell = (ell - mu) / ell := by field_simp
  have hm₁ : 1 - ell / mu = (mu - ell) / mu := by field_simp
  rw [hm₀, hm₁, show mu - ell = -(ell - mu) by ring]
  calc
    _ = -(n : ℂ) * (ell ^ 2 + ell * mu + mu ^ 2) / (ell * mu) := by
      field_simp [hell, hmu, hp₀]
      ring
    _ = n - (ell + mu) ^ 2 / (e : ℂ) := by
      have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [show -(n : ℂ) * (ell ^ 2 + ell * mu + mu ^ 2) =
          -(n : ℂ) * ((ell + mu) ^ 2 - ell * mu) by ring, hprod]
      field_simp [hnn, he]
      ring

/-- At an unramified point the simple residue term is the value at the
center of the regularized analytic weighted kernel germ. -/
theorem LevelSixNormalizedTwistedFixed.exists_analytic_simpleWeightFourResidue {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LevelSixNormalizedTwistedFixed hn z)
    (horder : analyticOrderAt
      (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) (z : ℂ) = 1) :
    let A := M.raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn)
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧ H (z : ℂ) = M.simpleWeightFourResidue ∧
      (fun w ↦ (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n A w) =ᶠ[𝓝[≠] (z : ℂ)] H := by
  let hp := Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn
  let A := M.raw.realMatrix hp
  have hA : 0 < A.det.val := by
    dsimp only [A]
    rw [M.raw.realMatrix_det]
    exact_mod_cast hp
  have hdet : (A.det.val : ℂ) = ((levelSixAtkinDegree M.atTwo M.atThree * n : ℕ) : ℂ) := by
    dsimp only [A]
    rw [M.raw.realMatrix_det]
    norm_cast
  obtain ⟨H, hH, hHz, hloc⟩ := exists_analyticAt_levelSixDiagonalWeightFourKernel n hA z
    M.fixes (show 0 < (1 : ℕ) from Nat.one_pos) (by simpa using horder) M.moving
  refine ⟨H, hH, ?_, hloc⟩
  have hprod := M.denominator_identities.1
  let ell := UpperHalfPlane.denom A z
  let mu := UpperHalfPlane.denom A (conj (z : ℂ))
  have hprod' : ell * mu = (A.det.val : ℂ) := hprod.trans hdet.symm
  rw [hHz, ← hprod', Nat.cast_one, pow_one]
  change (n : ℂ) * (ell * mu) ^ 2 / ell ^ 4 * (1 / (1 - mu / ell)) =
    (n : ℂ) * (mu / ell) ^ 2 / (1 - mu / ell)
  have hell : ell ≠ 0 := denom_ne_zero A z
  rw [mul_pow, div_pow, ← mul_assoc (n : ℂ), ← mul_div_assoc,
    show ell ^ 4 = ell ^ 2 * ell ^ 2 by ring]
  field_simp [hell]

end NewmanParity
