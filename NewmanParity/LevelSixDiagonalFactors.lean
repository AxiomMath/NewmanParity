module

public import NewmanParity.LevelSixHauptmodulCusps
public import NewmanParity.LevelSixEllipticMatrices
import all NewmanParity.LevelSixEllipticMatrices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivatives of individual diagonal factors at CM points

At an elliptic fixed point the derivative of the integral Möbius map is
its determinant divided by the square of the denominator. That derivative
cannot equal one for a matrix with positive lower-left entry and positive
determinant. Consequently the diagonal Hauptmodul difference has simple
vanishing precisely when the Hauptmodul is unramified there.
-/

public section

open Complex UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold

namespace NewmanParity

variable {n : ℕ} {r : ℤ} {β : ZMod 12}

/-- The fractional linear transformation associated with the integral matrix,
viewed as a complex-valued function in the upper-half-plane chart. -/
@[expose] noncomputable def LevelSixEllipticMatrix.complexMobius
    (M : LevelSixEllipticMatrix n r β) (z : ℂ) : ℂ :=
  ((M.matrix 0 0 : ℂ) * z + (M.matrix 0 1 : ℂ)) /
    ((M.matrix 1 0 : ℂ) * z + (M.matrix 1 1 : ℂ))

private theorem matrix_denom_im (M : LevelSixEllipticMatrix n r β) (z : ℍ) :
    0 < (((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ))).im := by
  have hc : (0 : ℝ) < M.matrix 1 0 := by exact_mod_cast M.lowerLeft_pos
  simpa only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    using mul_pos hc z.coe_im_pos

/-- The chart formula agrees with the genuine `GL₂⁺(ℝ)` action on `ℍ`. -/
theorem LevelSixEllipticMatrix.complexMobius_eq_smul (hn : 0 < n)
    (M : LevelSixEllipticMatrix n r β) (z : ℍ) :
    M.complexMobius (z : ℂ) = (M.realMatrix hn • z : ℍ) := by
  rw [coe_smul_of_det_pos (M.realMatrix_det_pos hn)]
  change ((M.matrix 0 0 : ℂ) * (z : ℂ) + (M.matrix 0 1 : ℂ)) /
      ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) =
    (((M.matrix 0 0 : ℝ) : ℂ) * (z : ℂ) + ((M.matrix 0 1 : ℝ) : ℂ)) /
      (((M.matrix 1 0 : ℝ) : ℂ) * (z : ℂ) + ((M.matrix 1 1 : ℝ) : ℂ))
  push_cast
  rfl

/-- Differentiating the actual Möbius transformation includes the original
positive determinant, not a determinant-one normalization. -/
theorem LevelSixEllipticMatrix.hasDerivAt_complexMobius (M : LevelSixEllipticMatrix n r β)
    (z : ℍ) : HasDerivAt M.complexMobius
      ((n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2) (z : ℂ) := by
  let a : ℂ := M.matrix 0 0
  let b : ℂ := M.matrix 0 1
  let c : ℂ := M.matrix 1 0
  let d : ℂ := M.matrix 1 1
  let w : ℂ := z
  have hD : c * w + d ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    rw [zero_im] at hIm
    exact (matrix_denom_im M z).ne' hIm
  have ha := ((hasDerivAt_id w).const_mul a).add_const b
  have hc := ((hasDerivAt_id w).const_mul c).add_const d
  have h := ha.div hc hD
  have hdet : a * d - b * c = (n : ℂ) := by
    have hdet := M.determinant
    rw [Matrix.det_fin_two] at hdet
    dsimp only [a, b, c, d]
    exact_mod_cast hdet
  have heq : (a * 1 * (c * w + d) - (a * w + b) * (c * 1)) / (c * w + d) ^ 2 =
      (n : ℂ) / (c * w + d) ^ 2 := by
    congr 1
    linear_combination hdet
  change HasDerivAt M.complexMobius _ w at h
  simp only [id_eq] at h
  rw [heq] at h
  exact h

/-- The elliptic Möbius derivative cannot be one at an upper-half-plane
point, because its denominator lies strictly above the real line and its
square cannot be the positive real determinant. -/
theorem LevelSixEllipticMatrix.mobius_deriv_ne_one (hn : 0 < n)
    (M : LevelSixEllipticMatrix n r β) (z : ℍ) :
    (n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2 ≠ 1 := by
  let D := (M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)
  have hIm : 0 < D.im := matrix_denom_im M z
  have hD : D ≠ 0 := fun h ↦ hIm.ne' (by rw [h]; exact zero_im)
  intro h
  change (n : ℂ) / D ^ 2 = 1 at h
  have hsq : (n : ℂ) = D ^ 2 := by
    simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ hD)).mp h
  have him := congrArg Complex.im hsq
  simp only [natCast_im, pow_two, mul_im] at him
  have hre : D.re = 0 := by nlinarith only [him, hIm]
  have hr := congrArg Complex.re hsq
  simp only [natCast_re, pow_two, mul_re, hre, zero_mul, zero_sub] at hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith only [hr, hn', sq_nonneg D.im]

/-- The derivative of an actual diagonal Hauptmodul factor at a fixed point. -/
theorem hasDerivAt_levelSixDiagonalFactor (hn : 0 < n) (M : LevelSixEllipticMatrix n r β)
    (z : ℍ) (hfix : M.realMatrix hn • z = z) :
    HasDerivAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (M.realMatrix hn • ofComplex w))
      (deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) *
        (1 - (n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2))
      (z : ℂ) := by
  let J := levelSixAnalyticJ ∘ ofComplex
  let D := (n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2
  have hJ : DifferentiableAt ℂ J (z : ℂ) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_levelSixAnalyticJ z)
  have hMz : M.complexMobius (z : ℂ) = (z : ℂ) := by
    rw [M.complexMobius_eq_smul hn, hfix]
  have hM : HasDerivAt M.complexMobius D (z : ℂ) := M.hasDerivAt_complexMobius z
  have hJ' : HasDerivAt J (deriv J (z : ℂ)) (M.complexMobius (z : ℂ)) := by
    rw [hMz]
    exact hJ.hasDerivAt
  have hC := hJ'.comp (z : ℂ) hM
  have h := hJ.hasDerivAt.sub hC
  have hderiv : deriv J (z : ℂ) - deriv J (z : ℂ) * D =
      deriv J (z : ℂ) * (1 - D) := by ring
  rw [hderiv] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let ω : ℍ := ⟨w, hw⟩
  change _ = J w - J (M.complexMobius w)
  rw [show w = (ω : ℂ) from rfl, M.complexMobius_eq_smul hn]
  simp only [J, Function.comp_apply, ofComplex_apply]

/-- The diagonal factor has nonzero derivative exactly when the actual
Hauptmodul does at the fixed point. -/
theorem deriv_levelSixDiagonalFactor_ne_zero_iff (hn : 0 < n)
    (M : LevelSixEllipticMatrix n r β) (z : ℍ) (hfix : M.realMatrix hn • z = z) :
    deriv (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (M.realMatrix hn • ofComplex w)) (z : ℂ) ≠ 0 ↔
      deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) ≠ 0 := by
  rw [(hasDerivAt_levelSixDiagonalFactor hn M z hfix).deriv, mul_ne_zero_iff]
  exact and_iff_left (sub_ne_zero.mpr (M.mobius_deriv_ne_one hn z).symm)

end NewmanParity
