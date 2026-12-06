module

public import NewmanParity.LevelSixDeterminantTwists
import all NewmanParity.LevelSixCMOrbits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed fractional linear maps are determined by their derivatives

Conjugating a real fractional linear map fixing `z` by `(w-z)/(w-conj z)`
turns the map into multiplication. Its multiplier is its derivative at `z`.
-/

public section

open Complex Filter Matrix UpperHalfPlane Set Topology
open scoped MatrixGroups ComplexConjugate

namespace NewmanParity

/-- The fractional-linear expression in the upper-half-plane chart. -/
@[expose] noncomputable def realMobiusChart (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  UpperHalfPlane.num A w / UpperHalfPlane.denom A w

/-- The complex chart agrees with the upper-half-plane action for a positive determinant. -/
theorem realMobiusChart_coe {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (z : ℍ) :
    realMobiusChart A (z : ℂ) = (A • z : ℍ) := (coe_smul_of_det_pos hA z).symm

/-- A projective symmetry of the Hauptmodul admits a real matrix representative
with positive determinant. -/
theorem levelSixProjectiveGroup_exists_realMatrix (g : levelSixProjectiveGroup) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ ∀ z : ℍ, A • z = g.val z := by
  obtain ⟨δ, b, c, hg⟩ := levelSixProjectiveGroup_normalForm g.property
  let M := δ • levelSixAtkinIntegral b c
  let hp := levelSixAtkinDegree_pos b c
  refine ⟨M.realMatrix hp, ?_, ?_⟩
  · rw [M.realMatrix_det]
    exact_mod_cast hp
  · intro z
    rw [LevelSixDeterminantMatrix.realMatrix_smul_smul, levelSixAtkinIntegral_realMatrix_smul,
      hg, Equiv.Perm.mul_apply, levelSixGammaPerm_apply]

private theorem cayley_conj_ne (z w : ℍ) : (w : ℂ) ≠ conj (z : ℂ) := by
  intro h
  have he := congrArg Complex.im h
  rw [Complex.conj_im] at he
  linarith [z.coe_im_pos, w.coe_im_pos]

private noncomputable def fixedCayley (z : ℍ) (w : ℂ) : ℂ :=
  (w - (z : ℂ)) / (w - conj (z : ℂ))

private theorem fixedCayley_injective (z : ℍ) :
    Function.Injective (fun w : ℍ ↦ fixedCayley z w) := by
  intro w u he
  have h := (div_eq_div_iff (sub_ne_zero.mpr (cayley_conj_ne z w))
    (sub_ne_zero.mpr (cayley_conj_ne z u))).mp he
  apply UpperHalfPlane.ext
  apply mul_right_cancel₀ (sub_ne_zero.mpr (cayley_conj_ne z z))
  linear_combination h

/-- The derivative of a real projective map at its nonreal fixed point is
its conjugate denominator divided by its ordinary denominator. -/
@[expose] noncomputable def fixedMobiusMultiplier (A : GL (Fin 2) ℝ) (z : ℍ) : ℂ :=
  UpperHalfPlane.denom A (conj (z : ℂ)) / UpperHalfPlane.denom A (z : ℂ)

private theorem fixedMobius_equations (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) (w : ℂ) :
    UpperHalfPlane.num A w - (z : ℂ) * UpperHalfPlane.denom A w =
      UpperHalfPlane.denom A (conj (z : ℂ)) * (w - (z : ℂ)) ∧
    UpperHalfPlane.num A w - conj (z : ℂ) * UpperHalfPlane.denom A w =
      UpperHalfPlane.denom A (z : ℂ) * (w - conj (z : ℂ)) := by
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let c : ℂ := A 1 0
  let d : ℂ := A 1 1
  let Z : ℂ := (z : ℂ)
  have h := congrArg ((↑) : ℍ → ℂ) hz
  rw [coe_smul_of_det_pos hA] at h
  have he : a * Z + b = Z * (c * Z + d) := (div_eq_iff (denom_ne_zero A z)).mp h
  have he' : a * conj Z + b = conj Z * (c * conj Z + d) := by
    have h' := congrArg (starRingEnd ℂ) he
    simpa only [map_add, map_mul, a, b, c, d, Complex.conj_ofReal] using h'
  have hlin : a - d - c * (Z + conj Z) = 0 := by
    have h' : (a - d - c * (Z + conj Z)) * (Z - conj Z) = 0 := by
      linear_combination he - he'
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (cayley_conj_ne z z))
  change a * w + b - Z * (c * w + d) = (c * conj Z + d) * (w - Z) ∧
    a * w + b - conj Z * (c * w + d) = (c * Z + d) * (w - conj Z)
  constructor
  · linear_combination he + (w - Z) * hlin
  · linear_combination he' + (w - conj Z) * hlin

private theorem fixedCayley_smul (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) (w : ℍ) :
    fixedCayley z (A • w : ℍ) = fixedMobiusMultiplier A z * fixedCayley z w := by
  obtain ⟨hw₁, hw₂⟩ := fixedMobius_equations A hA z hz (w : ℂ)
  have hd := denom_ne_zero A w
  have hp := denom_ne_zero A z
  have hw := sub_ne_zero.mpr (cayley_conj_ne z w)
  have he (y : ℂ) : num A (w : ℂ) / denom A (w : ℂ) - y =
      (num A (w : ℂ) - y * denom A (w : ℂ)) / denom A (w : ℂ) := by
    apply (eq_div_iff hd).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd]
  rw [fixedCayley, coe_smul_of_det_pos hA, he (z : ℂ), he (conj (z : ℂ)),
    hw₁, hw₂, fixedMobiusMultiplier, fixedCayley]
  field_simp [hp, hw, hd]

/-- Equality of multipliers at a shared nonreal fixed point implies equality
of the entire projective actions, not only of the two germs. -/
theorem fixedMobius_smul_eq_of_multiplier_eq {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (hB : 0 < B.det.val) (z : ℍ) (hAz : A • z = z) (hBz : B • z = z)
    (h : fixedMobiusMultiplier A z = fixedMobiusMultiplier B z) (w : ℍ) : A • w = B • w := by
  apply fixedCayley_injective z
  change fixedCayley z (A • w : ℍ) = fixedCayley z (B • w : ℍ)
  rw [fixedCayley_smul A hA z hAz, fixedCayley_smul B hB z hBz, h]

/-- The real fraction is analytic throughout the upper half-plane chart. -/
theorem analyticAt_realMobiusChart (A : GL (Fin 2) ℝ) (z : ℍ) :
    AnalyticAt ℂ (realMobiusChart A) (z : ℂ) :=
  ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const).fun_div
    ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const) (denom_ne_zero A z)

/-- The centered fractional-linear map factors by the centered variable
with an analytic quotient near the fixed point. -/
theorem realMobiusChart_sub_fixed {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) :
    (fun w ↦ realMobiusChart A w - (z : ℂ)) =ᶠ[𝓝 (z : ℂ)]
      fun w ↦ (w - (z : ℂ)) *
        (denom A (conj (z : ℂ)) / denom A w) := by
  have hda : AnalyticAt ℂ (UpperHalfPlane.denom A) (z : ℂ) :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  filter_upwards [hda.continuousAt.eventually_ne (denom_ne_zero A z)] with w hw
  have he := (fixedMobius_equations A hA z hz w).1
  dsimp only [realMobiusChart]
  field_simp [hw]
  linear_combination he

/-- In the complex chart, a fixed map's derivative is its Cayley multiplier. -/
theorem hasDerivAt_realMobiusChart_fixed (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) :
    HasDerivAt (realMobiusChart A) (fixedMobiusMultiplier A z) (z : ℂ) := by
  let Z : ℂ := (z : ℂ)
  have hd : UpperHalfPlane.denom A Z ≠ 0 := denom_ne_zero A z
  have hda : AnalyticAt ℂ (UpperHalfPlane.denom A) Z :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have dh : HasDerivAt (fun w : ℂ ↦ (w - Z) * UpperHalfPlane.denom A (conj Z))
      (UpperHalfPlane.denom A (conj Z)) Z := by
    simpa using (((hasDerivAt_id Z).sub_const Z).mul_const (UpperHalfPlane.denom A (conj Z)))
  have h := (dh.div hda.differentiableAt.hasDerivAt hd).add_const Z
  simp only [sub_self, zero_mul, sub_zero] at h
  have hh : (UpperHalfPlane.denom A (conj Z) * UpperHalfPlane.denom A Z) /
      UpperHalfPlane.denom A Z ^ 2 = fixedMobiusMultiplier A z := by
    rw [fixedMobiusMultiplier]
    field_simp [hd]
    ring
  rw [hh] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hda.continuousAt.eventually_ne hd] with w hw
  have hx := (fixedMobius_equations A hA z hz w).1
  change num A w / denom A w = (w - Z) * denom A (conj Z) / denom A w + Z
  field_simp [hw]
  linear_combination hx

end NewmanParity
