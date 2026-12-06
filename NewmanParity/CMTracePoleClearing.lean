import NewmanParity.CMClearingForm
import NewmanParity.CMLevelSixClassProduct
import NewmanParity.LevelSixHauptmodulFibers
import NewmanParity.RegularizedLogDerivative
import NewmanParity.AnalyticTraceSlash

/-!
# Cancelling the poles of the actual level-six CM logarithmic derivative

The argument is `H_D^*(J(z))` from the trace formula. A root of this function
is on an extended level-six orbit of a CM point. In the Atkin–Lehner normal
form of the orbit, the representative remains a CM form of discriminant `−D`
and the final integral transformation preserves the classical `j`.
-/

open Complex UpperHalfPlane Polynomial ModularGroup
open scoped MatrixGroups Manifold Real

namespace NewmanParity

/-- The analytic argument of the negative logarithmic derivative in the
trace formula; the variable is the complex upper half-plane chart. -/
noncomputable def cmTraceArgument {D : ℕ} (hd : 0 < D) (w : ℂ) : ℂ :=
  levelSixTraceArgument (cmLevelSixClassPolynomial hd) w

/-- The uncorrected analytic trace lift `−Θ log H_D^*(J)`; its constant
coefficient is the class number, rather than zero. -/
noncomputable def cmAnalyticTrace {D : ℕ} (hd : 0 < D) (z : ℍ) : ℂ :=
  negativeThetaLogDerivative (cmTraceArgument hd) z

private theorem analyticOnNhd_cmTraceArgument {D : ℕ} (hd : 0 < D) :
    AnalyticOnNhd ℂ (cmTraceArgument hd) upperHalfPlaneSet :=
  analyticOnNhd_levelSixTraceArgument (cmLevelSixClassPolynomial hd)

private theorem analyticOnNhd_cmClearingForm (D : ℕ) :
    AnalyticOnNhd ℂ (fun w ↦ cmClearingForm D (ofComplex w)) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp (cmClearingForm D).holo').analyticOnNhd
    isOpen_upperHalfPlaneSet

/-- Each possible logarithmic pole lies above a root of the classical
Hilbert class polynomial. This uses actual upper-half-plane CM fibers. -/
theorem cmClearingForm_zero_of_cmTraceArgument_zero {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) (z : ℍ)
    (hz : cmTraceArgument hd z = 0) : cmClearingForm D z = 0 := by
  classical
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  unfold cmTraceArgument levelSixTraceArgument cmLevelSixClassPolynomial at hz
  rw [ofComplex_apply, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨A, _, hA⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hA
  revert hA
  refine Quotient.inductionOn A ?_
  intro Q hQ
  rw [levelSixCMOrbitJ_mk] at hQ
  obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective (Q.point hd) z).mp hQ.symm
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  let R := Q.atkinRepresentative hd b c
  have hz' : z = (γ : SL(2, ℤ)) • R.point hd := by
    rw [← hg, hγ, Equiv.Perm.mul_apply, ← LevelSixCMForm.point_atkinRepresentative,
      levelSixGammaPerm_apply]
  rw [cmClearingForm_apply]
  change (cmClassPolynomial D).eval (modularJ z) * _ = 0
  rw [hz', modularJ_smul]
  change (cmClassPolynomial D).eval (modularJ (R.toPositiveCMForm.point hd)) * _ = 0
  rw [← show cmClassJ D (R.toPositiveCMForm.idealClass hd hD hsq) =
      modularJ (R.toPositiveCMForm.point hd) from R.toPositiveCMForm.cmClassJ_idealClass hd hD hsq,
    cmClassPolynomial_isRoot D _, zero_mul]

/-- The actual product after analytic continuation at its removable singularities. -/
noncomputable def cmClearedAnalyticTrace {D : ℕ} (hd : 0 < D) (z : ℍ) : ℂ :=
  -(2 * π * I)⁻¹ * regularizedLogDerivative upperHalfPlaneSet
    (fun w ↦ cmClearingForm D (ofComplex w)) (cmTraceArgument hd) z

/-- The Hilbert factor makes the analytic trace holomorphic in the upper half-plane. -/
theorem mdifferentiable_cmClearedAnalyticTrace {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) : MDiff (cmClearedAnalyticTrace hd) := by
  have h := analyticOnNhd_regularizedLogDerivative (analyticOnNhd_cmClearingForm D)
    (analyticOnNhd_cmTraceArgument hd) (fun w hw hz ↦ by
      have he : ((ofComplex w : ℍ) : ℂ) = w :=
        congrArg (fun z : ℍ ↦ (z : ℂ)) (ofComplex_apply_of_im_pos hw)
      exact cmClearingForm_zero_of_cmTraceArgument_zero hd hD hsq (ofComplex w) (he.symm ▸ hz))
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine (h.differentiableOn.const_mul (-(2 * π * I)⁻¹)).congr ?_
  intro w hw
  rw [Function.comp_apply, cmClearedAnalyticTrace, ofComplex_apply_of_im_pos hw]

/-- Away from the CM roots, the holomorphic continuation is the actual product. -/
theorem cmClearedAnalyticTrace_eq_mul {D : ℕ} (hd : 0 < D) (z : ℍ)
    (hz : cmTraceArgument hd z ≠ 0) :
    cmClearedAnalyticTrace hd z = cmClearingForm D z * cmAnalyticTrace hd z := by
  rw [cmClearedAnalyticTrace, regularizedLogDerivative_eq (analyticOnNhd_cmClearingForm D)
    (analyticOnNhd_cmTraceArgument hd) z.coe_im_pos hz, ofComplex_apply, cmAnalyticTrace,
    negativeThetaLogDerivative]
  ring

end NewmanParity
