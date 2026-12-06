module

public import NewmanParity.LevelSixHauptmodulCusps
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Tactic.FieldSimp

/-! Under a change of cusp the normalized logarithmic derivative transforms
as a weight-two coefficient of a differential. -/

public section

open Complex Filter ModularForm UpperHalfPlane ModularGroup Polynomial
open scoped MatrixGroups ModularForm Topology Manifold Real

namespace NewmanParity

/-- The normalized negative logarithmic derivative in the upper-half-plane
chart, with `Θ = (2πi)⁻¹ d/dz`. -/
@[expose] noncomputable def negativeThetaLogDerivative (f : ℂ → ℂ) (z : ℍ) : ℂ :=
  -(2 * π * I)⁻¹ * logDeriv f z

/-- The complex coordinate formula of an integral fractional linear map. -/
noncomputable def integralMoebius (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  num γ z / denom γ z

/-- The fractional linear map agrees with the upper-half-plane action. -/
theorem integralMoebius_coe (γ : SL(2, ℤ)) (z : ℍ) :
    integralMoebius γ z = (γ • z : ℍ) := by
  rw [integralMoebius, sl_moeb, coe_smul_of_det_pos (by simp)]

/-- The derivative of an integral fractional linear map, using determinant one. -/
theorem hasDerivAt_integralMoebius (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (integralMoebius γ) ((denom γ z)⁻¹ ^ 2) (z : ℂ) := by
  let G : GL (Fin 2) ℝ := γ
  have hnum : HasDerivAt (num G) (G 0 0 : ℂ) (z : ℂ) := by
    change HasDerivAt (fun w : ℂ ↦ (G 0 0 : ℂ) * w + (G 0 1 : ℂ)) _ _
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (z : ℂ)).const_mul (G 0 0 : ℂ)).add_const (G 0 1 : ℂ))
  have hdenom : HasDerivAt (denom G) (G 1 0 : ℂ) (z : ℂ) := by
    change HasDerivAt (fun w : ℂ ↦ (G 1 0 : ℂ) * w + (G 1 1 : ℂ)) _ _
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (z : ℂ)).const_mul (G 1 0 : ℂ)).add_const (G 1 1 : ℂ))
  have h := hnum.div hdenom (denom_ne_zero G z)
  change HasDerivAt (integralMoebius γ) _ _ at h
  convert h using 1
  change (denom G z)⁻¹ ^ 2 = _
  rw [inv_pow, ← one_div]
  congr 1
  have hdet : (G 0 0 : ℂ) * (G 1 1 : ℂ) - (G 0 1 : ℂ) * (G 1 0 : ℂ) = 1 := by
    have hR : (G 0 0 : ℝ) * G 1 1 - G 0 1 * G 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      change Matrix.det ((Int.castRingHom ℝ).mapMatrix (γ : Matrix (Fin 2) (Fin 2) ℤ)) = 1
      rw [← RingHom.map_det, γ.property, map_one]
    exact_mod_cast hR
  rw [← hdet]
  simp only [num, denom]
  ring

/-- An integral slash of weight two is the logarithmic derivative of the
pulled-back analytic argument. The equality includes totalized values at zeros. -/
theorem negativeThetaLogDerivative_slash {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f upperHalfPlaneSet) (γ : SL(2, ℤ)) (z : ℍ) :
    (negativeThetaLogDerivative f ∣[(2 : ℤ)] γ) z =
      negativeThetaLogDerivative (f ∘ integralMoebius γ) z := by
  have hf' : DifferentiableAt ℂ f (integralMoebius γ z) := by
    rw [integralMoebius_coe]
    exact (hf _ (γ • z).coe_im_pos).differentiableAt
  rw [SL_slash_apply, negativeThetaLogDerivative, negativeThetaLogDerivative, logDeriv, logDeriv,
    Pi.div_apply, Pi.div_apply, deriv_comp _ hf' (hasDerivAt_integralMoebius γ z).differentiableAt,
    (hasDerivAt_integralMoebius γ z).deriv, Function.comp_apply, integralMoebius_coe,
    zpow_neg, zpow_ofNat, inv_pow]
  ring

/-- The composition of a polynomial with the analytic level-six Hauptmodul,
expressed in the complex upper-half-plane chart. -/
@[expose] noncomputable def levelSixTraceArgument (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  P.eval (levelSixAnalyticJ (ofComplex z))

/-- The argument of the level-six trace is analytic on the upper half-plane. -/
theorem analyticOnNhd_levelSixTraceArgument (P : Polynomial ℂ) :
    AnalyticOnNhd ℂ (levelSixTraceArgument P) upperHalfPlaneSet := by
  have h := (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixAnalyticJ).analyticOnNhd
    isOpen_upperHalfPlaneSet
  exact fun z hz ↦ (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P _ trivial).comp (h z hz)

/-- The normalized logarithmic derivative of a polynomial in the actual level-six Hauptmodul
is invariant under weight-two integral slash by the ordinary level-six group. -/
theorem levelSixTraceArgument_slash (P : Polynomial ℂ) (γ : CongruenceSubgroup.Gamma0 6) :
    negativeThetaLogDerivative (levelSixTraceArgument P) ∣[(2 : ℤ)] (γ : SL(2, ℤ)) =
      negativeThetaLogDerivative (levelSixTraceArgument P) := by
  ext z
  rw [negativeThetaLogDerivative_slash (analyticOnNhd_levelSixTraceArgument P)]
  have h : levelSixTraceArgument P ∘ integralMoebius (γ : SL(2, ℤ)) =ᶠ[𝓝 (z : ℂ)]
      levelSixTraceArgument P := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let v : ℍ := ⟨w, hw⟩
    change levelSixTraceArgument P (integralMoebius (γ : SL(2, ℤ)) v) =
      levelSixTraceArgument P (v : ℂ)
    rw [integralMoebius_coe]
    simp only [levelSixTraceArgument, ofComplex_apply]
    exact congrArg P.eval (levelSixAnalyticJ_smul γ
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)) v)
  unfold negativeThetaLogDerivative logDeriv
  rw [Pi.div_apply, Pi.div_apply, h.deriv_eq, h.eq_of_nhds]

end NewmanParity
