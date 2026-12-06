module

public import NewmanParity.JacobiEllipticCoefficients
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import all NewmanParity.JacobiEllipticCoefficients
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FunProp

/-!
# Holomorphy of the elliptic coefficients

The actual weight-two Jacobi function is jointly holomorphic, since the
three even theta nulls and eta do not vanish on the upper half-plane.
Differentiation under a period integral gives holomorphic coefficient functions.
-/

public section

open Complex UpperHalfPlane ModularForm MeasureTheory Filter Set
open scoped Real Manifold Topology ContDiff MatrixGroups

namespace NewmanParity

private theorem isOpen_jacobiDomain : IsOpen {p : ℂ × ℂ | 0 < p.2.im} :=
  isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)

private theorem contDiffAt_jacobiTheta₂ {p : ℂ × ℂ} (hp : 0 < p.2.im) :
    ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ jacobiTheta₂ z.1 z.2) p := by
  let D : Set (ℂ × ℂ) := {w | 0 < w.2.im}
  have hd : DifferentiableOn ℂ (fun z : ℂ × ℂ ↦ jacobiTheta₂ z.1 z.2) D :=
    fun w hw ↦ (hasFDerivAt_jacobiTheta₂ w.1 hw).differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fun w : ℂ × ℂ ↦ jacobiTheta₂_fderiv w.1 w.2) D := by
    intro w hw
    have hw' : 0 < w.2.im := hw
    obtain ⟨T, hT, hwT⟩ := exists_between hw'
    obtain ⟨S, hwS⟩ := exists_gt |w.1.im|
    let V : Set (ℂ × ℂ) := {u | |u.1.im| < S ∧ T < u.2.im}
    have hv : IsOpen V := (isOpen_lt (continuous_abs.comp
      (Complex.continuous_im.comp continuous_fst)) continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
    let u : ℤ → ℝ := fun n ↦ 3 * π * ((|n| : ℤ) : ℝ) ^ 2 *
      Real.exp (-π * (T * n ^ 2 - 2 * S * ((|n| : ℤ) : ℝ)))
    have hu : Summable u := by
      simp only [u, mul_assoc (3 * π)]
      exact (summable_pow_mul_jacobiTheta₂_term_bound S hT 2).mul_left _
    have hV : ContinuousOn (fun w : ℂ × ℂ ↦ jacobiTheta₂_fderiv w.1 w.2) V := by
      unfold jacobiTheta₂_fderiv
      refine continuousOn_tsum (fun n ↦ ?_) hu (fun n x hx ↦ ?_)
      · apply Continuous.continuousOn
        unfold jacobiTheta₂_term_fderiv
        fun_prop
      · exact (norm_jacobiTheta₂_term_fderiv_le n x.1 x.2).trans
          (mul_le_mul_of_nonneg_left (norm_jacobiTheta₂_term_le hT hx.1.le hx.2.le n)
            (by positivity))
    exact ((hV w ⟨hwS, hwT⟩).continuousAt (hv.mem_nhds ⟨hwS, hwT⟩)).continuousWithinAt
  have hD : IsOpen D := isOpen_jacobiDomain
  apply ContDiffOn.contDiffAt _ (hD.mem_nhds hp)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_fderivWithin hD.uniqueDiffOn]
  refine ⟨hd, by simp, contDiffOn_zero.mpr (hc.congr ?_)⟩
  intro w hw
  exact (hasFDerivAt_jacobiTheta₂ w.1 hw).hasFDerivWithinAt.fderivWithin (hD.uniqueDiffOn _ hw)

private theorem characteristic_contDiffAt {p : ℂ × ℂ} (hp : 0 < p.1.im) (a b : ℂ) :
    ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ jacobiCharacteristic a b z.1 z.2) p := by
  have hθ := contDiffAt_jacobiTheta₂ (p := (p.2 + a * p.1 + b, p.1)) hp
  have hcomp : ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦
      jacobiTheta₂ (z.2 + a * z.1 + b) z.1) p := by
    exact hθ.comp p (by fun_prop : ContDiffAt ℂ 1
      (fun z : ℂ × ℂ ↦ (z.2 + a * z.1 + b, z.1)) p)
  unfold jacobiCharacteristic
  exact (by fun_prop : ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦
    exp (π * I * (a ^ 2 * z.1 + 2 * a * (z.2 + b)))) p).mul hcomp

private theorem evenNull₂_ne_zero {z : ℂ} (hz : 0 < z.im) :
    jacobiCharacteristic (1 / 2) 0 z 0 ≠ 0 := by
  have h := jacobiTheta₂_tau_half_ne_zero (⟨z, hz⟩ : ℍ)
  change jacobiTheta₂ (z / 2) z ≠ 0 at h
  unfold jacobiCharacteristic
  apply mul_ne_zero (exp_ne_zero _)
  simpa [div_eq_mul_inv, mul_comm] using h

private theorem evenNull₃_ne_zero {z : ℂ} (hz : 0 < z.im) :
    jacobiCharacteristic 0 0 z 0 ≠ 0 := by
  simpa [jacobiCharacteristic, ← jacobiTheta_eq_jacobiTheta₂] using
    jacobiTheta_ne_zero_on_halfPlane (⟨z, hz⟩ : ℍ)

private theorem evenNull₄_ne_zero {z : ℂ} (hz : 0 < z.im) :
    jacobiCharacteristic 0 (1 / 2) z 0 ≠ 0 := by
  simpa [jacobiCharacteristic] using jacobiTheta₂_one_half_ne_zero (⟨z, hz⟩ : ℍ)

private theorem generatorA_contDiffAt {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ jacobiGeneratorA z.1 z.2) p := by
  unfold jacobiGeneratorA
  have hη : ContDiffAt ℂ 1 (fun w : ℂ ↦ η w) p.1 := by
    apply AnalyticAt.contDiffAt
    have hd : DifferentiableOn ℂ η {w : ℂ | 0 < w.im} :=
      fun _ hw ↦ (differentiableAt_eta_of_mem_upperHalfPlaneSet hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hp)
  have hn : ContDiffAt ℂ 1 (fun w : ℂ × ℂ ↦ -(jacobiCharacteristic (1 / 2) (1 / 2) w.1 w.2)^2) p :=
    ((characteristic_contDiffAt hp _ _).pow 2).neg
  have hd : ContDiffAt ℂ 1 (fun w : ℂ × ℂ ↦ η w.1 ^ 6) p :=
    (hη.comp p contDiffAt_fst).pow 6
  exact hn.div hd (pow_ne_zero _ (eta_ne_zero hp))

private theorem generatorB_contDiffAt {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ jacobiGeneratorB z.1 z.2) p := by
  simp_rw [jacobiGeneratorB_eq]
  have h (a b : ℂ) (hn : jacobiCharacteristic a b p.1 0 ≠ 0) :
      ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦
        (jacobiCharacteristic a b z.1 z.2 / jacobiCharacteristic a b z.1 0) ^ 2) p := by
    have hd : ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ jacobiCharacteristic a b z.1 0) p := by
      have h' := characteristic_contDiffAt (p := (p.1, 0)) hp a b
      exact h'.comp p
        (by fun_prop : ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ (z.1, (0 : ℂ))) p)
    have hf := (characteristic_contDiffAt hp a b).div hd hn
    exact hf.pow 2
  exact contDiffAt_const.mul (((h _ _ (evenNull₂_ne_zero hp)).add
    (h _ _ (evenNull₃_ne_zero hp))).add (h _ _ (evenNull₄_ne_zero hp)))

/-- Joint complex `C¹` regularity for the actual Jacobi function on `0 < im τ`. -/
theorem contDiffAt_zagierJacobiSix {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ zagierJacobiSix (ofComplex z.1) z.2) p := by
  have hf : ∀ᶠ z : ℂ × ℂ in 𝓝 p, 0 < z.1.im :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).mem_nhds hp
  let f : ℂ × ℂ → ℂ := fun z ↦ zagierJacobiSixNumerator (jacobiGeneratorA z.1 z.2)
    (jacobiGeneratorB z.1 z.2) (E₄ (ofComplex z.1)) (E₆ (ofComplex z.1)) / 12 ^ (5 : ℕ)
  suffices hf' : ContDiffAt ℂ 1 f p by
    apply hf'.congr_of_eventuallyEq
    filter_upwards [hf] with z hz
    simp [f, zagierJacobiSix, ofComplex_apply_of_im_pos hz]
  have hA := generatorA_contDiffAt hp
  have hB := generatorB_contDiffAt hp
  have hE (k : ℤ) (E : ModularForm 𝒮ℒ k) :
      ContDiffAt ℂ 1 (fun z : ℂ × ℂ ↦ E (ofComplex z.1)) p := by
    have h : ContDiffAt ℂ 1 (E ∘ ofComplex) p.1 := by
      apply AnalyticAt.contDiffAt
      exact (UpperHalfPlane.mdifferentiable_iff.mp E.holo').analyticAt
        (isOpen_upperHalfPlaneSet.mem_nhds hp)
    exact h.comp p contDiffAt_fst
  have h4 := hE _ E₄
  have h6 := hE _ E₆
  dsimp only [f, zagierJacobiSixNumerator]
  fun_prop

private theorem ellipticCoeffIntegrand_contDiffOn (r : ℤ) :
    ContDiffOn ℂ 1 (fun z : ℂ × ℂ ↦ ellipticCoeffIntegrand (ofComplex z.1) r z.2)
      {z | 0 < z.1.im} := by
  intro z hz
  unfold ellipticCoeffIntegrand
  exact ((by fun_prop : ContDiffAt ℂ 1 (fun w : ℂ × ℂ ↦
    exp (-(2 : ℂ) * π * I * (r : ℂ) * w.2)) z).mul
      (contDiffAt_zagierJacobiSix hz)).contDiffWithinAt

/-- The actual horizontal-period Fourier coefficient is holomorphic in `τ`. -/
theorem mdifferentiable_zagierJacobiSixEllipticCoeff (r : ℤ) :
    MDiff (fun τ : ℍ ↦ zagierJacobiSixEllipticCoeff τ r) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  let H : ℂ × ℂ → ℂ := fun w ↦ ellipticCoeffIntegrand (ofComplex w.1) r w.2
  let F : ℂ → ℝ → ℂ := fun w x ↦ H (w, (x : ℂ))
  have hF : ContDiffOn ℂ 1 H {w | 0 < w.1.im} := ellipticCoeffIntegrand_contDiffOn r
  have hO : IsOpen {w : ℂ × ℂ | 0 < w.1.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have hFd (w : ℂ × ℂ) (hw : 0 < w.1.im) : DifferentiableAt ℂ H w :=
    (hF.contDiffAt (hO.mem_nhds hw)).differentiableAt one_ne_zero
  let L : ℂ →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.id ℂ ℂ).prod 0
  let g : ℂ × ℝ → ℂ × ℂ := fun p ↦ (p.1, (p.2 : ℂ))
  have hg : Continuous g := by fun_prop
  have hfg : MapsTo g ({w : ℂ | 0 < w.im} ×ˢ Icc (0 : ℝ) 1) {w | 0 < w.1.im} :=
    fun _ h ↦ h.1
  have hfderiv (w : ℂ) (hw : 0 < w.im) (x : ℝ) :
      fderiv ℂ (fun y ↦ F y x) w =
        (fderiv ℂ H (w, (x : ℂ))).comp L := by
    have hL : HasFDerivAt (fun y : ℂ ↦ (y, (x : ℂ))) L w :=
      (hasFDerivAt_id w).prodMk (hasFDerivAt_const (𝕜 := ℂ) (x := w) (x : ℂ))
    exact ((hFd (w, (x : ℂ)) hw).hasFDerivAt.comp w hL).fderiv
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℂ)
    (μ := volume) (u := {w : ℂ | 0 < w.im})
    (isOpen_upperHalfPlaneSet.mem_nhds hz) isCompact_Icc
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)) (measure_Ioc_lt_top.ne)
    Ioc_subset_Icc_self (hF.continuousOn.comp hg.continuousOn hfg)
    (fun x _ w hw ↦ by
      have hh := hFd (w, (x : ℂ)) hw
      have he : DifferentiableAt ℂ (fun y : ℂ ↦ (y, (x : ℂ))) w := by fun_prop
      exact (hh.comp w he).differentiableWithinAt)
    (by
      refine ((?_) : ContinuousOn (fun p : ℂ × ℝ ↦
        (fderiv ℂ H (g p)).comp L) _).congr ?_
      · exact (by fun_prop : Continuous (fun f : ℂ × ℂ →L[ℂ] ℂ ↦ f.comp L)).comp_continuousOn
          ((hF.continuousOn_fderiv_of_isOpen hO (by simp)).comp hg.continuousOn hfg)
      · rintro ⟨w, x⟩ hw
        exact hfderiv w hw.1 x)
  simpa only [Function.comp_def, zagierJacobiSixEllipticCoeff, intervalIntegral.integral_of_le
    zero_le_one, F, H] using hi.differentiableAt.differentiableWithinAt

end NewmanParity
