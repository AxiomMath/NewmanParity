module

public import NewmanParity.LevelSixWeightFourEta
public import NewmanParity.LevelSixRamifiedDiagonalOrder
import all NewmanParity.LevelSixFixedMobius
import all NewmanParity.LevelSixOrbitMap
import Mathlib.Tactic.FieldSimp

/-!
# Local residues of a moving diagonal factor

The logarithmic kernel uses the derivative of the first Hauptmodul, not the
full derivative of the difference. Its residue at an actual fixed point of
ramification order `m` is `m / (1 - ρ^m)`, where `ρ` is the Möbius multiplier.
Multiplying by the nonvanishing weight-four eta quotient gives the local
weight used in the differential version of the determinant trace.
-/

public section

open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

namespace NewmanParity

/-- The logarithmic kernel in the complex chart, with the derivative taken
before evaluating the moving determinant factor. -/
noncomputable def levelSixDiagonalLogKernel (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  deriv (levelSixAnalyticJ ∘ ofComplex) w /
    (levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ (A • ofComplex w))

private theorem fixedMobiusMultiplier_pow_ne_one_of_moving {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z) {m : ℕ}
    (hm : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = m) (hmov : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ (A • w)) ≠ 0) :
    fixedMobiusMultiplier A z ^ m ≠ 1 := by
  intro h
  obtain ⟨g, B, hB, hg, hBz, hρ⟩ := exists_stabilizer_realMatrix_of_pow_eq_one z hm h
  apply hmov
  funext w
  have hh := fixedMobius_smul_eq_of_multiplier_eq hA hB z hz hBz hρ.symm w
  rw [hh, hg, levelSixAnalyticJ_invariant g.property, sub_self, Pi.zero_apply]

/-- Exact local residue of the actual level-six logarithmic kernel, including
at ramification. The theorem gives an analytic germ for the product of the
kernel and the local parameter, rather than only an order bound. -/
theorem exists_analyticAt_levelSixDiagonalLogKernel {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z) {m : ℕ} (hm₀ : 0 < m)
    (hm : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = m) (hmov : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ (A • w)) ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧
      H (z : ℂ) = (m : ℂ) / (1 - fixedMobiusMultiplier A z ^ m) ∧
      (fun w ↦ (w - (z : ℂ)) * levelSixDiagonalLogKernel A w) =ᶠ[𝓝[≠] (z : ℂ)] H := by
  let x : ℂ := z
  let J : ℂ → ℂ := levelSixAnalyticJ ∘ ofComplex
  let F : ℂ → ℂ := fun w ↦ J w - levelSixAnalyticJ z
  let G := realMobiusChart A
  let ρ := fixedMobiusMultiplier A z
  have hρ : 1 - ρ ^ m ≠ 0 := sub_ne_zero.mpr
    (Ne.symm (fixedMobiusMultiplier_pow_ne_one_of_moving hA z hz hm hmov))
  have hJ : AnalyticAt ℂ J x := analyticOnNhd_levelSixAnalyticJ x z.coe_im_pos
  have hG : AnalyticAt ℂ G x := analyticAt_realMobiusChart A z
  have hGz : G x = x := by
    dsimp only [G, x]
    rw [realMobiusChart_coe hA, hz]
  have hF : AnalyticAt ℂ F x := hJ.fun_sub analyticAt_const
  obtain ⟨U, hU, hU₀, he⟩ := (hF.analyticOrderAt_eq_natCast).mp hm
  have hv : ∀ᶠ w in 𝓝 x, DifferentiableAt ℂ U w :=
    hU.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hAU : AnalyticAt ℂ (U ∘ G) x := (show AnalyticAt ℂ U (G x) by rwa [hGz]).comp hG
  let W : ℂ → ℂ := fun w ↦ UpperHalfPlane.denom A (conj x) / UpperHalfPlane.denom A w
  have hW : AnalyticAt ℂ W x := analyticAt_const.fun_div
    ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const) (denom_ne_zero A z)
  let D : ℂ → ℂ := fun w ↦ U w - W w ^ m * U (G w)
  have hD : AnalyticAt ℂ D x := hU.fun_sub ((hW.fun_pow m).fun_mul hAU)
  have hDx : D x = (1 - ρ ^ m) * U x := by
    change U x - ρ ^ m * U (G x) = _
    rw [hGz]
    ring
  have hd : D x ≠ 0 := hDx ▸ mul_ne_zero hρ hU₀
  let N : ℂ → ℂ := fun w ↦ (m : ℂ) * U w + (w - x) * deriv U w
  have hN : AnalyticAt ℂ N x := (analyticAt_const.fun_mul hU).fun_add
    ((analyticAt_id.fun_sub analyticAt_const).fun_mul hU.deriv)
  refine ⟨fun w ↦ N w / D w, hN.fun_div hD hd, ?_, ?_⟩
  · change N x / D x = _
    rw [hDx]
    simp only [N, sub_self, zero_mul, add_zero]
    rw [mul_div_mul_right _ _ hU₀]
  have hloc : (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) -
      levelSixAnalyticJ (A • ofComplex w)) =ᶠ[𝓝 x] fun w ↦ F w - F (G w) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let y : ℍ := ⟨w, hw⟩
    change _ = J w - levelSixAnalyticJ z - (J (G w) - levelSixAnalyticJ z)
    dsimp only [G]
    rw [show w = (y : ℂ) from rfl, realMobiusChart_coe hA]
    simp only [J, Function.comp_apply, ofComplex_apply]
    ring
  have hG' : Tendsto G (𝓝 x) (𝓝 x) := by
    simpa only [hGz] using hG.continuousAt.tendsto
  have hden : ∀ᶠ w in 𝓝 x,
      levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ (A • ofComplex w) =
        (w - x) ^ m * D w := by
    have hE : F =ᶠ[𝓝 x] fun w ↦ (w - x) ^ m • U w := he
    have hcomp := hE.comp_tendsto hG'
    filter_upwards [hloc, he, hcomp, realMobiusChart_sub_fixed hA z hz]
      with w hw hw₁ hw₂ hw₃
    change F (G w) = (G w - x) ^ m • U (G w) at hw₂
    change G w - x = (w - x) * W w at hw₃
    rw [hw, hw₁, hw₂, hw₃, mul_pow]
    simp only [D, smul_eq_mul]
    ring
  have hde : ∀ᶠ w in 𝓝 x, (w - x) * deriv J w = (w - x) ^ m * N w := by
    have hj : J =ᶠ[𝓝 x] fun w ↦ (w - x) ^ m * U w + levelSixAnalyticJ z := by
      filter_upwards [he] with w hw
      change J w - levelSixAnalyticJ z = (w - x) ^ m • U w at hw
      simp only [smul_eq_mul] at hw
      exact sub_eq_iff_eq_add.mp hw
    filter_upwards [hj.deriv, hv] with w hw hu
    have hpow := (((hasDerivAt_id w).sub_const x).pow m)
    have hder := ((hpow.mul hu.hasDerivAt).add_const (levelSixAnalyticJ z)).deriv
    change deriv (fun w ↦ (w - x) ^ m * U w + levelSixAnalyticJ z) w =
      (m : ℂ) * (w - x) ^ (m - 1) * 1 * U w + (w - x) ^ m * deriv U w at hder
    rw [hw, hder]
    simp only [mul_one, N]
    rw [show (w - x) ^ m = (w - x) ^ (m - 1) * (w - x) by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m from hm₀)]]
    ring
  filter_upwards [hden.filter_mono nhdsWithin_le_nhds, hde.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with w hw hder hneq
  have hwx : w - x ≠ 0 := sub_ne_zero.mpr hneq
  change (w - x) * (_ / _) = N w / D w
  rw [← mul_div_assoc, hw, hder, mul_div_mul_left _ _ (pow_ne_zero _ hwx)]

/-- The differential kernel with the weight-four eta factor. The scalar
`n det(A)²` keeps the determinant-`n` normalization when `A` is a raw
Atkin–Lehner twist, whose own determinant can be greater than `n`. -/
noncomputable def levelSixDiagonalWeightFourKernel (n : ℕ) (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  ((n : ℂ) * (A.det.val : ℂ) ^ 2 *
    levelSixWeightFourEta (ofComplex (realMobiusChart A w)) /
      (UpperHalfPlane.denom A w ^ 4 * levelSixWeightFourEta (ofComplex w))) *
    levelSixDiagonalLogKernel A w

/-- The exact residue in the weighted differential at an actual fixed point
of a moving factor, valid at ramification as well as at ordinary points. -/
theorem exists_analyticAt_levelSixDiagonalWeightFourKernel (n : ℕ) {A : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (z : ℍ) (hz : A • z = z) {m : ℕ} (hm₀ : 0 < m)
    (hm : analyticOrderAt (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z)
      (z : ℂ) = m) (hmov : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ (A • w)) ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧
      H (z : ℂ) = ((n : ℂ) * (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4) *
        ((m : ℂ) / (1 - fixedMobiusMultiplier A z ^ m)) ∧
      (fun w ↦ (w - (z : ℂ)) * levelSixDiagonalWeightFourKernel n A w) =ᶠ[𝓝[≠] (z : ℂ)] H := by
  obtain ⟨F, hF, hFz, hloc⟩ := exists_analyticAt_levelSixDiagonalLogKernel hA z hz hm₀ hm hmov
  let x : ℂ := z
  let E : ℂ → ℂ := levelSixWeightFourEta ∘ ofComplex
  let G := realMobiusChart A
  have hE : AnalyticAt ℂ E x :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixWeightFourEta).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos)
  have hGz : G x = x := by
    dsimp only [G, x]
    rw [realMobiusChart_coe hA, hz]
  have hEG : AnalyticAt ℂ (E ∘ G) x :=
    (show AnalyticAt ℂ E (G x) by rwa [hGz]).comp (analyticAt_realMobiusChart A z)
  have hden : AnalyticAt ℂ (UpperHalfPlane.denom A) x :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have hE₀ : E x ≠ 0 := by
    simpa only [E, Function.comp_apply, x, ofComplex_apply] using levelSixWeightFourEta_ne_zero z
  let C (w : ℂ) := ((n : ℂ) * (A.det.val : ℂ) ^ 2 * E (G w)) /
    (UpperHalfPlane.denom A w ^ 4 * E w)
  have hC : AnalyticAt ℂ C x := (analyticAt_const.fun_mul hEG).fun_div
    ((hden.fun_pow 4).fun_mul hE) (mul_ne_zero (pow_ne_zero _ (denom_ne_zero A z)) hE₀)
  refine ⟨fun w ↦ C w * F w, hC.fun_mul hF, ?_, ?_⟩
  · change C x * F x = _
    unfold C
    rw [hGz, hFz, mul_div_mul_right _ _ hE₀]
  · filter_upwards [hloc] with w hw
    change (w - x) * (C w * levelSixDiagonalLogKernel A w) = C w * F w
    rw [← hw]
    ring

end NewmanParity
