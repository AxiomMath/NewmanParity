module

public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Removing logarithmic poles with a vanishing holomorphic factor

An analytic factor which vanishes at every zero of the argument of a
logarithmic derivative cancels its simple poles. The result is the normal
form of the pointwise product, not its totalized value at a zero.
-/

public section

namespace NewmanParity

open Filter Set
open scoped Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- The normal-form continuation of an analytic factor times a logarithmic derivative. -/
noncomputable def regularizedLogDerivative (U : Set 𝕜) (A f : 𝕜 → 𝕜) : 𝕜 → 𝕜 :=
  toMeromorphicNFOn (fun z ↦ A z * logDeriv f z) U

/-- A vanishing factor removes each logarithmic pole. -/
theorem analyticOnNhd_regularizedLogDerivative {U : Set 𝕜} {A f : 𝕜 → 𝕜}
    (hA : AnalyticOnNhd 𝕜 A U) (hf : AnalyticOnNhd 𝕜 f U)
    (hvanish : ∀ z ∈ U, f z = 0 → A z = 0) :
    AnalyticOnNhd 𝕜 (regularizedLogDerivative U A f) U := by
  classical
  intro z hz
  let g := fun w ↦ A w * logDeriv f w
  have hlog : MeromorphicAt (logDeriv f) z := (hf z hz).meromorphicAt.logDeriv
  have hg : MeromorphicOn g U := fun w hw ↦
    (hA w hw).meromorphicAt.fun_mul (hf w hw).meromorphicAt.logDeriv
  change AnalyticAt 𝕜 (toMeromorphicNFOn g U) z
  rw [analyticAt_congr (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hg hz),
    ← (hg z hz).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt]
  change 0 ≤ meromorphicOrderAt (A * logDeriv f) z
  rw [meromorphicOrderAt_mul (hA z hz).meromorphicAt hlog]
  by_cases hh : meromorphicOrderAt f z = 0
  · exact add_nonneg (hA z hz).meromorphicOrderAt_nonneg
      (meromorphicOrderAt_logDeriv_nonneg (hf z hz).meromorphicAt hh)
  by_cases ht : meromorphicOrderAt f z = ⊤
  · have he := logDeriv_congr_nhdsNE (meromorphicOrderAt_eq_top_iff.mp ht)
    have h₀ : logDeriv (fun _ : 𝕜 ↦ (0 : 𝕜)) = 0 := by ext w; simp [logDeriv]
    rw [meromorphicOrderAt_congr he, h₀]
    change 0 ≤ meromorphicOrderAt A z + meromorphicOrderAt (fun _ ↦ (0 : 𝕜)) z
    rw [meromorphicOrderAt_const]
    simp
  rw [meromorphicOrderAt_logDeriv_eq_neg_one hh ht]
  have hzero : A z = 0 := hvanish z hz <| by
    by_contra h
    exact hh ((hf z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h)
  have hpos : 0 < meromorphicOrderAt A z := lt_of_le_of_ne
    (hA z hz).meromorphicOrderAt_nonneg (fun h ↦
      ((hA z hz).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h.symm) hzero)
  by_cases htA : meromorphicOrderAt A z = ⊤
  · simp [htA]
  · lift meromorphicOrderAt A z to ℤ using htA with n hn
    have hpos' : 0 < n := by exact_mod_cast hpos
    change ((0 : ℤ) : WithTop ℤ) ≤ (n : WithTop ℤ) + ((-1 : ℤ) : WithTop ℤ)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    omega

omit [CharZero 𝕜] in
/-- Away from a zero of the denominator the regularization makes no change. -/
theorem regularizedLogDerivative_eq {U : Set 𝕜} {A f : 𝕜 → 𝕜}
    (hA : AnalyticOnNhd 𝕜 A U) (hf : AnalyticOnNhd 𝕜 f U) {z : 𝕜} (hz : z ∈ U)
    (h : f z ≠ 0) : regularizedLogDerivative U A f z = A z * logDeriv f z := by
  let g := fun w ↦ A w * logDeriv f w
  have hg : MeromorphicOn g U := fun w hw ↦
    (hA w hw).meromorphicAt.fun_mul (hf w hw).meromorphicAt.logDeriv
  have hgz : AnalyticAt 𝕜 g z := (hA z hz).mul ((hf z hz).deriv.div (hf z hz) h)
  change toMeromorphicNFOn g U z = g z
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hg hz, toMeromorphicNFAt_eq_self.mpr
    hgz.meromorphicNFAt]

end NewmanParity
