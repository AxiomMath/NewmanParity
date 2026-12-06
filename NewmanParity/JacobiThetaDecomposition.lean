module

public import NewmanParity.JacobiEllipticCoefficients
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Analytic theta decomposition of the index-six function

The elliptic Fourier series converges at every elliptic argument. Its Gaussian
convergence follows from the exact translation law and the finite set of
normalized components. Regrouping this genuine Fourier series gives twelve
standard unary theta functions.
-/

public section

open Complex UpperHalfPlane Topology ModularGroup
open scoped Real BigOperators

namespace NewmanParity

private def finTwelveTimesIntEquiv : Fin 12 × ℤ ≃ ℤ where
  toFun rk := (rk.1.val : ℤ) + 12 * rk.2
  invFun n := (⟨(n % 12).toNat, by omega⟩, n / 12)
  left_inv := by
    rintro ⟨⟨r, hr⟩, k⟩
    apply Prod.ext
    · apply Fin.ext
      dsimp
      omega
    · dsimp
      omega
  right_inv := by
    intro n
    dsimp
    omega

private theorem thetaComponent_bound (τ : ℍ) :
    ∃ B : ℝ, ∀ r : ℤ, ‖zagierJacobiSixThetaComponent τ r‖ ≤ B := by
  classical
  let B := ∑ i : Fin 12, ‖zagierJacobiSixThetaComponent τ (i.val : ℤ)‖
  refine ⟨B, ?_⟩
  intro r
  let rk := finTwelveTimesIntEquiv.symm r
  have hr : r = (rk.1.val : ℤ) + 12 * rk.2 := (finTwelveTimesIntEquiv.apply_symm_apply r).symm
  rw [hr, zagierJacobiSixThetaComponent_shift]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (zagierJacobiSixThetaComponent τ i.val))
    (Finset.mem_univ rk.1)

private theorem ellipticCoeff_eq_component_mul (τ : ℍ) (r : ℤ) :
    zagierJacobiSixEllipticCoeff τ r =
      zagierJacobiSixThetaComponent τ r * exp (2 * π * I * (r : ℂ) ^ 2 * τ / 24) := by
  rw [zagierJacobiSixThetaComponent, mul_right_comm, ← exp_add]
  rw [show -(2 : ℂ) * π * I * (r : ℂ) ^ 2 * τ / 24 +
    2 * π * I * (r : ℂ) ^ 2 * τ / 24 = 0 by ring, exp_zero, one_mul]

private theorem ellipticFourierFamily_as_theta (τ : ℍ) (u : ℂ) (r : ℤ) :
    zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * u) =
      zagierJacobiSixThetaComponent τ r * jacobiTheta₂_term r u ((τ : ℂ) / 12) := by
  rw [ellipticCoeff_eq_component_mul, mul_assoc, ← exp_add, jacobiTheta₂_term]
  congr 2
  ring

private theorem summable_norm_ellipticFourierFamily (τ : ℍ) (u : ℂ) :
    Summable (fun r : ℤ ↦
      ‖zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * u)‖) := by
  obtain ⟨B, hB⟩ := thetaComponent_bound τ
  let σ : ℂ := (τ : ℂ) / 12
  have hσ : 0 < σ.im := by
    dsimp only [σ]
    rw [div_ofNat_im]
    exact div_pos τ.coe_im_pos (by norm_num)
  have hb := (summable_pow_mul_jacobiTheta₂_term_bound |u.im| hσ 0).mul_left B
  simp only [pow_zero, one_mul] at hb
  refine hb.of_nonneg_of_le (fun r ↦ norm_nonneg _) (fun r ↦ ?_)
  rw [ellipticFourierFamily_as_theta, norm_mul]
  exact mul_le_mul (hB r) (norm_jacobiTheta₂_term_le hσ le_rfl le_rfl r)
    (norm_nonneg _) ((norm_nonneg _).trans (hB r))

private theorem zagierJacobiSix_real_periodic (τ : ℍ) (u : ℂ) :
    Function.Periodic (fun x : ℝ ↦ zagierJacobiSix τ ((x : ℂ) + u)) 1 := by
  intro x
  dsimp only
  rw [ofReal_add, ofReal_one, add_right_comm, zagierJacobiSix_periodic_elliptic τ]

private noncomputable def zagierJacobiSixCircle (τ : ℍ) (u : ℂ) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := (zagierJacobiSix_real_periodic τ u).lift
  continuous_toFun := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    change Continuous (fun x : ℝ ↦ (zagierJacobiSix_real_periodic τ u).lift ↑x)
    simp_rw [Function.Periodic.lift_coe]
    exact (differentiable_zagierJacobiSix_elliptic τ).continuous.comp (by fun_prop)

private theorem zagierJacobiSixCircle_apply (τ : ℍ) (u : ℂ) (x : ℝ) :
    zagierJacobiSixCircle τ u (x : AddCircle (1 : ℝ)) = zagierJacobiSix τ ((x : ℂ) + u) :=
  Function.Periodic.lift_coe (zagierJacobiSix_real_periodic τ u) x

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem zagierJacobiSixCircle_fourierCoeff (τ : ℍ) (u : ℂ) (r : ℤ) :
    AddCircle.fourierCoeff (zagierJacobiSixCircle τ u) r =
      zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * u) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul]
  simp_rw [AddCircle.fourier_coe_apply, zagierJacobiSixCircle_apply, ofReal_one, div_one,
    smul_eq_mul, Int.cast_neg, mul_neg, neg_mul]
  simpa only [neg_mul] using zagierJacobiSixEllipticCoeff_translate τ r u

/-- The elliptic Fourier series sums to the Jacobi function at every complex
elliptic argument, not just on the real period interval. -/
theorem hasSum_zagierJacobiSix_elliptic (τ : ℍ) (u : ℂ) :
    HasSum (fun r : ℤ ↦
      zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * u))
      (zagierJacobiSix τ u) := by
  have hs : Summable (AddCircle.fourierCoeff (zagierJacobiSixCircle τ u)) := by
    rw [funext (zagierJacobiSixCircle_fourierCoeff τ u)]
    exact (summable_norm_ellipticFourierFamily τ u).of_norm
  have h := AddCircle.hasSum_fourier_series_apply_of_summable hs (0 : AddCircle (1 : ℝ))
  have h0 := zagierJacobiSixCircle_apply τ u 0
  rw [ofReal_zero, zero_add] at h0
  change zagierJacobiSixCircle τ u (0 : AddCircle (1 : ℝ)) = _ at h0
  simpa only [h0, AddCircle.fourier_eval_zero,
    smul_eq_mul, mul_one, zagierJacobiSixCircle_fourierCoeff] using h

/-- The actual index-six theta series in the elliptic residue `r`, with
exponents `(r+12k)²/24` and elliptic frequencies `r+12k`. -/
@[expose] noncomputable def jacobiThetaSix (τ : ℍ) (u : ℂ) (r : Fin 12) : ℂ :=
  ∑' k : ℤ, jacobiTheta₂_term ((r.val : ℤ) + 12 * k) u ((τ : ℂ) / 12)

/-- Analytic theta decomposition of the explicit weight-two index-six
Jacobi function. The twelve coefficients are the normalized period integrals. -/
theorem zagierJacobiSix_theta_decomposition (τ : ℍ) (u : ℂ) :
    zagierJacobiSix τ u = ∑ r : Fin 12,
      zagierJacobiSixThetaComponent τ (r.val : ℤ) * jacobiThetaSix τ u r := by
  let F : ℤ → ℂ := fun r ↦ zagierJacobiSixEllipticCoeff τ r * exp (2 * π * I * (r : ℂ) * u)
  have h : HasSum F (zagierJacobiSix τ u) := hasSum_zagierJacobiSix_elliptic τ u
  have hs : Summable (F ∘ finTwelveTimesIntEquiv) :=
    finTwelveTimesIntEquiv.summable_iff.mpr h.summable
  rw [← h.tsum_eq, ← finTwelveTimesIntEquiv.tsum_eq]
  change (∑' (p : Fin 12 × ℤ), (F ∘ finTwelveTimesIntEquiv) p) = _
  rw [hs.tsum_prod, tsum_fintype]
  congr 1
  funext r
  change (∑' k : ℤ, F ((r.val : ℤ) + 12 * k)) = _
  simp only [F, ellipticFourierFamily_as_theta, zagierJacobiSixThetaComponent_shift,
    jacobiThetaSix, tsum_mul_left]

private theorem jacobiThetaSix_eq_characteristic (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiThetaSix τ u r =
      jacobiCharacteristic ((r.val : ℂ) / 12) 0 (12 * (τ : ℂ)) (12 * u) := by
  rw [jacobiThetaSix, jacobiCharacteristic, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, ← exp_add]
  push_cast
  congr 1
  ring

private theorem shifted_unary_split (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiCharacteristic 0 (-(r.val : ℂ) / 12) ((τ : ℂ) / 12) u =
      ∑ s : Fin 12, exp (-(2 : ℂ) * π * I * r.val * s.val / 12) * jacobiThetaSix τ u s := by
  rw [jacobiCharacteristic]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, add_zero,
    exp_zero, one_mul]
  let σ : ℂ := (τ : ℂ) / 12
  let w : ℂ := u + (-(r.val : ℂ) / 12)
  have hσ : 0 < σ.im := by
    dsimp only [σ]
    rw [div_ofNat_im]
    exact div_pos τ.coe_im_pos (by norm_num)
  let F : ℤ → ℂ := fun k ↦ jacobiTheta₂_term k w σ
  have hs : Summable (F ∘ finTwelveTimesIntEquiv) :=
    finTwelveTimesIntEquiv.summable_iff.mpr ((summable_jacobiTheta₂_term_iff _ _).mpr hσ)
  change (∑' k : ℤ, F k) = _
  rw [← finTwelveTimesIntEquiv.tsum_eq]
  change (∑' p : Fin 12 × ℤ, (F ∘ finTwelveTimesIntEquiv) p) = _
  rw [hs.tsum_prod, tsum_fintype]
  congr 1
  funext s
  change (∑' k : ℤ, F ((s.val : ℤ) + 12 * k)) = _
  rw [jacobiThetaSix, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [F, w, σ, jacobiTheta₂_term, ← exp_add]
  have hE : 2 * π * I * (((s.val : ℤ) + 12 * k : ℤ) : ℂ) * (u + -(r.val : ℂ) / 12) +
      π * I * (((s.val : ℤ) + 12 * k : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 12) =
      (-(2 : ℂ) * π * I * r.val * s.val / 12 +
        (2 * π * I * (((s.val : ℤ) + 12 * k : ℤ) : ℂ) * u +
          π * I * (((s.val : ℤ) + 12 * k : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 12))) +
        ((-(r.val : ℤ) * k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [hE, exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

/-- The unary theta functions transform under `S` by the finite Fourier matrix
on residues modulo twelve, with the characteristic Poisson factor. -/
theorem jacobiThetaSix_inversion (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiThetaSix (S • τ) (u / (τ : ℂ)) r =
      (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ) * exp (12 * π * I * u ^ 2 / (τ : ℂ)) *
        ∑ s : Fin 12, exp (-(2 : ℂ) * π * I * r.val * s.val / 12) * jacobiThetaSix τ u s := by
  let σ : ℍ := ⟨(τ : ℂ) / 12, by
    rw [div_ofNat_im]
    exact div_pos τ.coe_im_pos (by norm_num)⟩
  have hσ : (σ : ℂ) = (τ : ℂ) / 12 := rfl
  have h := jacobiCharacteristic_inversion σ ((r.val : ℂ) / 12) 0 u
  simp only [hσ, mul_zero, exp_zero, mul_one, neg_div] at h
  rw [jacobiThetaSix_eq_characteristic, modular_S_smul, ← shifted_unary_split]
  convert h using 3 <;> field_simp [τ.ne_zero]

/-- Translation by `T` contributes the phase of the discriminant form
`r ↦ r²/24`. -/
theorem jacobiThetaSix_translate (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiThetaSix (T • τ) u r =
      exp (2 * π * I * (r.val : ℂ) ^ 2 / 24) * jacobiThetaSix τ u r := by
  rw [jacobiThetaSix, jacobiThetaSix, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term, modular_T_smul, coe_vadd, ofReal_one, ← exp_add]
  have hE :
      2 * π * I * (((r.val : ℤ) + 12 * k : ℤ) : ℂ) * u +
        π * I * (((r.val : ℤ) + 12 * k : ℤ) : ℂ) ^ 2 * ((1 + (τ : ℂ)) / 12) =
      (2 * π * I * (r.val : ℂ) ^ 2 / 24 +
        (2 * π * I * (((r.val : ℤ) + 12 * k : ℤ) : ℂ) * u +
          π * I * (((r.val : ℤ) + 12 * k : ℤ) : ℂ) ^ 2 * ((τ : ℂ) / 12))) +
        (((r.val : ℤ) * k + 6 * k ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [hE, exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

/-- A linear combination of theta functions has an actual elliptic series;
each integer frequency belongs to just one residue. -/
private theorem hasSum_jacobiThetaSix_linearCombination (τ : ℍ) (u : ℂ) (a : Fin 12 → ℂ) :
    HasSum (fun n : ℤ ↦ a (finTwelveTimesIntEquiv.symm n).1 *
      jacobiTheta₂_term n u ((τ : ℂ) / 12)) (∑ r : Fin 12, a r * jacobiThetaSix τ u r) := by
  classical
  let σ : ℂ := (τ : ℂ) / 12
  have hσ : 0 < σ.im := by
    dsimp only [σ]
    rw [div_ofNat_im]
    exact div_pos τ.coe_im_pos (by norm_num)
  let B : ℝ := ∑ r : Fin 12, ‖a r‖
  have hB (r : Fin 12) : ‖a r‖ ≤ B :=
    Finset.single_le_sum (fun i _ ↦ norm_nonneg (a i)) (Finset.mem_univ r)
  let F : ℤ → ℂ := fun n ↦ a (finTwelveTimesIntEquiv.symm n).1 * jacobiTheta₂_term n u σ
  have hF : Summable F := by
    refine (((summable_jacobiTheta₂_term_iff u σ).mpr hσ).norm.mul_left B).of_norm_bounded ?_
    intro n
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hs : Summable (F ∘ finTwelveTimesIntEquiv) := finTwelveTimesIntEquiv.summable_iff.mpr hF
  convert hF.hasSum using 1
  symm
  rw [← finTwelveTimesIntEquiv.tsum_eq]
  change (∑' p : Fin 12 × ℤ, (F ∘ finTwelveTimesIntEquiv) p) = _
  rw [hs.tsum_prod, tsum_fintype]
  congr 1
  funext r
  simp only [Function.comp_apply, F, Equiv.symm_apply_apply]
  change (∑' k : ℤ, a r * jacobiTheta₂_term ((r.val : ℤ) + 12 * k) u σ) = _
  rw [tsum_mul_left, jacobiThetaSix]

/-- Uniqueness of the unary theta coefficients, from their disjoint
frequency supports and uniqueness of Fourier coefficients on the circle. -/
theorem jacobiThetaSix_linearIndependent (τ : ℍ) (a : Fin 12 → ℂ)
    (h : ∀ u : ℂ, ∑ r : Fin 12, a r * jacobiThetaSix τ u r = 0) : a = 0 := by
  let c : ℤ → ℂ := fun n ↦ a (finTwelveTimesIntEquiv.symm n).1 *
    exp (π * I * (n : ℂ) ^ 2 * ((τ : ℂ) / 12))
  have hc (x : AddCircle (1 : ℝ)) :
      HasSum (fun n : ℤ ↦ AddCircle.fourier n x • c n) (0 : ℂ) := by
    induction x using Quotient.inductionOn with
    | h x =>
      have hy := hasSum_jacobiThetaSix_linearCombination τ x a
      rw [h] at hy
      convert hy using 1
      funext n
      change AddCircle.fourier n (x : AddCircle (1 : ℝ)) • c n = _
      rw [AddCircle.fourier_coe_apply, ofReal_one, div_one, smul_eq_mul]
      simp only [c, jacobiTheta₂_term, exp_add]
      ac_rfl
  have hc0 := AddCircle.fourierCoeff_eq_of_hasSum
    (f := fun _ : AddCircle (1 : ℝ) ↦ (0 : ℂ)) hc
  have hz (n : ℤ) : c n = 0 := by
    rw [← hc0, AddCircle.fourierCoeff_const]
    simp
  funext r
  have hr := hz (finTwelveTimesIntEquiv (r, 0))
  dsimp only [c] at hr
  rw [Equiv.symm_apply_apply, mul_eq_zero] at hr
  exact hr.resolve_right (exp_ne_zero _)

/-- The normalized theta components have the inverse translation phase. -/
theorem zagierJacobiSixThetaComponent_translate (τ : ℍ) (r : Fin 12) :
    zagierJacobiSixThetaComponent (T • τ) (r.val : ℤ) =
      exp (-(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24) *
        zagierJacobiSixThetaComponent τ (r.val : ℤ) := by
  let E : ℂ := 2 * π * I * (r.val : ℂ) ^ 2 / 24
  let b (s : Fin 12) : ℂ := zagierJacobiSixThetaComponent (T • τ) (s.val : ℤ) *
    exp (2 * π * I * (s.val : ℂ) ^ 2 / 24) - zagierJacobiSixThetaComponent τ (s.val : ℤ)
  have hb (u : ℂ) : ∑ s, b s * jacobiThetaSix τ u s = 0 := by
    have hu := zagierJacobiSix_translate τ u
    rw [zagierJacobiSix_theta_decomposition (T • τ), zagierJacobiSix_theta_decomposition τ] at hu
    simp_rw [jacobiThetaSix_translate, ← mul_assoc] at hu
    simpa only [b, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hu
  have hr : b r = 0 := congrFun (jacobiThetaSix_linearIndependent τ b hb) r
  change zagierJacobiSixThetaComponent (T • τ) (r.val : ℤ) * exp E -
    zagierJacobiSixThetaComponent τ (r.val : ℤ) = 0 at hr
  rw [show -(2 : ℂ) * π * I * (r.val : ℂ) ^ 2 / 24 = -E by dsimp only [E]; ring]
  rw [← sub_eq_zero.mp hr, mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- The exact inversion relation of the normalized components, in finite
Fourier transform form. No normalization of a scalar-valued sum is used. -/
theorem zagierJacobiSixThetaComponent_inversion_relation (τ : ℍ) (s : Fin 12) :
    (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ) *
      (∑ r : Fin 12, zagierJacobiSixThetaComponent (S • τ) (r.val : ℤ) *
        exp (-(2 : ℂ) * π * I * r.val * s.val / 12)) =
    (τ : ℂ) ^ 2 * zagierJacobiSixThetaComponent τ (s.val : ℤ) := by
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  let b (s : Fin 12) : ℂ := P *
    (∑ r : Fin 12, zagierJacobiSixThetaComponent (S • τ) (r.val : ℤ) *
      exp (-(2 : ℂ) * π * I * r.val * s.val / 12)) -
    (τ : ℂ) ^ 2 * zagierJacobiSixThetaComponent τ (s.val : ℤ)
  have hb (u : ℂ) : ∑ s, b s * jacobiThetaSix τ u s = 0 := by
    let e : ℂ := exp (12 * π * I * u ^ 2 / (τ : ℂ))
    have he : e ≠ 0 := exp_ne_zero _
    have hu := zagierJacobiSix_transform S τ u
    rw [denom_S] at hu
    have hS : (S 1 0 : ℂ) = 1 := by simp [S]
    rw [hS, mul_one, zagierJacobiSix_theta_decomposition (S • τ),
      zagierJacobiSix_theta_decomposition τ] at hu
    simp_rw [jacobiThetaSix_inversion] at hu
    change (∑ r : Fin 12, zagierJacobiSixThetaComponent (S • τ) (r.val : ℤ) *
      (P * e * ∑ s : Fin 12, exp (-(2 : ℂ) * π * I * r.val * s.val / 12) *
        jacobiThetaSix τ u s)) =
      (τ : ℂ) ^ 2 * e * ∑ s : Fin 12, zagierJacobiSixThetaComponent τ (s.val : ℤ) *
        jacobiThetaSix τ u s at hu
    simp only [b, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    apply mul_left_cancel₀ he
    simp only [Finset.mul_sum, Finset.sum_mul] at hu ⊢
    rw [Finset.sum_comm]
    convert hu using 1
    · exact Finset.sum_congr rfl (fun r _ ↦ Finset.sum_congr rfl (fun s _ ↦ by ring))
    · exact Finset.sum_congr rfl (fun s _ ↦ by ring)
  exact sub_eq_zero.mp (congrFun (jacobiThetaSix_linearIndependent τ b hb) s)

end NewmanParity
