module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ModularForms.Basic
import NewmanParity.EtaMultiplier
public import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The classical theta series and its transformation factors

For the theta multiplier we use the normalization `θ₀(z) = θ₃(2z) = ∑ q^(n²)`.
- The three even theta constants transform under `S` and `T` by permutations and phases.
- Their fourth powers give a signed permutation action factoring through reduction modulo two.
-/

public section

open Complex UpperHalfPlane ModularForm ModularGroup SlashInvariantForm
open scoped MatrixGroups ModularForm Real Manifold Modular

namespace NewmanParity

/-- The classical theta series with exponents `n²`, used for half-integral weight. -/
@[expose] noncomputable def classicalTheta (z : ℍ) : ℂ := jacobiTheta (2 * (z : ℂ))

/-- The ordinary Fourier series formula for the theta multiplier. -/
theorem classicalTheta_eq_tsum (z : ℍ) :
    classicalTheta z = ∑' n : ℤ, Function.Periodic.qParam 1 (z : ℂ) ^ (n.natAbs ^ 2) := by
  unfold classicalTheta jacobiTheta
  refine tsum_congr fun n ↦ ?_
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  have hn : (n.natAbs : ℂ) ^ 2 = (n : ℂ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
      congrArg (fun k : ℤ ↦ (k : ℂ)) (Int.natAbs_sq n)
  push_cast
  rw [hn]
  ring_nf

private noncomputable def thetaTwo (τ : ℂ) : ℂ :=
  exp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

private noncomputable def thetaFour (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

private noncomputable def thetaRoot (z : ℍ) : ℂ := (-I * (z : ℂ)) ^ (1 / 2 : ℂ)

private theorem thetaRoot_ne_zero (z : ℍ) : thetaRoot z ≠ 0 := by
  unfold thetaRoot
  exact (cpow_eq_zero_iff ..).not.mpr fun h ↦
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) z.ne_zero h.1

private theorem thetaRoot_pow_four (z : ℍ) : thetaRoot z ^ 4 = -(z : ℂ) ^ 2 := by
  unfold thetaRoot
  rw [← cpow_mul_nat,
    show (1 / 2 : ℂ) * (4 : ℕ) = (2 : ℕ) by norm_num,
    cpow_natCast, mul_pow, neg_sq, I_sq, neg_one_mul]

private theorem thetaTwo_S (z : ℍ) : thetaTwo (S • z : ℍ) = thetaRoot z * thetaFour z := by
  change thetaTwo (S • z : ℍ) = thetaRoot z * jacobiTheta₂ (1 / 2) z
  rw [jacobiTheta₂_functional_equation, thetaTwo]
  have hz : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    exact inv_neg
  rw [hz]
  change exp (π * I * (-(z : ℂ)⁻¹) / 4) *
    jacobiTheta₂ ((-(z : ℂ)⁻¹) / 2) (-(z : ℂ)⁻¹) = _
  have h₁ : (-(z : ℂ)⁻¹) / 2 = -((1 / 2 : ℂ) / z) := by ring
  have h₂ : π * I * (-(z : ℂ)⁻¹) / 4 = -π * I * (1 / 2 : ℂ) ^ 2 / z := by ring
  rw [h₁, h₂, jacobiTheta₂_neg_left]
  simp only [neg_div, one_div]
  have he : (-I * (z : ℂ)) ^ (2⁻¹ : ℂ) = thetaRoot z := by simp only [thetaRoot, one_div]
  rw [he]
  field_simp [thetaRoot_ne_zero z]

private theorem thetaFour_S (z : ℍ) : thetaFour (S • z : ℍ) = thetaRoot z * thetaTwo z := by
  have h := jacobiTheta₂_functional_equation ((z : ℂ) / 2) (z : ℂ)
  have h₁ : ((z : ℂ) / 2) / z = 1 / 2 := by field_simp [z.ne_zero]
  have h₂ : -π * I * ((z : ℂ) / 2) ^ 2 / z = -(π * I * z / 4) := by
    field_simp [z.ne_zero]
    ring
  rw [h₁, h₂, exp_neg] at h
  rw [thetaTwo, h, thetaFour]
  have hz : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    exact inv_neg
  rw [hz]
  change jacobiTheta₂ (1 / 2) (-(z : ℂ)⁻¹) = thetaRoot z *
    (exp (π * I * z / 4) * (1 / thetaRoot z * (exp (π * I * z / 4))⁻¹ *
      jacobiTheta₂ (1 / 2) (-1 / (z : ℂ))))
  simp only [neg_div, one_div]
  field_simp [thetaRoot_ne_zero z, exp_ne_zero]

/-- Translating the modular variable by one translates the elliptic variable by a half. -/
theorem jacobiTheta₂_add_one_right (u τ : ℂ) :
    jacobiTheta₂ u (τ + 1) = jacobiTheta₂ (u + 1 / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term]
  have hn : ∃ k : ℤ, n ^ 2 - n = 2 * k := by
    have he : Even (n * (n - 1)) := by
      rw [Int.even_mul]
      simp only [Int.even_iff]
      omega
    obtain ⟨k, hk⟩ := he
    exact ⟨k, by nlinarith⟩
  obtain ⟨k, hk⟩ := hn
  have hc : (n : ℂ) ^ 2 - n = 2 * (k : ℂ) := by exact_mod_cast hk
  rw [show 2 * π * I * (n : ℂ) * u + π * I * (n : ℂ) ^ 2 * (τ + 1) =
    (2 * π * I * (n : ℂ) * (u + 1 / 2) + π * I * (n : ℂ) ^ 2 * τ) +
      (k : ℂ) * (2 * π * I) by
      linear_combination (π * I) * hc,
    exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]

private theorem thetaTwo_add_one_pow_four (τ : ℂ) : thetaTwo (τ + 1) ^ 4 = -(thetaTwo τ) ^ 4 := by
  rw [thetaTwo, thetaTwo, jacobiTheta₂_add_one_right,
    show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 = π * I * τ / 4 + π * I / 4 by ring, exp_add, mul_pow,
    mul_pow, mul_pow, ← exp_natCast_mul,
    show ((4 : ℕ) : ℂ) * (π * I * τ / 4) = π * I * τ by push_cast; ring,
    ← exp_natCast_mul,
    show ((4 : ℕ) : ℂ) * (π * I / 4) = π * I by push_cast; ring,
    exp_pi_mul_I]
  ring

private noncomputable def thetaCharacteristic (x y : ZMod 2) (τ : ℂ) : ℂ :=
  if x = 0 then -(thetaTwo τ) ^ 4
  else if y = 0 then -(thetaFour τ) ^ 4 else jacobiTheta τ ^ 4

private theorem thetaFour_add_one (τ : ℂ) : thetaFour (τ + 1) = jacobiTheta τ := by
  rw [thetaFour, jacobiTheta₂_add_one_right, show (1 / 2 + 1 / 2 : ℂ) = 0 + 1 by norm_num,
    jacobiTheta₂_add_left, jacobiTheta_eq_jacobiTheta₂]

private theorem jacobiTheta_add_one (τ : ℂ) : jacobiTheta (τ + 1) = thetaFour τ := by
  rw [thetaFour, jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_add_one_right, zero_add]

private theorem zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x

private theorem thetaCharacteristic_S_aux (z : ℍ) (x y : ZMod 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    thetaCharacteristic x y (S • z : ℍ) =
      -((z : ℂ) ^ 2) * thetaCharacteristic y x z := by
  have h₃ : jacobiTheta (S • z : ℍ) = thetaRoot z * jacobiTheta z := jacobiTheta_S_smul z
  rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
    simp [thetaCharacteristic, thetaTwo_S, thetaFour_S, h₃, mul_pow, thetaRoot_pow_four,
      -sl_moeb] at *

private theorem thetaCharacteristic_T_aux (τ : ℂ) (x y : ZMod 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    thetaCharacteristic x y (τ + 1) = -thetaCharacteristic x (x + y) τ := by
  rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
    simp [thetaCharacteristic, thetaTwo_add_one_pow_four, thetaFour_add_one, jacobiTheta_add_one,
      show (1 + 1 : ZMod 2) = 0 by decide] at *

private theorem thetaCharacteristic_slash_S (x y : ZMod 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] S =
      (-1 : ℂ) • (fun z : ℍ ↦ thetaCharacteristic y x z) := by
  funext z
  rw [SL_slash_apply, thetaCharacteristic_S_aux z x y hxy, ModularGroup.denom_S]
  simp only [zpow_neg, zpow_ofNat, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  field_simp [z.ne_zero]

private theorem thetaCharacteristic_slash_T (x y : ZMod 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] T =
      (-1 : ℂ) • (fun z : ℍ ↦ thetaCharacteristic x (x + y) z) := by
  funext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hd : denom T z = 1 := by simp [ModularGroup.denom_apply]
  rw [hd]
  simpa [UpperHalfPlane.coe_vadd, add_comm (1 : ℂ)] using thetaCharacteristic_T_aux (z : ℂ) x y hxy

private def thetaSign (γ : SL(2, ℤ)) : ZMod 2 :=
  etaSignExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)

private theorem thetaSign_S (γ : SL(2, ℤ)) : thetaSign (S * γ) = thetaSign γ + 1 := by
  have h : (γ 0 0 : ZMod 2) * (γ 1 1 : ZMod 2) - (γ 0 1 : ZMod 2) * (γ 1 0 : ZMod 2) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    simpa using congrArg (Int.castRingHom (ZMod 2)) hd
  simpa [thetaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    using etaSignExponent_S _ _ _ _ h

private theorem thetaSign_T (γ : SL(2, ℤ)) : thetaSign (T * γ) = thetaSign γ + 1 := by
  have h : (γ 0 0 : ZMod 2) * (γ 1 1 : ZMod 2) - (γ 0 1 : ZMod 2) * (γ 1 0 : ZMod 2) = 1 := by
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    simpa using congrArg (Int.castRingHom (ZMod 2)) hd
  simpa [thetaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    using etaSignExponent_T _ _ _ _ h

private theorem thetaPhase_next (x : ZMod 2) :
    (-1 : ℂ) ^ (x + 1).val = (-1) * (-1 : ℂ) ^ x.val := by
  rcases zmodTwo_cases x with rfl | rfl <;>
    simp [show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by decide]

private theorem thetaCharacteristic_slash (γ : SL(2, ℤ)) (x y : ZMod 2) (hxy : x ≠ 0 ∨ y ≠ 0) :
    (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] γ =
      (-1 : ℂ) ^ (thetaSign γ).val •
        (fun z : ℍ ↦ thetaCharacteristic (x * γ 0 0 + y * γ 1 0) (x * γ 0 1 + y * γ 1 1) z) := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) generalizing x y with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one,
      show thetaSign 1 = 0 by decide]
    simp
  | hS B hb =>
    let γ : SL(2, ℤ) := B
    change ∀ x y : ZMod 2, x ≠ 0 ∨ y ≠ 0 →
      (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] γ =
        (-1 : ℂ) ^ (thetaSign γ).val •
          (fun z : ℍ ↦ thetaCharacteristic (x * γ 0 0 + y * γ 1 0) (x * γ 0 1 + y * γ 1 1) z) at hb
    change (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] (S * γ) =
      (-1 : ℂ) ^ (thetaSign (S * γ)).val •
        (fun z : ℍ ↦ thetaCharacteristic (x * (S * γ) 0 0 + y * (S * γ) 1 0)
          (x * (S * γ) 0 1 + y * (S * γ) 1 1) z)
    rw [SlashAction.slash_mul, thetaCharacteristic_slash_S x y hxy, SL_smul_slash,
      hb y x hxy.symm, smul_smul, thetaSign_S, thetaPhase_next]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  | hT B hb =>
    let γ : SL(2, ℤ) := B
    change ∀ x y : ZMod 2, x ≠ 0 ∨ y ≠ 0 →
      (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] γ =
        (-1 : ℂ) ^ (thetaSign γ).val •
          (fun z : ℍ ↦ thetaCharacteristic (x * γ 0 0 + y * γ 1 0) (x * γ 0 1 + y * γ 1 1) z) at hb
    change (fun z : ℍ ↦ thetaCharacteristic x y z) ∣[(2 : ℤ)] (T * γ) =
      (-1 : ℂ) ^ (thetaSign (T * γ)).val •
        (fun z : ℍ ↦ thetaCharacteristic (x * (T * γ) 0 0 + y * (T * γ) 1 0)
          (x * (T * γ) 0 1 + y * (T * γ) 1 1) z)
    have hxy' : x ≠ 0 ∨ x + y ≠ 0 := by
      rcases hxy with h | h
      · exact Or.inl h
      · by_cases hx : x = 0
        · simpa [hx] using h
        · exact Or.inl hx
    rw [SlashAction.slash_mul, thetaCharacteristic_slash_T x y hxy, SL_smul_slash,
      hb x (x + y) hxy', smul_smul, thetaSign_T, thetaPhase_next]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf

private theorem jacobiTheta_fourth_transform_of_residue (γ : SL(2, ℤ))
    (ha : (γ 0 0 : ZMod 2) = 1) (hb : (γ 0 1 : ZMod 2) = 0)
    (hc : (γ 1 0 : ZMod 2) = 0) (hd : (γ 1 1 : ZMod 2) = 1) (z : ℍ) :
    jacobiTheta (γ • z : ℍ) ^ 4 = denom γ z ^ (2 : ℕ) * jacobiTheta z ^ 4 := by
  have hh := congrFun (thetaCharacteristic_slash γ 1 1 (by decide)) z
  have hs : thetaSign γ = 0 := by simp [thetaSign, ha, hb, hc, hd, etaSignExponent]
  rw [SL_slash_apply, hs] at hh
  have h_eq : jacobiTheta (γ • z : ℍ) ^ 4 * (denom γ z ^ (2 : ℕ))⁻¹ =
      jacobiTheta z ^ 4 := by
    simpa [thetaCharacteristic, ha, hb, hc, hd, zpow_neg] using hh
  exact (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero γ z))).mp h_eq |>.trans
    (mul_comm _ _)

/-- The fourth power of the theta multiplier has the integral weight-two transformation law. -/
theorem classicalTheta_fourth_transform (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (z : ℍ) :
    classicalTheta (γ • z) ^ 4 = denom γ z ^ (2 : ℕ) * classicalTheta z ^ 4 := by
  have hc₄ : (4 : ℤ) ∣ γ 1 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using CongruenceSubgroup.Gamma0_mem.mp hγ
  obtain ⟨k, hk⟩ := hc₄
  have hc : (2 : ℤ) * (2 * k) = γ 1 0 := by omega
  let δ := rescaledMatrix γ 2 (2 * k) hc
  have h₂ : (2 : ZMod 2) = 0 := by decide
  have hb : (δ 0 1 : ZMod 2) = 0 := by simp [δ, rescaledMatrix, h₂]
  have hd' : (δ 1 0 : ZMod 2) = 0 := by simp [δ, rescaledMatrix, h₂]
  have hdet : (δ 0 0 : ZMod 2) * (δ 1 1 : ZMod 2) = 1 := by
    have hd : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using δ.det_coe
    have h := congrArg (fun v : ℤ ↦ (v : ZMod 2)) hd
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, hb, hd', mul_zero, sub_zero] using h
  have hdiag : ∀ a d : ZMod 2, a * d = 1 → a = 1 ∧ d = 1 := by decide
  obtain ⟨ha, hd⟩ := hdiag _ _ hdet
  have h := jacobiTheta_fourth_transform_of_residue δ ha hb hd' hd (scalePoint 2 (by decide) z)
  change jacobiTheta ((rescaledMatrix γ 2 (2 * k) hc • scalePoint 2 (by decide) z : ℍ) : ℂ) ^ 4 =
    denom (rescaledMatrix γ 2 (2 * k) hc) (scalePoint 2 (by decide) z) ^ (2 : ℕ) *
      jacobiTheta (scalePoint 2 (by decide) z : ℂ) ^ 4 at h
  rw [rescaledMatrix_smul, rescaledMatrix_denom] at h
  simpa [classicalTheta] using h

private theorem qHalf_norm (τ : ℂ) : ‖exp (π * I * τ)‖ = Real.exp (-π * τ.im) := by
  rw [norm_exp]
  congr 1
  simp [Complex.mul_im, Complex.mul_re, neg_mul]

private theorem qHalf_norm_lt_third {τ : ℂ} (hτ : 2 / 3 < τ.im) :
    Real.exp (-π * τ.im) < 1 / 3 := by
  have him : 0 < τ.im := by linarith
  have hp : 2 < π * τ.im := by nlinarith [mul_pos (sub_pos.mpr Real.pi_gt_three) him]
  have he : 3 < Real.exp (π * τ.im) :=
    (show (3 : ℝ) < π * τ.im + 1 by linarith).trans (Real.add_one_lt_exp (by linarith))
  rw [neg_mul, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) he

private theorem jacobiTheta_ne_zero_of_im {τ : ℂ} (hτ : 2 / 3 < τ.im) : jacobiTheta τ ≠ 0 := by
  intro hz
  have h := norm_jacobiTheta_sub_one_le (by linarith : 0 < τ.im)
  have he := qHalf_norm_lt_third hτ
  have hp : 0 < 1 - Real.exp (-π * τ.im) := by linarith
  rw [hz, zero_sub, norm_neg, norm_one, div_mul_eq_mul_div, le_div_iff₀ hp] at h
  linarith

private theorem thetaFour_ne_zero_of_im {τ : ℂ} (hτ : 2 / 3 < τ.im) : thetaFour τ ≠ 0 := by
  rw [← jacobiTheta_add_one]
  exact jacobiTheta_ne_zero_of_im (by simpa using hτ)

private theorem thetaTwo_ne_zero_of_im {τ : ℂ} (hτ : 2 / 3 < τ.im) : thetaTwo τ ≠ 0 := by
  let q := exp (π * I * τ)
  have hq : ‖q‖ < 1 / 3 := by simpa only [q, qHalf_norm] using qHalf_norm_lt_third hτ
  have hn : ‖q‖ < 1 := by linarith
  have hs := (hasSum_jacobiTheta₂_term (τ / 2) (by linarith : 0 < τ.im)).nat_add_neg_add_one
  have hterm (n : ℕ) :
      jacobiTheta₂_term n (τ / 2) τ + jacobiTheta₂_term (-(↑n + 1)) (τ / 2) τ =
        2 * q ^ (n * (n + 1)) := by
    dsimp only [q]
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_natCast_mul]
    push_cast
    rw [show 2 * π * I * (n : ℂ) * (τ / 2) + π * I * (n : ℂ) ^ 2 * τ =
      (n * (n + 1) : ℂ) * (π * I * τ) by ring,
      show 2 * π * I * (-(↑n + 1) : ℂ) * (τ / 2) + π * I * (-(↑n + 1) : ℂ) ^ 2 * τ =
      (n * (n + 1) : ℂ) * (π * I * τ) by ring]
    ring
  simp only [hterm] at hs
  rw [← hasSum_nat_add_iff' 1] at hs
  have hb (n : ℕ) : ‖2 * q ^ ((n + 1) * (n + 1 + 1))‖ ≤ 2 * ‖q‖ ^ (n + 1) := by
    simp only [norm_mul, Complex.norm_two, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hn.le
      (Nat.le_mul_of_pos_right _ (by omega))) (by norm_num)
  have hg := (hasSum_geometric_of_lt_one (norm_nonneg q) hn).mul_left (2 * ‖q‖)
  have hg' : HasSum (fun n : ℕ ↦ 2 * ‖q‖ ^ (n + 1))
      (2 * ‖q‖ / (1 - ‖q‖)) := by
    simpa only [pow_succ', ← mul_assoc, div_eq_mul_inv] using hg
  have hb' : Summable (fun n : ℕ ↦ ‖2 * q ^ ((n + 1) * (n + 1 + 1))‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hg'.summable
  have hle := (norm_tsum_le_tsum_norm hb').trans (hb'.tsum_mono hg'.summable hb)
  simp only [Finset.sum_range_one, zero_mul, pow_zero, mul_one] at hs
  rw [hs.tsum_eq, hg'.tsum_eq] at hle
  rw [thetaTwo]
  apply mul_ne_zero (exp_ne_zero _)
  intro hz
  rw [hz, zero_sub, norm_neg, Complex.norm_two, le_div_iff₀ (by linarith)] at hle
  linarith

private theorem thetaCharacteristic_ne_zero_of_im {z : ℍ} (hz : 2 / 3 < z.im) (x y : ZMod 2) :
    thetaCharacteristic x y z ≠ 0 := by
  unfold thetaCharacteristic
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero _ (thetaTwo_ne_zero_of_im hz))
  · exact neg_ne_zero.mpr (pow_ne_zero _ (thetaFour_ne_zero_of_im hz))
  · exact pow_ne_zero _ (jacobiTheta_ne_zero_of_im hz)

private theorem thetaCharacteristic_ne_zero (z : ℍ) (x y : ZMod 2) (hne : x ≠ 0 ∨ y ≠ 0) :
    thetaCharacteristic x y z ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_smul_mem_fd z
  have him : 2 / 3 < (γ • z).im := by
    have h := three_le_four_mul_im_sq_of_mem_fd hγ
    by_contra! hh
    have hm := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2 / 3 + (γ • z).im by positivity)
    nlinarith
  have hh := congrFun (thetaCharacteristic_slash γ⁻¹ x y hne) (γ • z)
  rw [SL_slash_apply, inv_smul_smul] at hh
  have hs : (-1 : ℂ) ^ (thetaSign γ⁻¹).val ≠ 0 := pow_ne_zero _ (by norm_num)
  intro hz
  simp only [hz, zero_mul, Pi.smul_apply, smul_eq_mul] at hh
  exact (mul_ne_zero hs (thetaCharacteristic_ne_zero_of_im him _ _)) hh.symm

/-- The ordinary Jacobi theta constant has no zero on the upper half-plane. -/
theorem jacobiTheta_ne_zero_on_halfPlane (z : ℍ) : jacobiTheta z ≠ 0 := by
  intro hz
  exact thetaCharacteristic_ne_zero z 1 1 (by decide) (by simp [thetaCharacteristic, hz])

/-- The theta constant with half-period in the modular direction has no zero. -/
theorem jacobiTheta₂_tau_half_ne_zero (z : ℍ) : jacobiTheta₂ ((z : ℂ) / 2) z ≠ 0 := by
  intro hz
  exact thetaCharacteristic_ne_zero z 0 1 (by decide) (by simp [thetaCharacteristic, thetaTwo, hz])

/-- The theta constant with half-period in the real direction has no zero. -/
theorem jacobiTheta₂_one_half_ne_zero (z : ℍ) : jacobiTheta₂ (1 / 2) z ≠ 0 := by
  intro hz
  rw [one_div] at hz
  exact thetaCharacteristic_ne_zero z 1 0 (by decide)
    (by simp [thetaCharacteristic, thetaFour, hz])

/-- The classical theta series has no zero on the upper half-plane. -/
theorem classicalTheta_ne_zero (z : ℍ) : classicalTheta z ≠ 0 :=
  jacobiTheta_ne_zero_on_halfPlane (scalePoint 2 (by decide) z)

/-- The classical theta series is holomorphic on the upper half-plane. -/
theorem classicalTheta_mdifferentiable : MDiff classicalTheta := by
  rw [mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z : ℂ ↦ jacobiTheta (2 * z))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h : 0 < ((2 : ℂ) * z).im := by
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) hz
    exact (differentiableAt_jacobiTheta h).comp z (by fun_prop)
  · simp [classicalTheta, ofComplex_apply_of_im_pos hz]

end NewmanParity
