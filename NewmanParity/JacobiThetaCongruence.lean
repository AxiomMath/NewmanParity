module

public import NewmanParity.JacobiThetaTransport
public import NewmanParity.JacobiThetaElliptic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The unary theta action for integral congruence matrices. -/

public section

open Complex UpperHalfPlane ModularGroup
open scoped MatrixGroups Real BigOperators

namespace NewmanParity

private theorem jacobi_modular_num (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) * jacobiDenom γ τ = (γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * τ + (γ 0 1 : ℂ)) / jacobiDenom γ τ * jacobiDenom γ τ = _
  exact div_mul_cancel₀ _ (jacobiDenom_ne_zero _ _)

private theorem jacobi_modular_c_mul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ 1 0 : ℂ) * ((γ • τ : ℍ) : ℂ) + (jacobiDenom γ τ)⁻¹ = (γ 0 0 : ℂ) := by
  apply mul_right_cancel₀ (jacobiDenom_ne_zero γ τ)
  rw [add_mul, mul_assoc, jacobi_modular_num, inv_mul_cancel₀ (jacobiDenom_ne_zero _ _)]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hd : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast hdet
  unfold jacobiDenom
  linear_combination -hd

private theorem residue_phase_ne_one {s : Fin 12} (hs : s ≠ 0) :
    exp (2 * π * I * (s.val : ℂ) / 12) ≠ 1 := by
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have hK : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hm : ((s.val : ℂ) / 12) * (2 * π * I) = (k : ℂ) * (2 * π * I) := by
    rw [← hk]
    ring
  have hkℂ : (s.val : ℂ) = (k : ℂ) * 12 :=
    (div_eq_iff (by norm_num)).mp (mul_right_cancel₀ hK hm)
  have hkℤ : (s.val : ℤ) = k * 12 := by exact_mod_cast hkℂ
  exact hs (Fin.ext (by omega))

/-- The common multiplier is read from the actual zero theta constant. -/
@[expose] noncomputable def jacobiThetaSixMultiplier (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  classicalTheta (scalePoint 6 (by decide) (γ • τ)) / classicalTheta (scalePoint 6 (by decide) τ)

theorem jacobiThetaSixMultiplier_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    jacobiThetaSixMultiplier γ τ ≠ 0 :=
  div_ne_zero (classicalTheta_ne_zero _) (classicalTheta_ne_zero _)

/-- When `24 ∣ c`, the zero unary theta sum is carried into its own line. -/
theorem jacobiThetaSix_zero_transform (γ : SL(2, ℤ)) (τ : ℍ) (u : ℂ)
    (hc : (24 : ℤ) ∣ γ 1 0) :
    jacobiThetaSixAt (γ • τ) (u / jacobiDenom γ τ) 0 =
      exp (12 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ τ)) *
        (jacobiThetaSixMultiplier γ τ * jacobiThetaSixAt τ u 0) := by
  obtain ⟨A, hA⟩ := jacobiThetaSix_span_transform γ τ
  obtain ⟨k, hk⟩ := hc
  let J := jacobiDenom γ τ
  let w : ℍ := γ • τ
  let a : ℂ := (γ 0 0 : ℂ)
  let c : ℂ := (γ 1 0 : ℂ)
  let l : ℤ := -2 * k
  let G (v : ℂ) := 12 * (π * I * c * v ^ 2 / J)
  have hkℂ : c = 24 * (k : ℂ) := by dsimp only [c]; exact_mod_cast hk
  have hl : (l : ℂ) = -c / 12 := by
    simp only [l, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, hkℂ]
    ring
  have hdet : c * (w : ℂ) + J⁻¹ = a := jacobi_modular_c_mul γ τ
  have htranslate (v : ℂ) :
      (v + 1 / 12) / J = v / J + (l : ℂ) * (w : ℂ) + a / 12 := by
    rw [hl]
    linear_combination hdet / 12
  have hE (v : ℂ) : -(12 : ℂ) * π * I * ((l : ℂ) ^ 2 * w + 2 * (l : ℂ) * (v / J)) + G v =
      G (v + 1 / 12) + ((-(γ 0 0) * k : ℤ) : ℂ) * (2 * π * I) := by
    rw [hl]
    dsimp only [G]
    push_cast
    have hc' : (γ 0 0 : ℂ) = a := rfl
    rw [hc']
    linear_combination -(π * I * c / 12) * hdet - (π * I * a / 12) * hkℂ
  have hphase (v : ℂ) :
      exp (-(12 : ℂ) * π * I * ((l : ℂ) ^ 2 * w + 2 * (l : ℂ) * (v / J))) * exp (G v) =
        exp (G (v + 1 / 12)) := by
    rw [← exp_add, hE, exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one]
  let L (v : ℂ) := ∑ s : Fin 12, A 0 s * jacobiThetaSix τ v s
  have hL (v : ℂ) : jacobiThetaSixAt w (v / J) 0 = exp (G v) * L v := by
    exact hA v 0
  have hperiod (v : ℂ) : L (v + 1 / 12) = L v := by
    apply mul_left_cancel₀ (exp_ne_zero (G (v + 1 / 12)))
    rw [← hL, htranslate]
    change jacobiThetaSixAt w (v / J + (l : ℂ) * w + (γ 0 0 : ℂ) / 12) 0 = _
    rw [jacobiThetaSixAt_translate_fraction, Int.cast_zero, mul_zero, zero_mul, zero_div, exp_zero,
      one_mul, jacobiThetaSixAt_translate_vertical, hL, ← mul_assoc, hphase]
  let b (s : Fin 12) := A 0 s * (exp (2 * π * I * (s.val : ℂ) / 12) - 1)
  have hphase_shift (v : ℂ) (s : Fin 12) :
      jacobiThetaSix τ (v + 1 / 12) s =
        exp (2 * π * I * (s.val : ℂ) / 12) * jacobiThetaSix τ v s := by
    simpa only [Int.cast_one, Int.cast_natCast, mul_one, jacobiThetaSixAt_fin] using
      jacobiThetaSixAt_translate_fraction τ v (s.val : ℤ) 1
  have hb (v : ℂ) : ∑ s, b s * jacobiThetaSix τ v s = 0 := by
    have hv := hperiod v
    simp only [L, hphase_shift, ← mul_assoc] at hv
    simpa only [b, mul_sub, mul_one, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using hv
  have hsupport (s : Fin 12) (hs : s ≠ 0) : A 0 s = 0 := by
    have hz : b s = 0 := congrFun (jacobiThetaSix_linearIndependent τ b hb) s
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr (residue_phase_ne_one hs))
  have hL0 (v : ℂ) : L v = A 0 0 * jacobiThetaSixAt τ v 0 := by
    change (∑ s : Fin 12, A 0 s * jacobiThetaSix τ v s) = A 0 0 * jacobiThetaSix τ v 0
    apply Finset.sum_eq_single (0 : Fin 12)
    · intro s _ hs
      rw [hsupport s hs, zero_mul]
    · simp
  have hA0 : A 0 0 = jacobiThetaSixMultiplier γ τ := by
    have hh := hL 0
    simp only [zero_div, hL0, G, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, exp_zero,
      one_mul, jacobiThetaSixAt_zero_eq_classical] at hh
    rw [jacobiThetaSixMultiplier, eq_div_iff (classicalTheta_ne_zero _)]
    exact hh.symm
  rw [hL, hL0, hA0]

/-- If both off-diagonal entries are divisible by twenty-four, the theta
action is monomial: the residue is multiplied by the upper-left entry,
with the same scalar multiplier for every residue. -/
theorem jacobiThetaSixAt_congruence_transform (γ : SL(2, ℤ)) (τ : ℍ) (u : ℂ) (r : ℤ)
    (hb : (24 : ℤ) ∣ γ 0 1) (hc : (24 : ℤ) ∣ γ 1 0) :
    jacobiThetaSixAt (γ • τ) (u / jacobiDenom γ τ) r =
      exp (12 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ τ)) *
        (jacobiThetaSixMultiplier γ τ * jacobiThetaSixAt τ u (γ 0 0 * r)) := by
  obtain ⟨k, hk⟩ := hb
  let w : ℍ := γ • τ
  let a : ℂ := γ 0 0
  let b : ℂ := γ 0 1
  let c : ℂ := γ 1 0
  let J := jacobiDenom γ τ
  let N : ℂ := a * τ + b
  let G (v : ℂ) := 12 * (π * I * c * v ^ 2 / J)
  let E (v s z : ℂ) := 2 * π * I * (s ^ 2 * z / 24 + s * v)
  let v := u + (r : ℂ) * N / 12
  have hJ : J ≠ 0 := jacobiDenom_ne_zero γ τ
  have hN : (w : ℂ) * J = N := jacobi_modular_num γ τ
  have ha : c * (w : ℂ) + J⁻¹ = a := jacobi_modular_c_mul γ τ
  have hD : c * N + 1 = a * J := by
    calc
      _ = (c * (w : ℂ) + J⁻¹) * J := by rw [add_mul, mul_assoc, hN, inv_mul_cancel₀ hJ]
      _ = _ := by rw [ha]
  have hv : u / J + (r : ℂ) * w / 12 = v / J := by
    apply mul_right_cancel₀ hJ
    rw [add_mul, div_mul_cancel₀ _ hJ, div_mul_cancel₀ _ hJ]
    calc
      _ = u + (r : ℂ) * ((w : ℂ) * J) / 12 := by ring
      _ = _ := by rw [hN]
  have hv' : v = u + (((γ 0 0 * r : ℤ) : ℂ)) * τ / 12 + (((r * γ 0 1 : ℤ) : ℂ)) / 12 := by
    simp only [v, N, a, b, Int.cast_mul]
    ring
  have hG (x : ℂ) : G x * J = 12 * π * I * c * x ^ 2 := by
    dsimp only [G]
    field_simp
  have hEleft : E (u / J) (r : ℂ) w * J = 2 * π * I * ((r : ℂ) ^ 2 * N / 24 + (r : ℂ) * u) := by
    calc
      _ = 2 * π * I * ((r : ℂ) ^ 2 * ((w : ℂ) * J) / 24 + (r : ℂ) * (u / J * J)) := by
        dsimp only [E]; ring
      _ = _ := by rw [hN, div_mul_cancel₀ _ hJ]
  have hE0 : E (u / J) (r : ℂ) w + G v =
      G u + E u (a * r) τ + 2 * π * I * ((r : ℂ) ^ 2 * a * b / 24) := by
    apply mul_right_cancel₀ hJ
    rw [add_mul, hEleft, hG, add_mul, add_mul, hG]
    dsimp only [E, v]
    linear_combination (π * I * ((r : ℂ) ^ 2 * N / 12 + 2 * r * u)) * hD
  have hkℂ : b = 24 * (k : ℂ) := by dsimp only [b]; exact_mod_cast hk
  have hphase : 2 * π * I * ((r : ℂ) ^ 2 * a * b / 24) =
      ((r ^ 2 * γ 0 0 * k : ℤ) : ℂ) * (2 * π * I) := by
    rw [hkℂ]
    simp only [a, Int.cast_mul, Int.cast_pow]
    ring
  have hscalar : exp (E (u / J) (r : ℂ) w) * exp (G v) = exp (G u) * exp (E u (a * r) τ) := by
    rw [← exp_add, hE0, hphase, exp_add, exp_intCast_mul, exp_two_pi_mul_I, one_zpow, mul_one,
      exp_add]
  change jacobiThetaSixAt w (u / J) r = exp (G u) *
    (jacobiThetaSixMultiplier γ τ * jacobiThetaSixAt τ u (γ 0 0 * r))
  rw [jacobiThetaSixAt_from_zero w (u / J) r, hv]
  change exp (E (u / J) (r : ℂ) w) * jacobiThetaSixAt (γ • τ) (v / jacobiDenom γ τ) 0 = _
  rw [jacobiThetaSix_zero_transform γ τ v hc, ← mul_assoc]
  change (exp (E (u / J) (r : ℂ) w) * exp (G v)) *
      (jacobiThetaSixMultiplier γ τ * jacobiThetaSixAt τ v 0) = _
  rw [hscalar, hv', jacobiThetaSixAt_translate_fraction _ _ 0,
    Int.cast_zero, mul_zero, zero_mul, zero_div, exp_zero, one_mul,
    jacobiThetaSixAt_from_zero τ u (γ 0 0 * r), Int.cast_mul]
  change exp (G u) * exp (E u (a * r) τ) *
      (jacobiThetaSixMultiplier γ τ * jacobiThetaSixAt τ (u + a * ↑r * ↑τ / 12) 0) =
    exp (G u) * (jacobiThetaSixMultiplier γ τ *
      (exp (E u (a * r) τ) * jacobiThetaSixAt τ (u + a * ↑r * ↑τ / 12) 0))
  ac_rfl

end NewmanParity
