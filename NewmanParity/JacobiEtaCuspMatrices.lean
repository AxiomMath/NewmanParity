module

public import NewmanParity.JacobiEtaTransport
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integral matrices for the eta-cleared Jacobi components

The linear action on the eta-cleared components uses only roots of unity
and a common factor. The fourth power of that factor is rational. Keeping
it common across all twelve components avoids taking square roots in the
coefficient ring.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm
open scoped MatrixGroups Real BigOperators ModularForm

namespace NewmanParity

/-- The phase of an affine translation when using the common cusp period 576. -/
@[expose] noncomputable def splitCuspRoot : ℂ := exp (2 * π * I / 576)

private theorem phase_eq_zpow (m : ℤ) :
    exp (2 * π * I * (m : ℂ) / 576) = splitCuspRoot ^ m := by
  rw [splitCuspRoot, ← exp_intCast_mul]
  congr 1
  ring

private noncomputable def sFactor (τ : ℍ) : ℂ :=
  η (S • τ : ℍ) / (12 * (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ) * η (τ : ℍ))

private theorem sFactor_pow_four (τ : ℍ) : sFactor τ ^ (4 : ℕ) = (144 : ℂ)⁻¹ := by
  have hP : ((-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(τ : ℂ) ^ 2 / 144 := by
    rw [← cpow_mul_nat, show (1 / 2 : ℂ) * ((4 : ℕ) : ℂ) = 2 by norm_num,
      cpow_ofNat, mul_pow, neg_sq, I_sq, div_pow]
    ring
  have hη : η (S • τ : ℍ) ^ (4 : ℕ) = -1 * η (τ : ℍ) ^ 4 * (τ : ℂ)^2 := by
    simpa [etaFourthMultiplier_S, denom_S, mul_assoc, mul_left_comm,
      mul_comm] using eta_fourth_transform S τ
  rw [sFactor, div_pow, mul_pow, mul_pow, hP, hη]
  field_simp [τ.ne_zero, eta_ne_zero τ.coe_im_pos]
  <;> ring

private theorem etaThetaComponent_S (τ : ℍ) (r : Fin 12) :
    etaThetaComponent (S • τ) r = (τ : ℂ) ^ 2 * sFactor τ *
      ∑ s : Fin 12, etaThetaComponent τ s * splitCuspRoot ^ (48 * (r.val : ℤ) * s.val) := by
  let P : ℂ := (-I * ((τ : ℂ) / 12)) ^ (1 / 2 : ℂ)
  have hP : P ≠ 0 := fun h ↦ mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (div_ne_zero τ.ne_zero (by norm_num)) ((cpow_eq_zero_iff _ _).mp h).1
  have hη : η (τ : ℍ) ≠ 0 := eta_ne_zero τ.coe_im_pos
  rw [etaThetaComponent, zagierJacobiSixThetaComponent_inversion]
  change η (S • τ : ℍ) * ((τ : ℂ) ^ 2 / (12 * P) *
    ∑ s : Fin 12, zagierJacobiSixThetaComponent τ (s.val : ℤ) *
      exp (2 * π * I * r.val * s.val / 12)) = _
  simp only [etaThetaComponent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hphase : exp (2 * π * I * r.val * s.val / 12) =
      splitCuspRoot ^ (48 * (r.val : ℤ) * s.val) := by
    rw [← phase_eq_zpow]
    congr 1
    push_cast
    ring
  rw [hphase]
  change _ = (τ : ℂ) ^ 2 * (η (S • τ : ℍ) / (12 * P * η (τ : ℍ))) * _
  field_simp [hη, hP]

private theorem etaThetaComponent_T (τ : ℍ) (r : Fin 12) :
    etaThetaComponent (T • τ) r =
      splitCuspRoot ^ (24 * (1 - (r.val : ℤ)^2)) * etaThetaComponent τ r := by
  have hη : η (T • τ : ℍ) = exp (2 * π * I / 24) * η (τ : ℍ) := by
    rw [UpperHalfPlane.modular_T_smul, coe_vadd, ofReal_one, add_comm]
    exact eta_translate_one τ
  rw [etaThetaComponent, etaThetaComponent, hη, zagierJacobiSixThetaComponent_translate,
    ← phase_eq_zpow]
  have hphase : exp (2 * π * I / 24) * exp (-(2 : ℂ) * π * I * (r.val : ℂ)^2 / 24) =
      exp (2 * π * I * (↑(24 * (1 - (r.val : ℤ)^2) : ℤ) : ℂ) / 576) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [← hphase]
  ring

private theorem map_unit_zpow {A : Type*} [CommRing A] (c : A →+* ℂ) (u : Aˣ) (m : ℤ) :
    c (↑(u ^ m)) = (c (u : A)) ^ m := by
  change (↑(Units.map c.toMonoidHom (u ^ m)) : ℂ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem mix_components (a b : Fin 12 → ℂ) (M : Fin 12 → Fin 12 → ℂ) (v : ℂ) :
    (∑ s, (v * ∑ t, b t * M s t) * a s) =
      v * ∑ t, b t * ∑ s, a s * M s t := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- An arbitrary integral modular transform of the eta-cleared vector is a
weight-two factor, an integral linear combination over the ring containing the
phase, and a scalar common to every row whose fourth power is rational. -/
theorem exists_etaThetaComponent_cusp_matrix {A : Type*} [CommRing A]
    (c : A →+* ℂ) (ζ : Aˣ) (hζ : c (ζ : A) = splitCuspRoot) (γ : SL(2, ℤ)) :
    ∃ (D : ℕ) (M : Fin 12 → Fin 12 → A), 0 < D ∧ ∀ τ : ℍ,
      ∃ C : ℂ, C ^ 4 = (D : ℂ)⁻¹ ∧ ∀ r : Fin 12,
        etaThetaComponent (γ • τ) r = jacobiDenom γ τ ^ 2 * C *
          ∑ s : Fin 12, etaThetaComponent τ s * c (M r s) := by
  have hphase (m : ℤ) : c (↑(ζ ^ m)) = splitCuspRoot ^ m := by
    rw [map_unit_zpow, hζ]
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 B ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id B ha hc hd]
    refine ⟨1, fun r s ↦ if r = s then 1 else 0, by decide, fun τ ↦ ⟨1, by simp, ?_⟩⟩
    intro r
    simp [jacobiDenom, mul_ite, Finset.sum_ite_eq, eq_comm]
  | hS B ih =>
    let δ : SL(2, ℤ) := B
    obtain ⟨D, M, hD, h⟩ := ih
    let P (r s : Fin 12) : A := ↑(ζ ^ (48 * (r.val : ℤ) * s.val))
    refine ⟨144 * D, fun r t ↦ ∑ s, P r s * M s t, by positivity, fun τ ↦ ?_⟩
    obtain ⟨C, hC, hh⟩ := h τ
    refine ⟨sFactor (δ • τ) * C, ?_, fun r ↦ ?_⟩
    · rw [mul_pow, sFactor_pow_four, hC, Nat.cast_mul, Nat.cast_ofNat, mul_inv]
    · change etaThetaComponent ((S * δ) • τ) r = jacobiDenom (S * δ) τ ^ 2 * _ * _
      rw [mul_smul, etaThetaComponent_S]
      change ∀ r : Fin 12, etaThetaComponent (δ • τ) r = jacobiDenom δ τ ^ 2 * C *
        ∑ s : Fin 12, etaThetaComponent τ s * c (M r s) at hh
      have hP (s : Fin 12) : splitCuspRoot ^ (48 * (r.val : ℤ) * s.val) = c (P r s) :=
        (hphase _).symm
      simp only [hh, hP]
      rw [mix_components]
      simp only [map_sum, map_mul]
      rw [← jacobi_inversion_factors δ τ]
      ring
  | hT B ih =>
    let δ : SL(2, ℤ) := B
    obtain ⟨D, M, hD, h⟩ := ih
    refine ⟨D, fun r s ↦ (↑(ζ ^ (24 * (1 - (r.val : ℤ)^2)))) * M r s, hD, fun τ ↦ ?_⟩
    obtain ⟨C, hC, hh⟩ := h τ
    refine ⟨C, hC, fun r ↦ ?_⟩
    change etaThetaComponent ((T * δ) • τ) r = jacobiDenom (T * δ) τ ^ 2 * C * _
    rw [mul_smul, etaThetaComponent_T, hh, denom_mul_T_left]
    simp only [map_mul, hphase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

end NewmanParity
