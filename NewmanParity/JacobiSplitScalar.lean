module

public import NewmanParity.JacobiThetaCongruence
public import NewmanParity.HalfIntegralForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar function supported on split residues

The scalar is an average of the unit-residue components, not the raw
scalarization over all residues and not an identification with CM traces.
Its fourth power has a weight-six transformation law on `Γ₀(576)`.
-/

public section

open Complex UpperHalfPlane ModularGroup ModularForm
open scoped MatrixGroups Real BigOperators ModularForm

namespace NewmanParity

private def residueUnit (γ : SL(2, ℤ)) (hb : (24 : ℤ) ∣ γ 0 1) : (ZMod 12)ˣ := by
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  have hb' : (γ 0 1 : ZMod 12) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((by decide : (12 : ℤ) ∣ 24).trans hb)
  have had : (γ 0 0 : ZMod 12) * (γ 1 1 : ZMod 12) = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, hb', zero_mul, sub_zero]
      using congrArg (fun n : ℤ ↦ (n : ZMod 12)) hdet
  exact ⟨γ 0 0, γ 1 1, had, by rw [mul_comm]; exact had⟩

private def residuePerm (γ : SL(2, ℤ)) (hb : (24 : ℤ) ∣ γ 0 1) : Fin 12 ≃ Fin 12 :=
  (residueUnit γ hb).mulLeft

private theorem residuePerm_cast (γ : SL(2, ℤ)) (hb : (24 : ℤ) ∣ γ 0 1) (r : Fin 12) :
    ((residuePerm γ hb r).val : ℤ) = (γ 0 0 * (r.val : ℤ)) % 12 := by
  have hr : (r.val : ZMod 12) = (ZMod.finEquiv 12) r := by
    have h := ZMod.natCast_val (R := ZMod 12) ((ZMod.finEquiv 12) r)
    rw [ZMod.cast_id] at h
    exact h
  change (ZMod.val ((γ 0 0 : ZMod 12) * (ZMod.finEquiv 12) r) : ℤ) = _
  have hm : ((γ 0 0 * (r.val : ℤ) : ℤ) : ZMod 12) =
      (γ 0 0 : ZMod 12) * (ZMod.finEquiv 12) r := by
    simp only [Int.cast_mul, Int.cast_natCast, hr]
  rw [← hm, ZMod.val_intCast]
  rfl

private theorem residuePerm_theta (γ : SL(2, ℤ)) (hb : (24 : ℤ) ∣ γ 0 1)
    (τ : ℍ) (u : ℂ) (r : Fin 12) :
    jacobiThetaSixAt τ u (γ 0 0 * (r.val : ℤ)) = jacobiThetaSix τ u (residuePerm γ hb r) := by
  let n : ℤ := γ 0 0 * (r.val : ℤ)
  have hn : n = ((residuePerm γ hb r).val : ℤ) + 12 * (n / 12) := by
    rw [residuePerm_cast]
    change n = n % 12 + 12 * (n / 12)
    omega
  change jacobiThetaSixAt τ u n = _
  conv_lhs => rw [hn]
  rw [jacobiThetaSixAt_shift, jacobiThetaSixAt_fin]

private theorem residuePerm_isUnit (γ : SL(2, ℤ)) (hb : (24 : ℤ) ∣ γ 0 1) (r : Fin 12) :
    IsUnit (residuePerm γ hb r : ZMod 12) ↔ IsUnit (r : ZMod 12) := by
  let a := residueUnit γ hb
  change IsUnit ((a : ZMod 12) * (ZMod.finEquiv 12) r) ↔ IsUnit ((ZMod.finEquiv 12) r)
  constructor
  · intro h
    have h' := a⁻¹.isUnit.mul h
    rwa [← mul_assoc, Units.inv_mul, one_mul] at h'
  · exact a.isUnit.mul

private theorem thetaComponent_congruence_transform
    (γ : SL(2, ℤ)) (τ : ℍ) (r : Fin 12)
    (hb : (24 : ℤ) ∣ γ 0 1) (hc : (24 : ℤ) ∣ γ 1 0) :
    jacobiThetaSixMultiplier γ τ * zagierJacobiSixThetaComponent (γ • τ) (r.val : ℤ) =
      jacobiDenom γ τ ^ 2 * zagierJacobiSixThetaComponent τ ((residuePerm γ hb r).val : ℤ) := by
  let p := residuePerm γ hb
  let m := jacobiThetaSixMultiplier γ τ
  let J := jacobiDenom γ τ
  let H (w : ℍ) (s : Fin 12) := zagierJacobiSixThetaComponent w (s.val : ℤ)
  let D (s : Fin 12) := m * H (γ • τ) (p.symm s) - J ^ 2 * H τ s
  have hD (u : ℂ) : ∑ s, D s * jacobiThetaSix τ u s = 0 := by
    let E := exp (12 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / J))
    have hE : E ≠ 0 := exp_ne_zero _
    have hu := zagierJacobiSix_transform γ τ u
    rw [← jacobiDenom_eq, zagierJacobiSix_theta_decomposition (γ • τ),
      zagierJacobiSix_theta_decomposition τ] at hu
    have hrewrite (s : Fin 12) :
        jacobiThetaSix (γ • τ) (u / J) s = E * (m * jacobiThetaSix τ u (p s)) := by
      rw [← jacobiThetaSixAt_fin, jacobiThetaSixAt_congruence_transform γ τ u _ hb hc,
        residuePerm_theta γ hb]
    simp only [D, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    apply mul_left_cancel₀ hE
    rw [← p.sum_comp (fun s ↦ (m * H (γ • τ) (p.symm s)) * jacobiThetaSix τ u s)]
    simp only [Equiv.symm_apply_apply]
    rw [show 12 * π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ τ =
      12 * (π * I * (γ 1 0 : ℂ) * u ^ 2 / jacobiDenom γ τ) by ring] at hu
    change (∑ s : Fin 12, H (γ • τ) s * jacobiThetaSix (γ • τ) (u / J) s) =
      J ^ 2 * E * ∑ s : Fin 12, H τ s * jacobiThetaSix τ u s at hu
    simp only [hrewrite, Finset.mul_sum] at hu ⊢
    convert hu using 1 <;> exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hz : D (p r) = 0 := congrFun (jacobiThetaSix_linearIndependent τ D hD) (p r)
  simpa only [D, Equiv.symm_apply_apply, sub_eq_zero] using hz

/-- The average of the four unit-residue components of the Jacobi function.
The exponent scaling is `τ = 24z`, so these components select `d ≡ 23 mod 24`. -/
@[expose] noncomputable def splitJacobiScalar (z : ℍ) : ℂ := by
  classical
  exact (1 / 4 : ℂ) * ∑ r : Fin 12,
    if IsUnit (r : ZMod 12) then
      zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) (r.val : ℤ) else 0

/-- Exactly the four split residues occur in the average. -/
theorem splitJacobiScalar_eq_four (z : ℍ) :
    splitJacobiScalar z = (1 / 4 : ℂ) *
      (zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 1 +
        zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 5 +
        zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 7 +
        zagierJacobiSixThetaComponent (scalePoint 24 (by decide) z) 11) := by
  have hu : Finset.univ.filter (fun r : Fin 12 ↦ IsUnit (r : ZMod 12)) = {1, 5, 7, 11} := by
    decide
  unfold splitJacobiScalar
  rw [← Finset.sum_filter, hu]
  simp only [Finset.sum_insert (by decide : (1 : Fin 12) ∉ ({5, 7, 11} : Finset (Fin 12))),
    Finset.sum_insert (by decide : (5 : Fin 12) ∉ ({7, 11} : Finset (Fin 12))),
    Finset.sum_insert (by decide : (7 : Fin 12) ∉ ({11} : Finset (Fin 12))),
    Finset.sum_singleton]
  simp only [add_assoc]
  rfl

private theorem splitTheta_sum_transform (γ : SL(2, ℤ)) (τ : ℍ)
    (hb : (24 : ℤ) ∣ γ 0 1) (hc : (24 : ℤ) ∣ γ 1 0) :
    jacobiThetaSixMultiplier γ τ *
      (∑ r : Fin 12, if IsUnit (r : ZMod 12) then
        zagierJacobiSixThetaComponent (γ • τ) (r.val : ℤ) else 0) =
      jacobiDenom γ τ ^ 2 *
        ∑ r : Fin 12, if IsUnit (r : ZMod 12) then
          zagierJacobiSixThetaComponent τ (r.val : ℤ) else 0 := by
  classical
  let p := residuePerm γ hb
  let f (s : Fin 12) : ℂ := if IsUnit (s : ZMod 12) then
    zagierJacobiSixThetaComponent τ (s.val : ℤ) else 0
  change _ = jacobiDenom γ τ ^ 2 * ∑ s : Fin 12, f s
  rw [← p.sum_comp f]
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  dsimp only [f, p]
  rw [mul_ite, mul_zero]
  by_cases h : IsUnit (r : ZMod 12)
  · rw [ite_eq_left h, ite_eq_left ((residuePerm_isUnit γ hb r).2 h)]
    exact thetaComponent_congruence_transform γ τ r hb hc
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((residuePerm_isUnit γ hb r).1 h'))]

/-- On `Γ₀(576)` the unit average has exact dual transformation with the
theta constant evaluated at `144z`. -/
theorem splitJacobiScalar_transform (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 576)
    (z : ℍ) :
    (classicalTheta (scalePoint 144 (by decide) (γ • z)) /
      classicalTheta (scalePoint 144 (by decide) z)) * splitJacobiScalar (γ • z) =
      denom γ z ^ 2 * splitJacobiScalar z := by
  have hc : (576 : ℤ) ∣ γ 1 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using CongruenceSubgroup.Gamma0_mem.mp hγ
  obtain ⟨k, hk⟩ := hc
  have hk' : (24 : ℤ) * (24 * k) = γ 1 0 := by omega
  let δ := rescaledMatrix γ 24 (24 * k) hk'
  let τ := scalePoint 24 (by decide) z
  have hbδ : (24 : ℤ) ∣ δ 0 1 := by
    change (24 : ℤ) ∣ 24 * γ 0 1
    exact dvd_mul_right _ _
  have hcδ : (24 : ℤ) ∣ δ 1 0 := by
    change (24 : ℤ) ∣ 24 * k
    exact dvd_mul_right _ _
  have h := splitTheta_sum_transform δ τ hbδ hcδ
  have hscale (w : ℍ) : scalePoint 6 (by decide) (scalePoint 24 (by decide) w) =
      scalePoint 144 (by decide) w := by
    apply UpperHalfPlane.ext
    simp only [coe_scalePoint]
    push_cast
    ring
  dsimp only [δ, τ] at h
  rw [jacobiDenom_eq, rescaledMatrix_denom, jacobiThetaSixMultiplier, rescaledMatrix_smul,
    hscale, hscale] at h
  unfold splitJacobiScalar
  simpa only [mul_left_comm (1 / 4 : ℂ)] using congrArg ((1 / 4 : ℂ) * ·) h

private theorem classicalTheta_scale144_fourth_transform
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 576) (z : ℍ) :
    classicalTheta (scalePoint 144 (by decide) (γ • z)) ^ 4 =
      denom γ z ^ 2 * classicalTheta (scalePoint 144 (by decide) z) ^ 4 := by
  have hc : (576 : ℤ) ∣ γ 1 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using CongruenceSubgroup.Gamma0_mem.mp hγ
  obtain ⟨k, hk⟩ := hc
  have hk' : (144 : ℤ) * (4 * k) = γ 1 0 := by omega
  let δ := rescaledMatrix γ 144 (4 * k) hk'
  have hδ : δ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (4 : ℤ) ∣ 4 * k
    exact dvd_mul_right _ _
  have h := classicalTheta_fourth_transform δ hδ (scalePoint 144 (by decide) z)
  dsimp only [δ] at h
  rwa [rescaledMatrix_smul, rescaledMatrix_denom] at h

/-- The fourth power of the split scalar has the integral weight-six
transformation law at level 576. Holomorphy at cusps is not asserted here. -/
theorem splitJacobiScalarFourth_transform (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 576) (z : ℍ) :
    splitJacobiScalar (γ • z) ^ 4 = denom γ z ^ 6 * splitJacobiScalar z ^ 4 := by
  have h := congrArg (· ^ (4 : ℕ)) (splitJacobiScalar_transform γ hγ z)
  have hΘ := classicalTheta_scale144_fourth_transform γ hγ z
  simp only [mul_pow, div_pow, ← pow_mul, hΘ, mul_div_cancel_right₀ _
    (pow_ne_zero _ (classicalTheta_ne_zero _))] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (denom_ne_zero γ z))
  rw [h, ← mul_assoc, ← pow_add]

/-- The split scalar after multiplication by `η(24z)`, the prospective
holomorphic weight-two product in the split-only argument. -/
@[expose] noncomputable def splitJacobiEta (z : ℍ) : ℂ :=
  splitJacobiScalar z * η (scalePoint 24 (by decide) z : ℍ)

private theorem eta_scale24_fourth_transform
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 576) (z : ℍ) :
    η (scalePoint 24 (by decide) (γ • z) : ℍ) ^ 4 =
      denom γ z ^ 2 * η (scalePoint 24 (by decide) z : ℍ) ^ 4 := by
  have hc : (576 : ℤ) ∣ γ 1 0 := by
    simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using CongruenceSubgroup.Gamma0_mem.mp hγ
  obtain ⟨k, hk⟩ := hc
  have hk' : (24 : ℤ) * (24 * k) = γ 1 0 := by omega
  let δ := rescaledMatrix γ 24 (24 * k) hk'
  have hbδ : (6 : ℤ) ∣ δ 0 1 := by
    change (6 : ℤ) ∣ 24 * γ 0 1
    exact (by decide : (6 : ℤ) ∣ 24).trans (dvd_mul_right _ _)
  have hcδ : (6 : ℤ) ∣ δ 1 0 := by
    change (6 : ℤ) ∣ 24 * k
    exact (by decide : (6 : ℤ) ∣ 24).trans (dvd_mul_right _ _)
  have h := eta_fourth_transform δ (scalePoint 24 (by decide) z)
  rw [etaFourthMultiplier_eq_one_of_six_dvd δ hbδ hcδ, one_mul] at h
  dsimp only [δ] at h
  rwa [rescaledMatrix_smul, rescaledMatrix_denom] at h

/-- The fourth power of the eta product transforms in integral weight eight
at level 576, with no character. -/
theorem splitJacobiEtaFourth_transform (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 576) (z : ℍ) :
    splitJacobiEta (γ • z) ^ 4 = denom γ z ^ 8 * splitJacobiEta z ^ 4 := by
  rw [splitJacobiEta, splitJacobiEta, mul_pow, mul_pow,
    splitJacobiScalarFourth_transform γ hγ, eta_scale24_fourth_transform γ hγ]
  ring

end NewmanParity
