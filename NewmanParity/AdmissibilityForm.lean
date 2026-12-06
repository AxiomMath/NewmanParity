module

public import NewmanParity.IntegerScaleCusps
public import NewmanParity.Indicators
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The weight-two admissibility form

The combination `(-E₂(z) + 4E₂(2z) - 3E₂(3z))/24` is modular at level six.
For `d ∣ D` the same combination at `dz` is modular at level `6D`. The proof
checks the anomaly cancellation and boundedness at every rational cusp.
-/

public section

open UpperHalfPlane ModularForm ModularGroup Matrix.SpecialLinearGroup
open EisensteinSeries Filter Complex
open scoped MatrixGroups ModularForm Manifold Topology BigOperators

namespace NewmanParity

/-- The additive slash correction, independent of the positive scaling of `E₂`. -/
noncomputable def scaledE2SlashCorrection (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  (1 / (2 * riemannZeta 2)) * D2 γ z

private theorem E2_smul_div_denom (γ : SL(2, ℤ)) (z : ℍ) :
    E2 (γ • z) / denom γ z ^ (2 : ℕ) = E2 z - scaledE2SlashCorrection γ z := by
  have h := congrFun (E2_slash_action γ) z
  rw [SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv, scaledE2SlashCorrection] using h

/-- The weight-two Eisenstein expression at positive integral scaling `n`,
normalized by `n` so that its slash anomaly is independent of `n`. -/
@[expose] noncomputable def scaledE2 (n : ℕ) (hn : 0 < n) (z : ℍ) : ℂ :=
  (n : ℂ) * E2 (scalePoint n hn z)

private theorem scaledE2_mdifferentiable (n : ℕ) (hn : 0 < n) : MDiff (scaledE2 n hn) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  let g (z : ℂ) := (n : ℂ) * z
  have hg : Set.MapsTo g upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn
    simpa [g, upperHalfPlaneSet, Complex.mul_im] using mul_pos hnp hz
  refine ((hE.comp (by dsimp [g]; fun_prop) hg).const_mul (n : ℂ)).congr ?_
  intro z hz
  simp only [g, Function.comp_apply, scaledE2]
  congr 2
  apply UpperHalfPlane.ext
  rw [coe_scalePoint, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos (hg hz)]

private theorem scaledE2_slash_of_dvd (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ))
    (h : (n : ℤ) ∣ γ 1 0) (z : ℍ) :
    (scaledE2 n hn ∣[(2 : ℤ)] γ) z = scaledE2 n hn z - scaledE2SlashCorrection γ z := by
  obtain ⟨k, hk⟩ := h
  let δ := rescaledMatrix γ n k hk.symm
  have hden := rescaledMatrix_denom γ n hn k hk.symm z
  have hsc := rescaledMatrix_smul γ n hn k hk.symm z
  have he := E2_smul_div_denom δ (scalePoint n hn z)
  have hd : denom δ (scalePoint n hn z) = denom γ z := hden
  have hsc' : δ • scalePoint n hn z = scalePoint n hn (γ • z) := hsc
  have hc : (γ 1 0 : ℂ) = (n : ℂ) * (k : ℂ) := by exact_mod_cast hk
  have hδ : δ 1 0 = k := rfl
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, scaledE2, scaledE2, mul_assoc,
    ← div_eq_mul_inv, ← hd, ← hsc', he, mul_sub]
  congr 1
  rw [scaledE2SlashCorrection, scaledE2SlashCorrection, D2, D2, hδ, hd, hc]
  ring

/-- After an integral affine cusp factorization, the scaled Eisenstein expression
has a single affine Eisenstein term and the universal correction. -/
theorem scaledE2_affine_slash (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ))
    (δ : SL(2, ℤ)) {a d : ℤ} (w : ℍ → ℍ) (hd : 0 < d) (had : a * d = n)
    (hs : ∀ z : ℍ, scalePoint n hn (γ • z) = δ • w z)
    (hj : ∀ z : ℍ, denom δ (w z) = denom γ z / (d : ℂ)) (hc : γ 1 0 = δ 1 0 * a)
    (z : ℍ) :
    (scaledE2 n hn ∣[(2 : ℤ)] γ) z =
      (n : ℂ) / (d : ℂ)^2 * E2 (w z) - scaledE2SlashCorrection γ z := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hh := E2_smul_div_denom δ (w z)
  have had' : (a : ℂ) * (d : ℂ) = (n : ℂ) := by exact_mod_cast had
  have hc' : (γ 1 0 : ℂ) = (δ 1 0 : ℂ) * (a : ℂ) := by exact_mod_cast hc
  rw [SL_slash_apply, zpow_neg, zpow_ofNat, scaledE2, hs z]
  calc
    _ = (n : ℂ) / (d : ℂ)^2 * (E2 (δ • w z) / (denom δ (w z))^2) := by
      rw [hj]
      field_simp [hd', denom_ne_zero γ z]
    _ = _ := by
      rw [hh, mul_sub]
      congr 1
      rw [scaledE2SlashCorrection, scaledE2SlashCorrection, D2, D2, hj, hc', ← had']
      field_simp [hd', denom_ne_zero γ z]

private theorem bounded_scaledE2_add_anomaly (n : ℕ) (hn : 0 < n) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (fun z ↦ (scaledE2 n hn ∣[(2 : ℤ)] γ) z + scaledE2SlashCorrection γ z) := by
  obtain ⟨δ, a, _, d, w, _, hd, had, ht, _, hs, hj, hc⟩ :=
    scalePoint_cusp_factor_affine_with_entry n hn γ
  have he : Tendsto (fun z ↦ (scaledE2 n hn ∣[(2 : ℤ)] γ) z + scaledE2SlashCorrection γ z)
      atImInfty (𝓝 ((n : ℂ) / (d : ℂ)^2)) := by
    convert ((tendsto_E2_atImInfty.comp ht).const_mul ((n : ℂ) / (d : ℂ)^2)) using 1
    · funext z
      rw [scaledE2_affine_slash n hn γ δ w hd had hs hj hc, sub_add_cancel]
      rfl
    · simp
  exact he.isBigO_one ℝ

private theorem traceConstant_slash (γ : SL(2, ℤ)) (z : ℍ) :
    ((fun z ↦ scaledE2 2 (by decide) z - scaledE2 1 (by decide) z) ∣[(2 : ℤ)] γ) z =
      (scaledE2 2 (by decide) ∣[(2 : ℤ)] γ) z -
        (scaledE2 1 (by decide) ∣[(2 : ℤ)] γ) z := by
  simp only [SL_slash_apply, sub_mul]

/-- The holomorphic correction with constant term one, `2E₂(2z) − E₂(z)`,
on any even level. Its reduction modulo two has no positive coefficients. -/
noncomputable def traceConstantEisensteinForm (N : ℕ) [NeZero N] (hN : 2 ∣ N) :
    ModularForm (CongruenceSubgroup.Gamma0 N) 2 where
  toFun z := scaledE2 2 (by decide) z - scaledE2 1 (by decide) z
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    ext z
    change ((fun z ↦ scaledE2 2 (by decide) z - scaledE2 1 (by decide) z) ∣[(2 : ℤ)] γ) z = _
    have hγ' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    have h₂ : (2 : ℤ) ∣ γ 1 0 := (Int.natCast_dvd_natCast.mpr hN).trans hγ'
    rw [traceConstant_slash, scaledE2_slash_of_dvd 2 (by decide) γ h₂,
      scaledE2_slash_of_dvd 1 (by decide) γ (one_dvd _)]
    change _ = scaledE2 2 (by decide) z - scaledE2 1 (by decide) z
    ring
  holo' := (scaledE2_mdifferentiable 2 (by decide)).sub (scaledE2_mdifferentiable 1 (by decide))
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro γ _
    apply ((bounded_scaledE2_add_anomaly 2 (by decide) γ).sub
      (bounded_scaledE2_add_anomaly 1 (by decide) γ)).congr_left
    intro z
    simp only [Pi.sub_apply, traceConstant_slash]
    ring

/-- The correction uses the same scaled weight-two expressions as the
admissibility form. -/
theorem traceConstantEisensteinForm_apply {N : ℕ} [NeZero N] (hN : 2 ∣ N) (z : ℍ) :
    traceConstantEisensteinForm N hN z = scaledE2 2 (by decide) z - scaledE2 1 (by decide) z := by
  unfold traceConstantEisensteinForm
  rfl

/-- The scalar correction cancels from the difference of the two cusp slashes. -/
theorem traceConstantEisensteinForm_slash {N : ℕ} [NeZero N] (hN : 2 ∣ N)
    (γ : SL(2, ℤ)) (z : ℍ) :
    ((traceConstantEisensteinForm N hN : ℍ → ℂ) ∣[(2 : ℤ)] γ) z =
      (scaledE2 2 (by decide) ∣[(2 : ℤ)] γ) z -
        (scaledE2 1 (by decide) ∣[(2 : ℤ)] γ) z :=
  traceConstant_slash γ z

/-- The summand of the level-`6D` admissibility form at divisor `d`.
This is the actual holomorphic lift `E(dz)` in Ono–Swaminathan (4.1). -/
noncomputable def admissibilityEisensteinTerm (D : ℕ) [NeZero D] (d : ℕ) (hd : 0 < d)
    (hdiv : d ∣ D) : ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) 2 where
  toFun z := (-(scaledE2 d hd z) + 2 * scaledE2 (2*d) (by positivity) z -
    scaledE2 (3*d) (by positivity) z) / (24 * (d : ℂ))
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    change _ ∣[(2 : ℤ)] γ = _
    ext z
    have hγ' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    have hdvd (k : ℕ) (hk : k ∣ 6) : ((k*d : ℕ) : ℤ) ∣ γ 1 0 :=
      (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul hk hdiv)).trans hγ'
    have hd1 : (d : ℤ) ∣ γ 1 0 := by simpa using hdvd 1 (one_dvd _)
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [SL_slash_apply]
    change (-(scaledE2 d hd (γ • z)) + 2 * scaledE2 (2*d) _ (γ • z) -
      scaledE2 (3*d) _ (γ • z)) / (24 * (d : ℂ)) * denom γ z ^ (-(2 : ℤ)) = _
    have h (n : ℕ) (hn : 0 < n) (hng : (n : ℤ) ∣ γ 1 0) :=
      scaledE2_slash_of_dvd n hn γ hng z
    simp only [SL_slash_apply] at h
    rw [show (-(scaledE2 d hd (γ • z)) + 2 * scaledE2 (2*d) _ (γ • z) -
        scaledE2 (3*d) _ (γ • z)) / (24 * (d : ℂ)) * denom γ z ^ (-(2 : ℤ)) =
      (-(scaledE2 d hd (γ • z) * denom γ z ^ (-(2 : ℤ))) +
        2 * (scaledE2 (2*d) _ (γ • z) * denom γ z ^ (-(2 : ℤ))) -
        scaledE2 (3*d) _ (γ • z) * denom γ z ^ (-(2 : ℤ))) / (24 * (d : ℂ)) by ring]
    rw [h d hd hd1, h (2*d) (by positivity) (hdvd 2 (by decide)),
      h (3*d) (by positivity) (hdvd 3 (by decide))]
    ring
  holo' := by
    exact (((scaledE2_mdifferentiable d hd).neg.add
      (mdifferentiable_const.mul (scaledE2_mdifferentiable (2*d) (by positivity)))).sub
      (scaledE2_mdifferentiable (3*d) (by positivity))).div mdifferentiable_const
      (fun _ ↦ mul_ne_zero (by norm_num) (by exact_mod_cast hd.ne'))
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro γ _
    have h₁ := bounded_scaledE2_add_anomaly d hd γ
    have h₂ := bounded_scaledE2_add_anomaly (2*d) (by positivity) γ
    have h₃ := bounded_scaledE2_add_anomaly (3*d) (by positivity) γ
    have h := ((h₁.neg.add (h₂.const_mul_left 2)).sub h₃).const_mul_left ((24 : ℂ) * d)⁻¹
    apply h.congr_left
    intro z
    simp only [Pi.add_apply, Pi.neg_apply, SL_slash_apply, scaledE2]
    ring

/-- The actual weight-two admissibility sum over divisors of `D`. -/
noncomputable def admissibilityEisensteinForm (D : ℕ) [NeZero D] :
    ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) 2 :=
  ∑ d : D.divisors, admissibilityEisensteinTerm D d
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property)
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2))
    (Nat.dvd_of_mem_divisors d.property)

/-- The slash of an admissibility summand is a combination of the three scaled terms. -/
theorem admissibilityEisensteinTerm_slash (D : ℕ) [NeZero D] (d : ℕ)
    (hd : 0 < d) (hdiv : d ∣ D) (γ : SL(2, ℤ)) (z : ℍ) :
    (((admissibilityEisensteinTerm D d hd hdiv : ℍ → ℂ)) ∣[(2 : ℤ)] γ) z =
      (-(scaledE2 d hd ∣[(2 : ℤ)] γ) z +
        2 * (scaledE2 (2*d) (by positivity) ∣[(2 : ℤ)] γ) z -
        (scaledE2 (3*d) (by positivity) ∣[(2 : ℤ)] γ) z) / (24 * (d : ℂ)) := by
  simp only [SL_slash_apply]
  change (-(scaledE2 d hd (γ • z)) + 2 * scaledE2 (2*d) (by positivity) (γ • z) -
    scaledE2 (3*d) (by positivity) (γ • z)) / (24 * (d : ℂ)) *
      denom γ z ^ (-(2 : ℤ)) = _
  ring

/-- The normalization uses the exact three `E₂` terms in (4.1). -/
theorem admissibilityEisensteinTerm_apply (D : ℕ) [NeZero D] (d : ℕ)
    (hd : 0 < d) (hdiv : d ∣ D) (z : ℍ) :
    admissibilityEisensteinTerm D d hd hdiv z =
      (-E2 (scalePoint d hd z) + 4 * E2 (scalePoint (2 * d) (by positivity) z) -
        3 * E2 (scalePoint (3 * d) (by positivity) z)) / 24 := by
  change (-(scaledE2 d hd z) + 2 * scaledE2 (2 * d) (by positivity) z -
    scaledE2 (3 * d) (by positivity) z) / (24 * (d : ℂ)) = _
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [scaledE2, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Evaluation commutes with the sum over positive divisors. -/
theorem admissibilityEisensteinForm_apply (D : ℕ) [NeZero D] (z : ℍ) :
    admissibilityEisensteinForm D z =
      ∑ d : D.divisors, admissibilityEisensteinTerm D d
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property)
          (Nat.pos_of_ne_zero (Nat.mem_divisors.mp d.property).2))
        (Nat.dvd_of_mem_divisors d.property) z := by
  let e : ModularForm (CongruenceSubgroup.Gamma0 (6 * D)) 2 →+ ℂ :=
    { toFun := fun F ↦ F z
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change e (admissibilityEisensteinForm D) = _
  rw [admissibilityEisensteinForm, map_sum]
  rfl

end NewmanParity
