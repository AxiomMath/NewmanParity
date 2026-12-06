import NewmanParity.AdmissibilityCuspArithmetic
import NewmanParity.LevelOneIntegral
import Mathlib.Tactic.FieldSimp

/-!
# Dilates of the discriminant at odd level

The determinant factorization at a cusp describes the Fourier expansion of
`Δ(mz)` over the common cyclotomic ring. If `m` is odd every affine denominator
is a unit above two, so the expansion itself needs no denominator clearing.
-/

open Filter Function Matrix.SpecialLinearGroup ModularForm ModularGroup UpperHalfPlane PowerSeries
open scoped MatrixGroups ModularForm Manifold Topology Real

namespace NewmanParity

private theorem discriminant_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    discriminant (γ • z) = denom γ z ^ 12 * discriminant z := by
  have hγ : (mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  change discriminant ((mapGL ℝ γ : GL (Fin 2) ℝ) • z) =
    denom (mapGL ℝ γ : GL (Fin 2) ℝ) z ^ 12 * discriminant z
  simpa only [CuspForm.coe_discriminant, zpow_ofNat] using
    (SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ z)

private noncomputable def discriminantDilateFun (m : ℕ) (hm : 0 < m) (z : ℍ) : ℂ :=
  discriminant (scalePoint m hm z)

private theorem discriminantDilate_slash_of_dvd (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ))
    (h : (m : ℤ) ∣ γ 1 0) :
    discriminantDilateFun m hm ∣[(12 : ℤ)] γ = discriminantDilateFun m hm := by
  obtain ⟨j, hj⟩ := h
  ext z
  rw [SL_slash_apply, discriminantDilateFun, ← rescaledMatrix_smul γ m hm j hj.symm,
    discriminant_smul_SL, rescaledMatrix_denom, zpow_neg, zpow_ofNat]
  change denom γ z ^ 12 * discriminant (scalePoint m hm z) * (denom γ z ^ 12)⁻¹ = _
  field_simp [denom_ne_zero γ z]
  rfl

private theorem discriminantDilate_slash_affine (m : ℕ) (hm : 0 < m) (γ δ : SL(2, ℤ))
    {d : ℤ} (hd : 0 < d) (w : ℍ → ℍ)
    (hs : ∀ z : ℍ, scalePoint m hm (γ • z) = δ • w z)
    (hden : ∀ z : ℍ, denom δ (w z) = denom γ z / (d : ℂ)) (z : ℍ) :
    (discriminantDilateFun m hm ∣[(12 : ℤ)] γ) z = (d : ℂ)⁻¹ ^ 12 * discriminant (w z) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [SL_slash_apply, discriminantDilateFun, hs, discriminant_smul_SL, hden,
    zpow_neg, zpow_ofNat]
  field_simp [hd', denom_ne_zero γ z]

private theorem discriminantDilate_mdifferentiable (m : ℕ) (hm : 0 < m) :
    MDiff (discriminantDilateFun m hm) := by
  let f (z : ℍ) : ℂ := (m : ℂ) * (z : ℂ)
  have hf : MDiff f := mdifferentiable_const.mul mdifferentiable_coe
  have he : scalePoint m hm = ofComplex ∘ f := by
    funext z
    exact (ofComplex_apply (scalePoint m hm z)).symm
  have hs : MDiff (scalePoint m hm) := by
    rw [he]
    intro z
    have hz : 0 < (f z).im := (scalePoint m hm z).im_pos
    exact (mdifferentiableAt_ofComplex hz).comp z (hf z)
  exact CuspForm.discriminant.holo'.comp hs

private theorem discriminantDilate_bdd (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (discriminantDilateFun m hm ∣[(12 : ℤ)] γ) := by
  obtain ⟨δ, d, w, hd, ht, hs, hj⟩ := scalePoint_cusp_factor m hm γ
  have h := (ModularFormClass.tendsto_atImInfty
      (CuspForm.discriminant : ModularForm 𝒮ℒ 12) one_pos one_mem_strictPeriods_SL).comp ht
  refine (h.const_mul ((d : ℂ)⁻¹ ^ 12) |>.congr' ?_).isBigO_one ℝ
  exact Filter.Eventually.of_forall fun z ↦
    (discriminantDilate_slash_affine m hm γ δ hd w hs hj z).symm

/-- The actual discriminant function dilated by an integer, of weight twelve. -/
noncomputable def discriminantDilateForm (m : ℕ) [NeZero m] :
    ModularForm (CongruenceSubgroup.Gamma0 m) 12 where
  toFun := discriminantDilateFun m (Nat.pos_of_ne_zero (NeZero.ne _))
  slash_action_eq' _ := by
    rintro ⟨γ, hγ, rfl⟩
    exact discriminantDilate_slash_of_dvd m _ γ
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ))
  holo' := discriminantDilate_mdifferentiable m _
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ discriminantDilate_bdd m _ γ

private theorem hasSum_deltaSeries_analytic (z : ℍ) :
    PowerSeriesHasSum (deltaSeries ℂ) (Periodic.qParam 1 z) (discriminant z) := by
  rw [← qExpansion_discriminant_eq_deltaSeries]
  let f : ModularForm 𝒮ℒ 12 := CuspForm.discriminant
  change PowerSeriesHasSum (qExpansion 1 f) (Periodic.qParam 1 z) (f z)
  simpa only [PowerSeriesHasSum, smul_eq_mul] using
    ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_SL z

/-- Width-one expansion of the dilate is ordinary power substitution. -/
theorem qExpansion_discriminantDilateForm (m : ℕ) [NeZero m] :
    qExpansion 1 (discriminantDilateForm m) = (deltaSeries ℂ).expand m (NeZero.ne _) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hper : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 m : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  ext n
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := discriminantDilateForm m)
    (c := fun i ↦ ((deltaSeries ℂ).expand m (NeZero.ne _)).coeff i) one_pos hper ?_ n
  intro z
  have hq : Periodic.qParam 1 ((scalePoint m hm z : ℍ) : ℂ) =
      (Periodic.qParam 1 (z : ℂ)) ^ m := by
    rw [coe_scalePoint, Periodic.qParam, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    ring
  have hs := hasSum_deltaSeries_analytic (scalePoint m hm z)
  rw [hq] at hs
  change PowerSeriesHasSum _ _ (discriminant (scalePoint m hm z))
  exact hs.expand (NeZero.ne m)

private theorem odd_unit_in_cusp_ring (m : ℕ) [NeZero m] {d : ℕ} (hd : Odd d) :
    IsUnit (d : CyclotomicCuspRing.A m) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  obtain ⟨e, he⟩ := hd
  have h2 : (2 : CyclotomicCuspRing.k m) = 0 := CharP.cast_eq_zero _ 2
  rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one, zero_add]
  exact one_ne_zero

set_option maxHeartbeats 500000 in
-- The translated form at the principal subgroup has large dependent types.
/-- The actual discriminant dilate at every width-`m` cusp has coefficients
integral above two, without a scalar denominator, for odd `m`. -/
theorem exists_discriminantDilate_cuspLift (m : ℕ) [NeZero m] (hm : Odd m)
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 m) :
    ∃ P : PowerSeries (CyclotomicCuspRing.A m),
      PowerSeries.map (CyclotomicCuspRing.embed m) P =
        qExpansion m (cosetSlash _ (discriminantDilateForm m) q) := by
  induction q using QuotientGroup.induction_on with | _ γ =>
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨δ, a, b, d, w, ha, hd, had, _, hw, hs, hden⟩ :=
    scalePoint_cusp_factor_affine m hm₀ γ⁻¹
  have had' : a.toNat * d.toNat = m := by
    exact_mod_cast (show (a.toNat : ℤ) * (d.toNat : ℤ) = (m : ℤ) by
      rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd.le, had])
  have hde : d * (a.toNat : ℤ) = m := by
    rw [Int.toNat_of_nonneg ha.le, mul_comm, had]
  have hda : Odd d.toNat := (Nat.odd_mul.mp (had' ▸ hm)).2
  let A := CyclotomicCuspRing.A m
  let c := CyclotomicCuspRing.embed m
  obtain ⟨v, hv⟩ := odd_unit_in_cusp_ring m hda
  let ζ := CyclotomicCuspRing.phase m
  let u := ζ ^ (b * (a.toNat : ℤ))
  let k := a.toNat * a.toNat
  have hk : k ≠ 0 := (Nat.mul_pos (by omega : 0 < a.toNat) (by omega)).ne'
  let P := C ((v⁻¹ : Aˣ) : A) ^ 12 * ((PowerSeries.rescale (u : A) (deltaSeries A)).expand k hk)
  refine ⟨P, ?_⟩
  have hu : c (u : A) = integralCuspPhase m ^ (b * (a.toNat : ℤ)) := by
    change (↑(Units.map c.toMonoidHom (ζ ^ (b * (a.toNat : ℤ)))) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    exact congrArg (fun t : ℂ ↦ t ^ (b * (a.toNat : ℤ))) (CyclotomicCuspRing.embed_phase m)
  have hvC : c (v : A) = (d : ℂ) := by
    rw [hv, map_natCast]
    exact_mod_cast Int.toNat_of_nonneg hd.le
  have hvInv : c ((v⁻¹ : Aˣ) : A) = (d : ℂ)⁻¹ := by
    change (↑((Units.map c.toMonoidHom v)⁻¹) : ℂ) = (d : ℂ)⁻¹
    rw [Units.val_inv_eq_inv_val]
    exact congrArg Inv.inv hvC
  let _ := CongruenceSubgroup.Gamma_normal m
  let f := cosetSlashAsForm (CongruenceSubgroup.Gamma_le_Gamma0 m) (discriminantDilateForm m)
    (QuotientGroup.mk γ)
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hper : (m : ℝ) ∈ (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  change PowerSeries.map c P = qExpansion m f
  ext i
  refine ModularFormClass.qExpansion_coeff_unique (f := f)
    (c := fun j ↦ (PowerSeries.map c P).coeff j) hmr hper ?_ i
  intro z
  have hz := hasSum_deltaSeries_analytic (w z)
  rw [affine_cusp_qParam hm₀ ha hd hde z (w z) (hw z), ← hu] at hz
  have hf : f z = (d : ℂ)⁻¹ ^ 12 * discriminant (w z) := by
    rw [cosetSlashAsForm_apply, cosetSlash_mk]
    exact discriminantDilate_slash_affine m hm₀ γ⁻¹ δ hd w hs hden z
  rw [hf]
  have hP := (hz.rescale.expand hk).C_mul ((d : ℂ)⁻¹ ^ 12)
  have hmap : PowerSeries.map c P =
      C ((d : ℂ)⁻¹ ^ 12) * ((PowerSeries.rescale (c (u : A)) (deltaSeries ℂ)).expand k hk) := by
    dsimp only [P]
    rw [map_mul, map_pow, PowerSeries.map_C, hvInv, PowerSeries.map_expand,
      map_rescale_series, map_deltaSeries, map_pow]
  rw [hmap]
  exact hP

end NewmanParity
