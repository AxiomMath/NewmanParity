module

public import NewmanParity.CosetSlashExpansion
public import NewmanParity.LevelOneSturm
public import NewmanParity.PrimitivePowerSeries

/-!
# Sturm transfer under bounded denominators at the cusps

Each translate is rescaled to have primitive coefficients. The product still
comes from a level-one form and its order after reduction is at least that of
the identity translate. The arithmetic assertion that bounded denominators
exist is an input to this transfer.
-/

public section

namespace NewmanParity

open ModularForm UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups BigOperators ENat ModularForm

/-- An integral lift at a common period descends along the power substitution. -/
theorem exists_lift_of_map_eq_expand {A : Type*} [CommRing A] {c : A →+* ℂ}
    (hc : Function.Injective c) {N : ℕ} (hN : N ≠ 0) {P : PowerSeries A} {T : PowerSeries ℂ}
    (hP : PowerSeries.map c P = T.expand N hN) :
    ∃ Q : PowerSeries A, PowerSeries.map c Q = T ∧ Q.expand N hN = P := by
  let Q := PowerSeries.mk fun n ↦ P.coeff (N * n)
  have hQ : PowerSeries.map c Q = T := by
    ext n
    have hh := congrArg (PowerSeries.coeff (N * n)) hP
    simpa [Q] using hh
  refine ⟨Q, hQ, PowerSeries.map_injective c hc ?_⟩
  rw [PowerSeries.map_expand, hQ, hP]

private theorem exists_primitive_lift_of_smul {A : Type*} [CommRing A] [IsDomain A]
    [IsPrincipalIdealRing A] {c : A →+* ℂ} (hc : Function.Injective c) {T : PowerSeries ℂ}
    (hT : T ≠ 0) (h : ∃ b : ℂ, b ≠ 0 ∧ ∃ F : PowerSeries A, PowerSeries.map c F = b • T) :
    ∃ (s : ℂ) (G : PowerSeries A), PowerSeries.map c G = s • T ∧
      Ideal.span (Set.range fun n : ℕ ↦ G.coeff n) = ⊤ := by
  obtain ⟨b, hb, F, hF⟩ := h
  have hFne : F ≠ 0 := by
    intro h0
    exact smul_ne_zero hb hT (by simpa [h0] using hF.symm)
  obtain ⟨a, G, ha, hfac, hG⟩ := exists_primitive_powerSeries_factor hFne
  have hca : c a ≠ 0 := fun hz ↦ ha (hc (hz.trans (map_zero c).symm))
  refine ⟨(c a)⁻¹ * b, G, ?_, hG⟩
  rw [hfac, map_mul, PowerSeries.map_C, ← PowerSeries.smul_eq_C_mul] at hF
  rw [← smul_smul, ← hF, smul_smul, inv_mul_cancel₀ hca, one_smul]

private theorem qExpansion_cosetSlash_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    {f : ModularForm (CongruenceSubgroup.Gamma0 N) k} (hf : f ≠ 0)
    (q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :
    qExpansion N (cosetSlash (CongruenceSubgroup.Gamma0 N) f q) ≠ 0 := by
  let _ := CongruenceSubgroup.Gamma_normal N
  have hpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hper : (N : ℝ) ∈ (CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have hΛΓ := CongruenceSubgroup.Gamma_le_Gamma0 N
  intro hz
  change qExpansion N (cosetSlashAsForm hΛΓ f q) = 0 at hz
  have hfun : cosetSlash (CongruenceSubgroup.Gamma0 N) f q = 0 := by
    have he := (ModularForm.qExpansion_eq_zero_iff hpos hper _).mp hz
    exact congrArg (fun g : ModularForm (CongruenceSubgroup.Gamma N) k ↦ (g : ℍ → ℂ)) he
  induction q using QuotientGroup.induction_on with | _ a =>
  rw [cosetSlash_mk] at hfun
  apply hf
  have he := congrArg (fun g : ℍ → ℂ ↦ g ∣[k] a) hfun
  rw [← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one] at he
  exact DFunLike.coe_injective (by simpa using he)

/-- Modulo a residue-domain map, the `Γ₀(N)` Sturm bound follows from
bounded denominators over a common principal ideal domain at the cusps.
The input at infinity has integral coefficients in that domain. -/
theorem sturm_bound_reduction_Gamma0_of_bounded_denominators {A K : Type*}
    [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing K] [IsDomain K]
    (c : A →+* ℂ) (hc : Function.Injective c) (ρ : A →+* K)
    (N : ℕ) [NeZero N] {k : ℕ} (f : ModularForm (CongruenceSubgroup.Gamma0 N) (k : ℤ))
    (F : PowerSeries A) (hF : PowerSeries.map c F = qExpansion 1 f)
    (hbounded : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
      ∃ b : ℂ, b ≠ 0 ∧ ∃ P : PowerSeries A,
        PowerSeries.map c P = b • qExpansion N (cosetSlash (CongruenceSubgroup.Gamma0 N) f q))
    (hord : (↑((k * (CongruenceSubgroup.Gamma0 N).index) / 12) : ℕ∞) <
      (PowerSeries.map ρ F).order) : PowerSeries.map ρ F = 0 := by
  classical
  by_contra hred
  let Γ := CongruenceSubgroup.Gamma0 N
  let ι := SL(2, ℤ) ⧸ Γ
  let _ : Fintype ι := Fintype.ofFinite ι
  let q₀ : ι := QuotientGroup.mk (1 : SL(2, ℤ))
  let hN : N ≠ 0 := NeZero.ne N
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hf : f ≠ 0 := by
    intro hz
    have he : F = 0 := PowerSeries.map_injective c hc (by simpa [hz, qExpansion_zero] using hF)
    exact hred (by simp [he])
  have hΓ1 : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  have h₀ : PowerSeries.map c (F.expand N hN) = qExpansion N (cosetSlash Γ f q₀) := by
    rw [PowerSeries.map_expand, hF, ← qExpansion_nat_eq_expand hΓ1 f N hN]
    simp [q₀]
  have hlocal (q : ι) : ∃ (s : ℂ) (G : PowerSeries A),
      PowerSeries.map c G = s • qExpansion N (cosetSlash Γ f q) ∧
      PowerSeries.map ρ G ≠ 0 ∧ (q = q₀ → G = F.expand N hN) := by
    by_cases hq : q = q₀
    · subst q
      refine ⟨1, F.expand N hN, by simpa using h₀, ?_, fun _ ↦ rfl⟩
      rw [PowerSeries.map_expand]
      intro hz
      apply hred
      ext n
      have he := congrArg (PowerSeries.coeff (N * n)) hz
      simpa using he
    · obtain ⟨s, G, hG, hprim⟩ := exists_primitive_lift_of_smul hc
        (qExpansion_cosetSlash_ne_zero hf q) (hbounded q)
      exact ⟨s, G, hG, map_ne_zero_of_primitive_powerSeries ρ hprim, fun h ↦ (hq h).elim⟩
  choose s G hG hGne hG₀ using hlocal
  let P : PowerSeries A := ∏ q : ι, G q
  let g := (∏ q : ι, s q) • cosetSlashNorm Γ f
  have hnorm : qExpansion N (cosetSlashNorm Γ f) =
      ∏ q : ι, qExpansion N (cosetSlash Γ f q) :=
    (qExpansion_cosetSlashNorm_Gamma0 N f).trans (finprod_eq_prod_of_fintype _)
  have hgN : PowerSeries.map c P = qExpansion N g := by
    have hSL : (N : ℝ) ∈ (𝒮ℒ).strictPeriods := by
      simpa using (𝒮ℒ).strictPeriods.nsmul_mem one_mem_strictPeriods_SL N
    have hpos : 0 < (N : ℝ) := by exact_mod_cast hNpos
    rw [show g = (∏ q : ι, s q) • cosetSlashNorm Γ f from rfl, FunLike.coe_smul,
      ModularForm.qExpansion_smul hpos hSL, hnorm, PowerSeries.smul_eq_C_mul, map_prod]
    simp only [map_prod, hG, PowerSeries.smul_eq_C_mul, Finset.prod_mul_distrib]
  have hgNe : PowerSeries.map ρ P ≠ 0 := by
    simpa only [P, map_prod] using Finset.prod_ne_zero_iff.mpr fun q _ ↦ hGne q
  rw [qExpansion_nat_eq_expand one_mem_strictPeriods_SL g N hN] at hgN
  obtain ⟨Q, hQ, hQexp⟩ := exists_lift_of_map_eq_expand hc hN hgN
  have hQr : PowerSeries.map ρ Q ≠ 0 := by
    intro hz
    apply hgNe
    rw [← hQexp, PowerSeries.map_expand, hz, map_zero]
  have hord₀ : N • (PowerSeries.map ρ F).order ≤ N • (PowerSeries.map ρ Q).order := by
    have hprod : PowerSeries.map ρ P =
        PowerSeries.map ρ (G q₀) * ∏ q ∈ Finset.univ.erase q₀, PowerSeries.map ρ (G q) := by
      rw [show P = ∏ q : ι, G q from rfl, map_prod]
      exact (Finset.mul_prod_erase Finset.univ (fun q : ι ↦ PowerSeries.map ρ (G q))
        (Finset.mem_univ q₀)).symm
    have hle := PowerSeries.le_order_mul (PowerSeries.map ρ (G q₀))
      (∏ q ∈ Finset.univ.erase q₀, PowerSeries.map ρ (G q))
    rw [← hprod, hG₀ q₀ rfl, ← hQexp, PowerSeries.map_expand, PowerSeries.map_expand,
      PowerSeries.order_expand, PowerSeries.order_expand] at hle
    exact le_self_add.trans hle
  have hle : (PowerSeries.map ρ F).order ≤ (PowerSeries.map ρ Q).order := by
    have hfinF := ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hred)
    have hfinQ := ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hQr)
    rw [← hfinF, ← hfinQ]
    rw [← hfinF, ← hfinQ, nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul] at hord₀
    exact_mod_cast Nat.le_of_mul_le_mul_left (by exact_mod_cast hord₀) hNpos
  apply hQr
  refine sturm_bound_reduction_levelOne c hc ρ g Q hQ ?_
  rw [← Int.natCast_mul, Int.toNat_natCast]
  exact hord.trans_le hle

end NewmanParity
