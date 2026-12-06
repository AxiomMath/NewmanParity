module

public import NewmanParity.CosetSlashNorm
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp

/-!
# Cusp expansions of the coset slash norm

The translates of a form on `Γ` are modular on a normal finite-index subgroup
contained in `Γ`. At a common cusp period the norm has the product of their
actual analytic expansions.
-/

public section

namespace NewmanParity

open ModularForm UpperHalfPlane Matrix.SpecialLinearGroup Function
open scoped MatrixGroups ModularForm BigOperators Manifold

variable {Γ Λ : Subgroup SL(2, ℤ)} {k : ℤ}

/-- A translate is modular on any normal finite-index subgroup contained in the original level. -/
@[expose] noncomputable def cosetSlashAsForm [Γ.FiniteIndex] [Λ.FiniteIndex] [Λ.Normal]
    (hΛΓ : Λ ≤ Γ) (f : ModularForm Γ k) (q : SL(2, ℤ) ⧸ Γ) : ModularForm Λ k where
  toFun := cosetSlash Γ f q
  slash_action_eq' _ := by
    rintro ⟨g, hg, rfl⟩
    change cosetSlash Γ f q ∣[k] g = cosetSlash Γ f q
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk, ← SlashAction.slash_mul]
    have hmem : a⁻¹ * g * a ∈ Γ := hΛΓ (by
      simpa using (show Λ.Normal from inferInstance).conj_mem g hg a⁻¹)
    have hs : (f : ℍ → ℂ) ∣[k] (a⁻¹ * g * a) = f := by
      rw [SL_slash]
      exact SlashInvariantForm.slash_action_eqn f.toSlashInvariantForm _ ⟨_, hmem, rfl⟩
    rw [show a⁻¹ * g = (a⁻¹ * g * a) * a⁻¹ by simp [mul_assoc], SlashAction.slash_mul, hs]
  holo' := by
    change MDiff (cosetSlash Γ f q)
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk, SL_slash]
    exact f.holo'.slash k _
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro g _
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk, ← SlashAction.slash_mul]
    exact ModularFormClass.bdd_at_infty_slash f (a⁻¹ * g)

@[simp] theorem cosetSlashAsForm_apply [Γ.FiniteIndex] [Λ.FiniteIndex] [Λ.Normal]
    (hΛΓ : Λ ≤ Γ) (f : ModularForm Γ k) (q : SL(2, ℤ) ⧸ Γ) (z : ℍ) :
    cosetSlashAsForm hΛΓ f q z = cosetSlash Γ f q z := by
  rfl

/-- The common-period expansion of a finite product of modular forms. -/
theorem qExpansion_prod_eq {ι : Type*} {h : ℝ}
    (hh : 0 < h) (hper : h ∈ (Λ : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    (F : ι → ModularForm Λ k) (s : Finset ι) :
    qExpansion h (∏ i ∈ s, (F i : ℍ → ℂ)) = ∏ i ∈ s, qExpansion h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qExpansion_one]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    let P := ModularForm.prodEqualWeights (s := s) F
    have hf : (P : ℍ → ℂ) = ∏ i ∈ s, (F i : ℍ → ℂ) := rfl
    rw [← hf, ModularForm.qExpansion_mul_coe hh hper, hf, ih]

/-- At a common period the expansion is the product of the cusp expansions of
all translates. -/
theorem qExpansion_cosetSlashNorm [Γ.FiniteIndex] [Λ.FiniteIndex] [Λ.Normal]
    (hΛΓ : Λ ≤ Γ) {h : ℝ} (hh : 0 < h)
    (hper : h ∈ (Λ : Subgroup (GL (Fin 2) ℝ)).strictPeriods) (f : ModularForm Γ k) :
    qExpansion h (cosetSlashNorm Γ f) =
      ∏ᶠ q : SL(2, ℤ) ⧸ Γ, qExpansion h (cosetSlash Γ f q) := by
  classical
  let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  let F := cosetSlashAsForm hΛΓ f
  have hf (q : SL(2, ℤ) ⧸ Γ) : (F q : ℍ → ℂ) = cosetSlash Γ f q := funext fun _ ↦ rfl
  have hn : (cosetSlashNorm Γ f : ℍ → ℂ) = ∏ q, (F q : ℍ → ℂ) := by
    ext z
    simp only [cosetSlashNorm_apply, finprod_eq_prod_of_fintype, Finset.prod_apply, hf]
  rw [hn, finprod_eq_prod_of_fintype, qExpansion_prod_eq hh hper]
  simp only [hf]

/-- The common-period expansion identity at level `Γ₀(N)`, using period `N`. -/
theorem qExpansion_cosetSlashNorm_Gamma0 (N : ℕ) [NeZero N]
    (f : ModularForm (CongruenceSubgroup.Gamma0 N) k) :
    qExpansion N (cosetSlashNorm (CongruenceSubgroup.Gamma0 N) f) =
      ∏ᶠ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
        qExpansion N (cosetSlash (CongruenceSubgroup.Gamma0 N) f q) := by
  let _ := CongruenceSubgroup.Gamma_normal N
  have hpos : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  apply qExpansion_cosetSlashNorm (CongruenceSubgroup.Gamma_le_Gamma0 N) hpos
  rw [CongruenceSubgroup.strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

/-- Changing from period one to an integral multiple replaces `q` by `q^N`. -/
theorem qExpansion_nat_eq_expand {G : Subgroup (GL (Fin 2) ℝ)}
    (h₁ : 1 ∈ G.strictPeriods) (f : ModularForm G k) (N : ℕ) (hN : N ≠ 0) :
    qExpansion N f = (qExpansion 1 f).expand N hN := by
  have hpos : 0 < (N : ℝ) := by positivity
  have hper : (N : ℝ) ∈ G.strictPeriods := by
    simpa using G.strictPeriods.nsmul_mem h₁ N
  have hq (z : ℍ) : Periodic.qParam (N : ℝ) z ^ N = Periodic.qParam 1 z := by
    rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    simp only [Complex.ofReal_natCast, Complex.ofReal_one, div_one]
    field_simp
  let _ : Fact (IsCusp OnePoint.infty G) := ⟨G.isCusp_of_mem_strictPeriods one_pos h₁⟩
  ext m
  symm
  apply ModularFormClass.qExpansion_coeff_unique hpos hper (f := f) ?_ m
  intro z
  simp only [smul_eq_mul]
  let a (j : ℕ) := ((qExpansion 1 f).expand N hN).coeff j * Periodic.qParam (N : ℝ) z ^ j
  change HasSum a (f z)
  have hinj : Function.Injective (fun j : ℕ ↦ N * j) := fun i j hij ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN) hij
  have hzero (j : ℕ) (hj : j ∉ Set.range (fun i : ℕ ↦ N * i)) : a j = 0 := by
    have hd : ¬N ∣ j := fun ⟨i, hi⟩ ↦ hj ⟨i, hi.symm⟩
    simp [a, PowerSeries.coeff_expand, hd]
  apply (hinj.hasSum_iff hzero).mp
  have he : a ∘ (fun j ↦ N * j) =
      fun j ↦ (qExpansion 1 f).coeff j * Periodic.qParam 1 z ^ j := by
    funext j
    simp only [Function.comp_apply, a, PowerSeries.coeff_expand_mul, pow_mul, hq]
  rw [he]
  exact ModularForm.hasSum_qExpansion f one_pos h₁ z

end NewmanParity
