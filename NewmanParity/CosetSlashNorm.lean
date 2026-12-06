module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The coset slash norm to level one

The slash translates of a modular form at finite index are indexed by inverse
coset representatives. The full modular group permutes the factors under its
slash action, giving a level-one form with weight multiplied by the index.
-/

public section

namespace NewmanParity

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold BigOperators

variable (Γ : Subgroup SL(2, ℤ)) {k : ℤ}

/-- The slash translate indexed by a left coset, using its inverse representative. -/
@[expose] noncomputable def cosetSlash (f : ModularForm Γ k) : SL(2, ℤ) ⧸ Γ → ℍ → ℂ :=
  Quotient.lift (fun a ↦ (f : ℍ → ℂ) ∣[k] a⁻¹) (fun a b hab ↦ by
    have h : (a⁻¹ * b)⁻¹ ∈ Γ := Γ.inv_mem (QuotientGroup.leftRel_apply.mp hab)
    have hslash : (f : ℍ → ℂ) ∣[k] (a⁻¹ * b)⁻¹ = f := by
      rw [SL_slash]
      exact SlashInvariantForm.slash_action_eqn f.toSlashInvariantForm _ ⟨_, h, rfl⟩
    rw [show b⁻¹ = (a⁻¹ * b)⁻¹ * a⁻¹ by simp, SlashAction.slash_mul, hslash])

@[simp] theorem cosetSlash_mk (f : ModularForm Γ k) (a : SL(2, ℤ)) :
    cosetSlash Γ f (QuotientGroup.mk a) = (f : ℍ → ℂ) ∣[k] a⁻¹ := rfl

/-- A level-one slash permutes the coset translates. -/
theorem cosetSlash_slash (f : ModularForm Γ k) (q : SL(2, ℤ) ⧸ Γ)
    (g : SL(2, ℤ)) : cosetSlash Γ f q ∣[k] g = cosetSlash Γ f (g⁻¹ • q) := by
  induction q using QuotientGroup.induction_on with | _ a =>
  change ((f : ℍ → ℂ) ∣[k] a⁻¹) ∣[k] g =
    (f : ℍ → ℂ) ∣[k] (g⁻¹ * a)⁻¹
  rw [← SlashAction.slash_mul, mul_inv_rev, inv_inv]

private noncomputable def cosetSlashProduct [Γ.FiniteIndex] (f : ModularForm Γ k) : ℍ → ℂ :=
  ∏ᶠ q : SL(2, ℤ) ⧸ Γ, cosetSlash Γ f q

private theorem cosetSlashProduct_slash [Γ.FiniteIndex] (f : ModularForm Γ k)
    (g : SL(2, ℤ)) : cosetSlashProduct Γ f ∣[k * Γ.index] g = cosetSlashProduct Γ f := by
  classical
  let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  rw [cosetSlashProduct, finprod_eq_prod_of_fintype, Subgroup.index_eq_card,
    Nat.card_eq_fintype_card, ← Finset.card_univ, SL_slash, prod_slash]
  have hd : |(g : GL (Fin 2) ℝ).det.val| = 1 := by simp
  simp only [hd, one_zpow, one_smul, ← SL_slash, cosetSlash_slash]
  exact Equiv.prod_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (SL(2, ℤ) ⧸ Γ)) (cosetSlash Γ f)

/-- The product of all slash translates is a holomorphic level-one form whose
weight is the original weight multiplied by the subgroup index. -/
noncomputable def cosetSlashNorm [Γ.FiniteIndex] (f : ModularForm Γ k) :
    ModularForm 𝒮ℒ (k * Γ.index) where
  toFun := cosetSlashProduct Γ f
  slash_action_eq' _ := fun ⟨g, hg⟩ ↦ hg ▸ cosetSlashProduct_slash Γ f g
  holo' := by
    classical
    let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
    change MDiff (cosetSlashProduct Γ f)
    rw [cosetSlashProduct, finprod_eq_prod_of_fintype]
    refine MDifferentiable.prod fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk, SL_slash]
    exact f.holo'.slash k _
  bdd_at_cusps' hc := by
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro g _
    rw [cosetSlashProduct_slash]
    classical
    let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
    unfold IsBoundedAtImInfty
    rw [cosetSlashProduct, finprod_eq_prod_of_fintype]
    refine Filter.BoundedAtFilter.prod (s := Finset.univ) fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk]
    exact ModularFormClass.bdd_at_infty_slash f a⁻¹

/-- The norm is evaluated by multiplying all the coset slash translates. -/
theorem cosetSlashNorm_apply [Γ.FiniteIndex] (f : ModularForm Γ k) (z : ℍ) :
    cosetSlashNorm Γ f z = ∏ᶠ q : SL(2, ℤ) ⧸ Γ, cosetSlash Γ f q z := by
  classical
  let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  change cosetSlashProduct Γ f z = _
  simp only [cosetSlashProduct, finprod_eq_prod_of_fintype, Finset.prod_apply]

end NewmanParity
