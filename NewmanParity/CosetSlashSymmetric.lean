import NewmanParity.CosetSlashExpansion
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary symmetric functions of coset translates

The degree-`r` elementary symmetric function of coset translates of a
weight-`k` modular form is a level-one form of weight `kr`. Its common-period
cusp expansion is the same elementary symmetric function of the expansions.
-/

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold BigOperators

namespace NewmanParity

private noncomputable def translateSubsets (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (r : ℕ) :
    Finset (Finset (SL(2, ℤ) ⧸ Γ)) :=
  let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  Finset.univ.powersetCard r

private theorem card_of_mem_translateSubsets {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {r : ℕ} {s : Finset (SL(2, ℤ) ⧸ Γ)} (hs : s ∈ translateSubsets Γ r) : s.card = r :=
  (Finset.mem_powersetCard.mp hs).2

private noncomputable def translateSymmetricFun {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} (f : ModularForm Γ k) (r : ℕ) : ℍ → ℂ :=
  ∑ s ∈ translateSubsets Γ r, ∏ q ∈ s, cosetSlash Γ f q

private theorem translateSymmetricFun_slash {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} (f : ModularForm Γ k) (r : ℕ) (g : SL(2, ℤ)) :
    translateSymmetricFun f r ∣[k * r] g = translateSymmetricFun f r := by
  classical
  rw [translateSymmetricFun, SlashAction.sum_slash]
  calc
    _ = ∑ s ∈ translateSubsets Γ r, ∏ q ∈ s, cosetSlash Γ f (g⁻¹ • q) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [← card_of_mem_translateSubsets hs, SL_slash, prod_slash]
      have hd : |(g : GL (Fin 2) ℝ).det.val| = 1 := by simp
      simp only [hd, one_zpow, one_smul, ← SL_slash, cosetSlash_slash]
    _ = _ := by
      let e : Equiv.Perm (SL(2, ℤ) ⧸ Γ) := MulAction.toPerm g⁻¹
      let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
      have he : Finset.univ.map e.toEmbedding = (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ)) := by
        ext q
        simp
      dsimp only [translateSymmetricFun, translateSubsets]
      conv_rhs => rw [← he, Finset.powersetCard_map, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro s _
      exact (Finset.prod_map s e.toEmbedding (cosetSlash Γ f)).symm

/-- The degree-`r` elementary symmetric function of all actual slash translates. -/
noncomputable def cosetSlashSymmetric {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {k : ℤ} (f : ModularForm Γ k) (r : ℕ) : ModularForm 𝒮ℒ (k * r) where
  toFun := translateSymmetricFun f r
  slash_action_eq' _ := fun ⟨g, hg⟩ ↦ hg ▸ translateSymmetricFun_slash f r g
  holo' := by
    change MDiff (translateSymmetricFun f r)
    unfold translateSymmetricFun
    apply MDifferentiable.sum
    intro s _
    apply MDifferentiable.prod
    intro q _
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk, SL_slash]
    exact f.holo'.slash k _
  bdd_at_cusps' hc := by
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
    intro g _
    rw [translateSymmetricFun_slash]
    unfold IsBoundedAtImInfty translateSymmetricFun
    apply Asymptotics.IsBigO.sum (s := translateSubsets Γ r)
    intro s _
    apply Filter.BoundedAtFilter.prod (s := s)
    intro q _
    induction q using QuotientGroup.induction_on with | _ a =>
    rw [cosetSlash_mk]
    exact ModularFormClass.bdd_at_infty_slash f a⁻¹

private theorem qExpansion_sum_same_weight {G : Subgroup (GL (Fin 2) ℝ)}
    {ι : Type*} {h : ℝ} (hh : 0 < h) (hper : h ∈ G.strictPeriods)
    {k : ℤ} (F : ι → ModularForm G k) (s : Finset ι) :
    qExpansion h (∑ i ∈ s, (F i : ℍ → ℂ)) = ∑ i ∈ s, qExpansion h (F i) := by
  classical
  let q := ModularForm.qExpansionAddHom hh hper k
  have hx : (↑(∑ i ∈ s, F i) : ℍ → ℂ) = ∑ i ∈ s, (F i : ℍ → ℂ) := by
    ext z
    simp only [sum_apply, Finset.sum_apply]
  rw [← hx]
  exact map_sum q _ _

/-- The elementary symmetric expansion at a common strict period. -/
theorem qExpansion_cosetSlashSymmetric {Γ Λ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] [Λ.FiniteIndex] [Λ.Normal] (hΛΓ : Λ ≤ Γ)
    {h : ℝ} (hh : 0 < h) (hper : h ∈ (Λ : Subgroup (GL (Fin 2) ℝ)).strictPeriods)
    {k : ℤ} (f : ModularForm Γ k) (r : ℕ) :
    let _ : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
    qExpansion h (cosetSlashSymmetric f r) = ∑ s ∈ (Finset.univ : Finset (SL(2, ℤ) ⧸ Γ)).powersetCard r,
      ∏ q ∈ s, qExpansion h (cosetSlash _ f q) := by
  classical
  let F := cosetSlashAsForm hΛΓ f
  let G (s : (translateSubsets Γ r)) : ModularForm Λ (k * r) :=
    ModularForm.mcast ((mul_comm _ k).trans (congrArg (fun n : ℕ ↦ k * (n : ℤ))
      (card_of_mem_translateSubsets s.property)))
      (ModularForm.prodEqualWeights (s := s.val) F)
  have hG (s : translateSubsets Γ r) : (G s : ℍ → ℂ) = ∏ q ∈ s.val, cosetSlash Γ f q := by
    rfl
  have he : (cosetSlashSymmetric f r : ℍ → ℂ) =
      ∑ s ∈ (translateSubsets Γ r).attach, (G s : ℍ → ℂ) := by
    change translateSymmetricFun f r = _
    simp_rw [hG]
    exact (Finset.sum_attach (translateSubsets Γ r) (fun s ↦ ∏ q ∈ s, cosetSlash Γ f q)).symm
  rw [he, qExpansion_sum_same_weight hh hper]
  have hq (s : translateSubsets Γ r) : qExpansion h (G s) =
      ∏ q ∈ s.val, qExpansion h (cosetSlash Γ f q) := by
    rw [hG]
    exact qExpansion_prod_eq hh hper F s.val
  simp_rw [hq]
  exact Finset.sum_attach (translateSubsets Γ r)
    (fun s ↦ ∏ q ∈ s, qExpansion h (cosetSlash Γ f q))

end NewmanParity
