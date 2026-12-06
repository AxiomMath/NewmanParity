module

public import NewmanParity.LevelSixUnitCuspCharts
import all NewmanParity.LevelSixCuspBlockExpansion
import all NewmanParity.LevelSixDiagonalCuspExpansion
import all NewmanParity.LevelSixDiagonalCuspBlocks
import Mathlib.Tactic.FieldSimp

/-!
# Width-one blocks of the ordinary diagonal product

At the pole cusp, the ordinary and extended coordinates differ by a
constant plus a term tending to zero. On a full block of differences the
constant cancels. After the same block normalization, the difference
of the two products is therefore negligible even relative to `q`.
-/

public section

open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private theorem tendsto_levelSixAnalyticJ_sub_pole :
    Tendsto (fun z : ℍ ↦ levelSixAnalyticJ z - (qParam 1 (z : ℂ))⁻¹) atImInfty (𝓝 0) := by
  apply cuspJet_cuspQ_mul_J.congr'
  filter_upwards with z
  rw [sub_div, mul_div_cancel_left₀ _ (cuspQ_ne_zero z), one_div]
  rfl

private theorem tendsto_ordinaryX_sub_extendedJ :
    Tendsto (fun z : ℍ ↦ levelSixOrdinaryX z - levelSixAnalyticJ z) atImInfty (𝓝 (1 / 2)) := by
  have h := tendsto_levelSixOrdinaryX_sub_pole.sub tendsto_levelSixAnalyticJ_sub_pole
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with z
  ring

private theorem tendsto_prod_diff_div {ι : Type*} (s : Finset ι)
    {F G : ι → ℍ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (F i) atImInfty (𝓝 (l i)))
    (hg : ∀ i ∈ s, Tendsto (G i) atImInfty (𝓝 (l i)))
    (hfg : ∀ i ∈ s, Tendsto (fun z ↦ (F i z - G i z) / cuspQ z) atImInfty (𝓝 0)) :
    Tendsto (fun z ↦ ((∏ i ∈ s, F i z) - ∏ i ∈ s, G i z) / cuspQ z) atImInfty (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hS : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ Finset.mem_insert_of_mem hi
    have hs := ih (fun i hi ↦ hf i (hS i hi)) (fun i hi ↦ hg i (hS i hi))
      (fun i hi ↦ hfg i (hS i hi))
    have hP : Tendsto (fun z ↦ ∏ i ∈ s, G i z) atImInfty (𝓝 (∏ i ∈ s, l i)) :=
      tendsto_finsetProd _ fun i hi ↦ hg i (hS i hi)
    have hh := ((hf a (Finset.mem_insert_self a s)).mul hs).add
      ((hfg a (Finset.mem_insert_self a s)).mul hP)
    simp only [mul_zero, zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards with z
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    ring

namespace LevelSixDeterminantCuspBlock

variable {n : ℕ} (B : LevelSixDeterminantCuspBlock n)

private noncomputable def branchQ (z : ℍ) : ℂ := qParam (B.den : ℝ) (z : ℂ)

private theorem branchQ_tendsto : Tendsto B.branchQ atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)

private theorem branchQ_pow (z : ℍ) : B.branchQ z ^ B.den = cuspQ z :=
  qParam_natCast_pow _ B.den_pos.ne' z

private noncomputable def widthOneFactorX (k : Fin B.den) (z : ℍ) : ℂ :=
  B.branchQ z ^ max B.a B.den * (levelSixOrdinaryX z - levelSixOrdinaryX (B.point k z))

private noncomputable def widthOneFactorJ (k : Fin B.den) (z : ℍ) : ℂ :=
  B.branchQ z ^ max B.a B.den * (levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z))

private theorem tendsto_widthOneFactorJ (hne : B.a ≠ B.den) (k : Fin B.den) :
    Tendsto (B.widthOneFactorJ k) atImInfty (𝓝 (B.factorModel k 0)) := by
  obtain ⟨A, hA, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  obtain ⟨G, hG, hg⟩ := B.normalizedFactor_eventually hA he k
  have h := ((B.analyticAt_factorModel k).continuousAt.tendsto.comp B.branchQ_tendsto).add
    ((B.branchQ_tendsto.pow (B.den + 1)).mul (hG.continuousAt.tendsto.comp B.branchQ_tendsto))
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hg] with z hz
  simpa only [factorPole, widthOneFactorJ, branchQ, Function.comp_apply, hne, false_and, not_false_eq_true,
    ite_true, ite_false] using hz.symm

private theorem tendsto_widthOneFactor_diff_div (k : Fin B.den) :
    Tendsto (fun z ↦ (B.widthOneFactorX k z - B.widthOneFactorJ k z) / cuspQ z)
      atImInfty (𝓝 0) := by
  have hD := tendsto_ordinaryX_sub_extendedJ.sub
    (tendsto_ordinaryX_sub_extendedJ.comp (B.tendsto_point k))
  simp only [sub_self] at hD
  have h := (B.branchQ_tendsto.pow (max B.a B.den - B.den)).mul hD
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards with z
  change B.branchQ z ^ (max B.a B.den - B.den) *
      ((levelSixOrdinaryX z - levelSixAnalyticJ z) -
        (levelSixOrdinaryX (B.point k z) - levelSixAnalyticJ (B.point k z))) = _
  apply (eq_div_iff (cuspQ_ne_zero z)).mpr
  rw [widthOneFactorX, widthOneFactorJ, ← B.branchQ_pow z]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (le_max_right ..)]
  ring

private theorem tendsto_widthOneFactorX (hne : B.a ≠ B.den) (k : Fin B.den) :
    Tendsto (B.widthOneFactorX k) atImInfty (𝓝 (B.factorModel k 0)) := by
  have h := (B.tendsto_widthOneFactorJ hne k).add
    (cuspQ_tendsto.mul (B.tendsto_widthOneFactor_diff_div k))
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards with z
  rw [mul_div_cancel₀ _ (cuspQ_ne_zero z), add_sub_cancel]

/-- The ordinary normalized width-one block has exactly the established
extended block's leading and linear terms; no identity phase survives
when the affine numerator and denominator are unequal. -/
theorem tendsto_ordinaryWidthOneBlock_sub_leading_div (hne : B.a ≠ B.den) :
    Tendsto (fun z : ℍ ↦
      (qParam 1 (z : ℂ) ^ max B.a B.den *
        (∏ k : Fin B.den, (levelSixOrdinaryX z - levelSixOrdinaryX (B.point k z))) -
        B.cuspLeading) / qParam 1 (z : ℂ)) atImInfty (𝓝 B.cuspLinear) := by
  have hdiff := tendsto_prod_diff_div Finset.univ
    (fun k _ ↦ B.tendsto_widthOneFactorX hne k) (fun k _ ↦ B.tendsto_widthOneFactorJ hne k)
    (fun k _ ↦ B.tendsto_widthOneFactor_diff_div k)
  have h := B.tendsto_normalizedProduct_sub_leading_div.add hdiff
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with z
  have hpow : (∏ _ : Fin B.den, B.branchQ z ^ max B.a B.den) =
      cuspQ z ^ max B.a B.den := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul,
      B.branchQ_pow]
  change (cuspQ z ^ B.poleOrder * B.reducedProduct z - B.cuspLeading) / cuspQ z +
    ((∏ k : Fin B.den, B.widthOneFactorX k z) - ∏ k : Fin B.den, B.widthOneFactorJ k z) / cuspQ z = _
  simp only [reducedProduct, poleOrder, hne, false_and, not_false_eq_true, ite_true, ite_false,
    widthOneFactorX, widthOneFactorJ, Finset.prod_mul_distrib, hpow, cuspQ]
  ring

end LevelSixDeterminantCuspBlock

end NewmanParity
