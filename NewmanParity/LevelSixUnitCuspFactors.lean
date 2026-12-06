module

public import NewmanParity.LevelSixUnitFiniteCusp
public import NewmanParity.LevelSixUnitInteriorDivisor
import all NewmanParity.LevelSixUnitFiniteCusp
import all NewmanParity.LevelSixDiagonalOrder
import Mathlib.Tactic.Ring

/-!
# The signed ordinary cusp linear factors

The three factors are units on the upper half-plane, regardless of the
sign of their exponents. At a finite cusp only its own factor contributes
a nonzero order, with exact cancellation of the local parameter power.
-/

public section

open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

/-- The signed linear factors at the three finite ordinary cusp constants. -/
@[expose] noncomputable def levelSixUnitCuspFactorProduct {n : ℕ} (hn : 0 < n)
    (z : ℍ) : ℂ :=
  ∏ i ∈ Finset.univ.erase (0 : Fin 4),
    (levelSixOrdinaryX z - levelSixOrdinaryCuspConstant i) ^ levelSixUnitFiniteOrder hn i

/-- Neither zeros nor poles of these linear factors are in the interior. -/
theorem levelSixUnitCuspFactorProduct_ne_zero {n : ℕ} (hn : 0 < n) (z : ℍ) :
    levelSixUnitCuspFactorProduct hn z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact zpow_ne_zero _ (levelSixOrdinaryX_sub_cuspConstant_ne_zero i (Finset.ne_of_mem_erase hi) z)

/-- The signed cusp product is holomorphic everywhere in the interior. -/
theorem analyticAt_levelSixUnitCuspFactorProduct {n : ℕ} (hn : 0 < n) (z : ℍ) :
    AnalyticAt ℂ (levelSixUnitCuspFactorProduct hn ∘ ofComplex) (z : ℂ) := by
  let X := levelSixOrdinaryX ∘ ofComplex
  let f (i : Fin 4) (w : ℂ) := (X w - levelSixOrdinaryCuspConstant i) ^ levelSixUnitFiniteOrder hn i
  change AnalyticAt ℂ (fun w ↦ ∏ i ∈ Finset.univ.erase (0 : Fin 4), f i w) (z : ℂ)
  apply (analyticAt_finset_prod_and_order _ f _ ?_).1
  intro i hi
  have hX := analyticAt_levelSixOrdinaryX z
  exact (hX.fun_sub analyticAt_const).fun_zpow (by
    simpa only [X, Function.comp_apply, ofComplex_apply] using
      levelSixOrdinaryX_sub_cuspConstant_ne_zero i (Finset.ne_of_mem_erase hi) z)

/-- Removing the signed local parameter power gives a nonzero leading term
for the product of the three linear cusp factors. -/
theorem exists_tendsto_levelSixUnitCuspFactorProduct_finite_normalized {n : ℕ}
    (hn : 0 < n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z : ℍ ↦
      qParam 1 (z : ℂ) ^ (-levelSixUnitFiniteOrder hn i) *
        levelSixUnitCuspFactorProduct hn (levelSixOrdinaryCuspChart i z)) atImInfty (𝓝 a) := by
  let S := Finset.univ.erase (0 : Fin 4)
  let c := levelSixOrdinaryCuspConstant
  let v := levelSixUnitFiniteOrder hn
  let f (j : Fin 4) (z : ℍ) := (levelSixOrdinaryX (levelSixOrdinaryCuspChart i z) - c j) ^ v j
  let b (j : Fin 4) := (c i - c j) ^ v j
  have hmem : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  have hb {j : Fin 4} (hj : j ∈ S.erase i) : c i - c j ≠ 0 := by
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr (cuspConstant_ne hi (Finset.ne_of_mem_erase hjs) hji.symm)
  have ht : Tendsto (fun z ↦ ∏ j ∈ S.erase i, f j z) atImInfty (𝓝 (∏ j ∈ S.erase i, b j)) :=
    tendsto_prod _ _ _ fun j hj ↦
      ((tendsto_levelSixOrdinaryCuspChart i hi).sub_const (c j)).zpow₀ (v j) (Or.inl (hb hj))
  have h0 := levelSixOrdinaryCuspSlope_ne_zero hi
  have hI := (tendsto_levelSixOrdinaryCuspChart_sub_const_div i hi).zpow₀ (v i) (Or.inl h0)
  refine ⟨(levelSixOrdinaryCuspSlope i) ^ v i * ∏ j ∈ S.erase i, b j,
    mul_ne_zero (zpow_ne_zero _ h0) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      zpow_ne_zero _ (hb hj)), ?_⟩
  apply (hI.mul ht).congr'
  filter_upwards with z
  change ((levelSixOrdinaryX (levelSixOrdinaryCuspChart i z) - c i) / qParam 1 (z : ℂ)) ^
    v i * (∏ j ∈ S.erase i, f j z) = qParam 1 (z : ℂ) ^ (-v i) * ∏ j ∈ S, f j z
  rw [← Finset.mul_prod_erase S (fun j ↦ f j z) hmem, div_zpow, zpow_neg, div_eq_mul_inv]
  unfold f
  ring

end NewmanParity
