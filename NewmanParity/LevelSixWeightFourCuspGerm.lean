module

public import NewmanParity.LevelSixWeightFourCuspTransport
import all NewmanParity.LevelSixCuspBlockExpansion
import all NewmanParity.LevelSixWeightFourQuotient
import all NewmanParity.LevelSixWeightFourDifferential
import Mathlib.Tactic.FieldSimp

/-!
# Cusp germs of the actual determinant quotient

Every moving term vanishes at the cusp in its width-adjusted coordinate.
This is established for the exact normalized eta transport, including
noncoprime determinants; no cancellation of divergent terms is needed for
the quotient before it is multiplied by the Hauptmodul derivative.
-/

public section

open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private theorem LevelSixDeterminantCuspBlock.factorModel_zero_ne {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) : B.factorModel k 0 ≠ 0 := by
  intro h
  have hp : (∏ j : Fin B.den, B.factorModel j 0) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) h
  rw [B.prod_factorModel, zero_pow B.den_pos.ne'] at hp
  rcases lt_trichotomy B.a B.den with ha | ha | ha
  · simp [LevelSixDeterminantCuspBlock.cuspModel, ha, (Nat.sub_pos_of_lt ha).ne'] at hp
  · have hd : (B.den : ℂ) ≠ 0 := by exact_mod_cast B.den_pos.ne'
    exact hd (by simpa [LevelSixDeterminantCuspBlock.cuspModel, ha] using hp)
  · simp [LevelSixDeterminantCuspBlock.cuspModel, not_lt_of_ge ha.le, ha,
      (Nat.sub_pos_of_lt ha).ne'] at hp

/-- Each nonidentity cusp term has a holomorphic normalized germ after
factoring off `t^(max(a,D)+a−D)` in `t = exp(2πiz/D)`. This exponent is
strictly positive, regardless of the determinant's prime factors. -/
theorem LevelSixDeterminantCuspBlock.exists_analyticAt_weightFourQuotient_term {n : ℕ}
    (hn : 0 < n) (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den)
    (hk : ¬ (B.a = B.den ∧ k.val = 0)) :
    let C := ((levelSixDeterminantCuspBlockEquiv n).symm ⟨B, k⟩).coset
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ ∀ᶠ z : ℍ in atImInfty,
      let t := qParam (B.den : ℝ) (z : ℂ)
      ((n : ℂ) * (levelSixDeterminantTransportEta hn C z / levelSixWeightFourEta z)) /
          levelSixDeterminantDiagonalFactor hn C z =
        t ^ (max B.a B.den + B.a - B.den) * A t := by
  dsimp only
  let D := B.den
  let M := max B.a D
  let e := M + B.a - D
  let u := B.phase ^ k.val
  let V (t : ℂ) := u * t ^ B.a
  let W (t : ℂ) := t ^ D
  let P := levelSixWeightFourEtaProduct
  obtain ⟨H, hH, hHz⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  obtain ⟨F, hF, he⟩ := B.normalizedFactor_eventually hH hHz k
  let N (t : ℂ) := B.factorModel k t + t ^ (D + 1) * F t
  have hN : AnalyticAt ℂ N 0 := (B.analyticAt_factorModel k).fun_add
    ((analyticAt_id.fun_pow _).fun_mul hF)
  have hN₀ : N 0 ≠ 0 := by simpa [N] using B.factorModel_zero_ne k
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.fun_mul (analyticAt_id.fun_pow _)
  have hW : AnalyticAt ℂ W 0 := analyticAt_id.fun_pow _
  have hV₀ : V 0 = 0 := by simp [V, B.a_pos.ne']
  have hW₀ : W 0 = 0 := by simp [W, D, B.den_pos.ne']
  have hPV : AnalyticAt ℂ (P ∘ V) 0 :=
    (show AnalyticAt ℂ P (V 0) by rw [hV₀]; exact analyticAt_levelSixWeightFourEtaProduct).comp hV
  have hPW : AnalyticAt ℂ (P ∘ W) 0 :=
    (show AnalyticAt ℂ P (W 0) by rw [hW₀]; exact analyticAt_levelSixWeightFourEtaProduct).comp hW
  have hPW₀ : P (W 0) ≠ 0 := by simp [hW₀, P]
  let K : ℂ := (n : ℂ) * (((B.a : ℂ) / D) ^ 2) * u
  refine ⟨fun t ↦ K * P (V t) / (P (W t) * N t),
    (analyticAt_const.fun_mul hPV).fun_div (hPW.fun_mul hN) (mul_ne_zero hPW₀ hN₀), ?_⟩
  let T : ℍ → ℂ := fun z ↦ qParam (D : ℝ) (z : ℂ)
  have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hPWev : ∀ᶠ t in 𝓝 0, P (W t) ≠ 0 := hPW.continuousAt.eventually_ne hPW₀
  have hNev : ∀ᶠ t in 𝓝 0, N t ≠ 0 := hN.continuousAt.eventually_ne hN₀
  filter_upwards [he, hT hPWev, hT hNev] with z hz hPz hNz
  have hz' : T z ^ M * (levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z)) = N (T z) := by
    simpa only [LevelSixDeterminantCuspBlock.factorPole, hk, not_false_eq_true, ite_true, ite_false]
      using hz
  have ht : T z ≠ 0 := qParam_ne_zero _
  have hδ : levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) = N (T z) / T z ^ M :=
    (eq_div_iff (pow_ne_zero _ ht)).mpr ((mul_comm _ _).trans hz')
  rw [B.transportEta_eq hn, B.diagonalFactor_eq hn, levelSixWeightFourEta_eq_qParam,
    levelSixWeightFourEta_eq_qParam, B.qParam_point, ← qParam_natCast_pow _ B.den_pos.ne' z, hδ]
  change ((n : ℂ) * ((((B.a : ℂ) / D) ^ 2) * (V (T z) * P (V (T z))) /
      (W (T z) * P (W (T z))))) / (N (T z) / T z ^ M) =
    T z ^ e * (K * P (V (T z)) / (P (W (T z)) * N (T z)))
  change P (W (T z)) ≠ 0 at hPz
  change N (T z) ≠ 0 at hNz
  have hPow : T z ^ e * T z ^ D = T z ^ M * T z ^ B.a := by
    rw [← pow_add, ← pow_add]
    congr 1
    exact Nat.sub_add_cancel ((le_max_right B.a D).trans (Nat.le_add_right _ _))
  change ((n : ℂ) * ((((B.a : ℂ) / D) ^ 2) * ((u * T z ^ B.a) * P (V (T z))) /
      (T z ^ D * P (W (T z))))) / (N (T z) / T z ^ M) =
    T z ^ e * (K * P (V (T z)) / (P (W (T z)) * N (T z)))
  have hD : (D : ℂ) ≠ 0 := by exact_mod_cast B.den_pos.ne'
  dsimp only [K]
  field_simp [ht, hPz, hNz, hD]
  linear_combination (norm := ring_nf) -((n : ℂ) * (B.a : ℂ)^2 * u * P (V (T z))) * hPow

/-- The invariant determinant quotient tends to zero at the normalized
cusp, with the exact eta factor present in every moving term. -/
theorem tendsto_levelSixDeterminantWeightFourQuotient {n : ℕ} (hn : 0 < n) :
    Tendsto (levelSixDeterminantWeightFourQuotient hn) atImInfty (𝓝 0) := by
  classical
  let : Fintype (LevelSixMovingDeterminantCoset hn) := movingFintype hn
  have hterm (c : LevelSixMovingDeterminantCoset hn) : Tendsto
      (fun z : ℍ ↦ (n : ℂ) * determinantEtaRatio hn c.val z /
        levelSixDeterminantDiagonalFactor hn c.val z) atImInfty (𝓝 0) := by
    let x := (levelSixDeterminantCuspDataEquiv hn).symm c.val
    obtain ⟨y, hx⟩ := (levelSixDeterminantCuspBlockEquiv n).symm.surjective x
    obtain ⟨B, k⟩ := y
    have hc : ((levelSixDeterminantCuspBlockEquiv n).symm ⟨B, k⟩).coset = c.val := by
      rw [hx, ← levelSixDeterminantCuspDataEquiv_apply hn, Equiv.apply_symm_apply]
    have hk : ¬ (B.a = B.den ∧ k.val = 0) := by
      intro h
      apply c.property
      funext z
      rw [← hc, B.diagonalFactor_eq hn]
      exact congrFun ((B.factor_eq_zero_iff k).mpr h) z
    obtain ⟨A, hA, he⟩ := B.exists_analyticAt_weightFourQuotient_term hn k hk
    simp only [hc] at he
    let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
    have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
    have hp : (max B.a B.den + B.a - B.den) ≠ 0 := by
      have := B.a_pos
      have := le_max_right B.a B.den
      omega
    have ht := (hT.pow (max B.a B.den + B.a - B.den)).mul (hA.continuousAt.tendsto.comp hT)
    simp only [zero_pow hp, zero_mul] at ht
    change (fun z : ℍ ↦ (n : ℂ) * determinantEtaRatio hn c.val z /
      levelSixDeterminantDiagonalFactor hn c.val z) =ᶠ[atImInfty]
        (fun z ↦ T z ^ (max B.a B.den + B.a - B.den) * A (T z)) at he
    exact ht.congr' he.symm
  unfold levelSixDeterminantWeightFourQuotient
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun c _ ↦ hterm c)

end NewmanParity
