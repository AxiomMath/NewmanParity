module

public import NewmanParity.LevelSixUnitInteriorDivisor
public import NewmanParity.LevelSixUnitInfinityArithmetic
public import NewmanParity.LevelSixUnitCuspFactors
import all NewmanParity.LevelSixUnitFiniteCusp
import all NewmanParity.LevelSixUnitTraceCounts
import all NewmanParity.LevelSixUnitMobiusTransport
import all NewmanParity.LevelSixUnitCuspCharts
import all NewmanParity.LevelSixUnitInteriorDivisor
import all NewmanParity.LevelSixUnitFixedPoints
import all NewmanParity.LevelSixDiagonalCuspExpansion
import all NewmanParity.LevelSixOrdinaryEta
import all NewmanParity.EtaCusps

/-!
# Residual ordinary divisor after removing interior zeros

The local quotient by the actual interior polynomial is invariant under
`Γ₀(6)`, including at its removed zeros. The first jet of that polynomial
at infinity counts all signed, oriented interior orbits.
-/

public section

open Filter Topology UpperHalfPlane Function.Periodic Polynomial ModularGroup
open scoped BigOperators Manifold MatrixGroups

namespace NewmanParity

private theorem tendsto_ofComplex_coe (z : ℍ) :
    Tendsto ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
  rw [UpperHalfPlane.isEmbedding_coe.isInducing.tendsto_nhds_iff]
  apply tendsto_id.congr'
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  exact congrArg UpperHalfPlane.coe (ofComplex_apply (⟨w, hw⟩ : ℍ)).symm

private theorem interiorPolynomial_eval_eq_prod {n : ℕ} (x : ℂ) :
    letI := finite_levelSixUnitFixedOrbit n
    letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
    (levelSixUnitInteriorPolynomial n).eval x =
      ∏ Q : LevelSixUnitFixedOrbit n, (x - levelSixUnitFixedOrbitValue Q) := by
  simp only [levelSixUnitInteriorPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

private theorem interiorPolynomial_eval_cusp_ne_zero {n : ℕ} {i : Fin 4} (hi : i ≠ 0) :
    (levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryCuspConstant i) ≠ 0 := by
  classical
  let := finite_levelSixUnitFixedOrbit n
  let : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  rw [interiorPolynomial_eval_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨I, β, Q⟩ _
  induction Q using Quotient.inductionOn with
  | h Q =>
    change levelSixOrdinaryCuspConstant i -
      levelSixOrientedCMOrbitX I.discriminant_pos β.val ⟦Q⟧ ≠ 0
    rw [levelSixOrientedCMOrbitX_mk, ← neg_sub]
    exact neg_ne_zero.mpr (levelSixOrdinaryX_sub_cuspConstant_ne_zero i hi _)

private theorem interiorPolynomial_eventually_ne_zero {n : ℕ} (z : ℍ) :
    ∀ᶠ w : ℂ in 𝓝[≠] (z : ℂ),
      (levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX (ofComplex w)) ≠ 0 := by
  classical
  let := finite_levelSixUnitFixedOrbit n
  let : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  have hX := (analyticAt_levelSixOrdinaryX z).differentiableAt.hasDerivAt
  have hQ := eventually_all.mpr (fun Q : LevelSixUnitFixedOrbit n ↦
    hX.eventually_ne (deriv_levelSixOrdinaryX_ne_zero z) (c := levelSixUnitFixedOrbitValue Q))
  filter_upwards [hQ] with w hw
  rw [interiorPolynomial_eval_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun Q _ ↦ sub_ne_zero.mpr (hw Q)

private theorem interiorQuotient_gamma0 {n : ℕ} {hn : 0 < n} {U : ℍ → ℂ}
    (hU : ∀ z : ℍ, AnalyticAt ℂ (U ∘ ofComplex) (z : ℂ))
    (hfac : ∀ z, levelSixUnitDeterminantProduct hn z =
      (levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX z) * U z)
    (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) : U ((g : SL(2, ℤ)) • z) = U z := by
  have hm : MDiff U := mdifferentiable_iff.mpr (fun w hw ↦
    (hU (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt)
  have hg : Continuous (fun z : ℍ ↦ (g : SL(2, ℤ)) • z) := by
    change Continuous (fun z : ℍ ↦ (((g : SL(2, ℤ)) : SL(2, ℝ))) • z)
    exact continuous_const_smul _
  have hG := ((hm.continuous.comp hg).continuousAt (x := z)).tendsto.comp
    (tendsto_ofComplex_coe z)
  have hZ := (hm.continuous.continuousAt (x := z)).tendsto.comp (tendsto_ofComplex_coe z)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (z : ℂ))
    (hG.mono_left nhdsWithin_le_nhds) (hZ.mono_left nhdsWithin_le_nhds)
  filter_upwards [interiorPolynomial_eventually_ne_zero (n := n) z] with w hw
  let v := ofComplex w
  change U ((g : SL(2, ℤ)) • v) = U v
  have hdiv : (6 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hx : levelSixOrdinaryX ((g : SL(2, ℤ)) • v) = levelSixOrdinaryX v := by
    unfold levelSixOrdinaryX
    rw [levelSixOrdinaryEta_smul _ hdiv]
  apply mul_left_cancel₀ hw
  calc
    _ = levelSixUnitDeterminantProduct hn ((g : SL(2, ℤ)) • v) := by rw [hfac, hx]
    _ = levelSixUnitDeterminantProduct hn v := levelSixUnitDeterminantProduct_gamma0 hn g v
    _ = _ := hfac v

private theorem ordinaryFactorJet (c : ℂ) :
    CuspJet (fun z : ℍ ↦ cuspQ z * (levelSixOrdinaryX z - c)) 1 (1 / 2 - c) := by
  apply (tendsto_levelSixOrdinaryX_sub_pole.sub_const c).congr'
  filter_upwards with z
  dsimp only [cuspQ]
  field_simp [qParam_ne_zero _]
  ring

private theorem interiorPolynomial_jet (n : ℕ) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ (levelSixUnitInteriorPolynomial n).natDegree *
      (levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX z)) 1
      ((levelSixUnitInteriorPolynomial n).natDegree / 2 +
        (levelSixUnitInteriorPolynomial n).nextCoeff) := by
  classical
  let := finite_levelSixUnitFixedOrbit n
  let : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  rw [natDegree_levelSixUnitInteriorPolynomial, nextCoeff_levelSixUnitInteriorPolynomial,
    Nat.card_eq_fintype_card]
  have h := CuspJet.prod_of_leading_one Finset.univ _ _
    (fun (Q : LevelSixUnitFixedOrbit n) _ ↦ ordinaryFactorJet (levelSixUnitFixedOrbitValue Q))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  convert h using 1
  · funext z
    rw [interiorPolynomial_eval_eq_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  · ring

private theorem CuspJet.inv_one {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 1 b) :
    CuspJet (fun z ↦ (f z)⁻¹) 1 (-b) := by
  have hs := h.tendsto
  change Tendsto _ atImInfty (𝓝 b) at h
  have ht := h.neg.div hs one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hs.eventually_ne one_ne_zero] with z hz
  change (-((f z - 1) / cuspQ z)) / f z = ((f z)⁻¹ - 1) / cuspQ z
  field_simp [hz, cuspQ_ne_zero z]
  ring

private theorem CuspJet.zpow_one {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 1 b) (v : ℤ) :
    CuspJet (fun z ↦ f z ^ v) 1 ((v : ℂ) * b) := by
  cases v with
  | ofNat n => simpa using h.fun_pow n
  | negSucc n =>
    have h' : CuspJet (fun z ↦ f z ^ (n + 1)) 1 ((↑(n + 1) : ℂ) * b) := by
      simpa using h.fun_pow (n + 1)
    simpa only [zpow_negSucc, Int.cast_negSucc, Nat.cast_succ, neg_mul] using h'.inv_one

private def finiteCuspIndices : Finset (Fin 4) := Finset.univ.erase 0

private theorem prod_zpow_eq_zpow_sum_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {q : ℂ} (hq : q ≠ 0) : ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]

private theorem cuspFactorProduct_jet {n : ℕ} (hn : 0 < n) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ (∑ i ∈ finiteCuspIndices, levelSixUnitFiniteOrder hn i) *
      levelSixUnitCuspFactorProduct hn z) 1
      (∑ i ∈ finiteCuspIndices,
        (levelSixUnitFiniteOrder hn i : ℂ) * (1 / 2 - levelSixOrdinaryCuspConstant i)) := by
  apply (CuspJet.prod_of_leading_one finiteCuspIndices _ _ fun i _ ↦
    (ordinaryFactorJet (levelSixOrdinaryCuspConstant i)).zpow_one _).congr
  intro z
  simp only [mul_zpow, Finset.prod_mul_distrib,
    prod_zpow_eq_zpow_sum_of_ne_zero _ _ (cuspQ_ne_zero z),
    levelSixUnitCuspFactorProduct, finiteCuspIndices]

private theorem normalizedInteriorCuspProduct_jet {n : ℕ} (hn : 0 < n) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ ((levelSixUnitInteriorPolynomial n).natDegree +
      ∑ i ∈ finiteCuspIndices, levelSixUnitFiniteOrder hn i : ℤ) *
      ((levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX z) *
        levelSixUnitCuspFactorProduct hn z)) 1
      ((levelSixUnitInteriorPolynomial n).natDegree / 2 +
        (levelSixUnitInteriorPolynomial n).nextCoeff + ∑ i ∈ finiteCuspIndices,
          (levelSixUnitFiniteOrder hn i : ℂ) * (1 / 2 - levelSixOrdinaryCuspConstant i)) := by
  have h := (interiorPolynomial_jet n).fun_mul (cuspFactorProduct_jet hn)
  simp only [one_mul, mul_one] at h
  apply h.congr
  intro z
  rw [zpow_add₀ (cuspQ_ne_zero z), zpow_natCast]
  ring

private theorem q_zpow_tendsto_zero {k : ℤ} (hk : 0 < k) :
    Tendsto (fun z : ℍ ↦ cuspQ z ^ k) atImInfty (𝓝 0) := by
  have h := cuspQ_tendsto.zpow₀ k (Or.inr hk.le)
  rwa [zero_zpow _ hk.ne'] at h

private theorem const_of_bounded_ordinary_charts (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, ∃ a : ℂ, Tendsto (fun z ↦ f (levelSixOrdinaryCuspChart i z))
      atImInfty (𝓝 a)) : ∃ a : ℂ, f = Function.const ℍ a := by
  apply constant_of_levelSix_cusps f hf hΓ
  intro i
  obtain ⟨a, ha⟩ := hrep i
  have h := ha.comp (tendsto_pos_real_smul_atImInfty
    (inverseCuspWidth (levelSixCuspWidth i) (levelSixCuspWidth_pos i)))
  simp_rw [Function.comp_def, ← cuspRepresentative_eq_ordinaryChart] at h
  have hbd := h.norm.eventually (eventually_lt_nhds (lt_add_one ‖a‖))
  rw [atImInfty, eventually_comap, eventually_atTop] at hbd
  obtain ⟨H, hH⟩ := hbd
  exact isBoundedAtImInfty_iff.mpr ⟨‖a‖ + 1, H, fun z hz ↦ (hH z.im hz z rfl).le⟩

private theorem const_of_signed_cusp_order {R : ℍ → ℂ} (hR : ∀ z, R z ≠ 0)
    (hRa : ∀ z : ℍ, AnalyticAt ℂ (R ∘ ofComplex) (z : ℂ))
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, R (g • z) = R z)
    (hfin : ∀ (i : Fin 4), i ≠ 0 → ∃ a : ℂ, a ≠ 0 ∧
      Tendsto (fun z ↦ R (levelSixOrdinaryCuspChart i z)) atImInfty (𝓝 a))
    {k : ℤ} {L : ℂ} (hL : L ≠ 0)
    (hInf : Tendsto (fun z : ℍ ↦ cuspQ z ^ k * R z) atImInfty (𝓝 L)) :
    k = 0 ∧ R = Function.const ℍ L := by
  have hm : MDiff R := mdifferentiable_iff.mpr fun w hw ↦
    (hRa (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt
  have hinv (z : ℍ) : AnalyticAt ℂ ((fun w : ℍ ↦ (R w)⁻¹) ∘ ofComplex) (z : ℂ) :=
    (hRa z).fun_inv (by simpa only [Function.comp_apply, ofComplex_apply] using hR z)
  have hmI : MDiff (fun z : ℍ ↦ (R z)⁻¹) := mdifferentiable_iff.mpr fun w hw ↦
    (hinv (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt
  have hchart₀ : levelSixOrdinaryCuspChart 0 = id := rfl
  have hnotpos (hk : 0 < k) : False := by
    -- The inverse is bounded and tends to zero at infinity.
    have hinfI : Tendsto (fun z : ℍ ↦ (R z)⁻¹) atImInfty (𝓝 0) := by
      have h := (q_zpow_tendsto_zero hk).div hInf hL
      rw [zero_div] at h
      apply h.congr'
      filter_upwards with z
      change cuspQ z ^ k / (cuspQ z ^ k * R z) = (R z)⁻¹
      rw [div_mul_eq_div_div, div_self (zpow_ne_zero _ (cuspQ_ne_zero z)), one_div]
    obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts (fun z ↦ (R z)⁻¹) hmI
      (fun g hg z ↦ congrArg Inv.inv (hΓ g hg z)) (fun i ↦ by
        by_cases hi : i = 0
        · subst i
          simpa only [hchart₀, id_eq] using Exists.intro 0 hinfI
        · obtain ⟨b, hb, hbi⟩ := hfin i hi
          exact ⟨b⁻¹, hbi.inv₀ hb⟩)
    have hz := tendsto_nhds_unique (ha ▸ hinfI) (tendsto_const_nhds (x := a))
    exact (inv_ne_zero (hR UpperHalfPlane.I)) ((congrFun ha UpperHalfPlane.I).trans hz.symm)
  have hnotneg (hk : k < 0) : False := by
    -- The quotient itself is bounded and tends to zero at infinity.
    have hR₀ : Tendsto R atImInfty (𝓝 0) := by
      have h := (q_zpow_tendsto_zero (neg_pos.mpr hk)).mul hInf
      rw [zero_mul] at h
      apply h.congr'
      filter_upwards with z
      rw [← mul_assoc, ← zpow_add₀ (cuspQ_ne_zero z), neg_add_cancel, zpow_zero, one_mul]
    obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts R hm hΓ (fun i ↦ by
      by_cases hi : i = 0
      · subst i
        exact ⟨0, by simpa only [hchart₀, id_eq] using hR₀⟩
      · obtain ⟨b, _, hb⟩ := hfin i hi
        exact ⟨b, hb⟩)
    have hz := tendsto_nhds_unique (ha ▸ hR₀) (tendsto_const_nhds (x := a))
    exact hR UpperHalfPlane.I ((congrFun ha UpperHalfPlane.I).trans hz.symm)
  obtain rfl : k = 0 := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · exact (hnotneg hk).elim
    · exact hk
    · exact (hnotpos hk).elim
  simp only [zpow_zero, one_mul] at hInf
  obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts R hm hΓ (fun i ↦ by
    by_cases hi : i = 0
    · subst i
      exact ⟨L, by simpa only [hchart₀, id_eq] using hInf⟩
    · obtain ⟨b, _, hb⟩ := hfin i hi
      exact ⟨b, hb⟩)
  have hz := tendsto_nhds_unique (ha ▸ hInf) (tendsto_const_nhds (x := a))
  exact ⟨rfl, hz ▸ ha⟩

/-- The ordinary determinant product is exactly the product of the actual
signed finite cusp divisor and the monic interior divisor. The scalar is
the actual leading coefficient at the width-one cusp. -/
theorem levelSixUnitProduct_factorization {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    (levelSixUnitPoleOrder hn : ℤ) = (levelSixUnitInteriorPolynomial n).natDegree +
      ∑ i ∈ Finset.univ.erase (0 : Fin 4), levelSixUnitFiniteOrder hn i ∧
    ∀ z : ℍ, levelSixUnitDeterminantProduct hn z = levelSixUnitLeading hn *
      ((levelSixUnitInteriorPolynomial n).eval (levelSixOrdinaryX z) *
        levelSixUnitCuspFactorProduct hn z) := by
  obtain ⟨U, hUa, hU, hFac⟩ := exists_levelSixUnitInteriorQuotient hn h6
  let P := levelSixUnitInteriorPolynomial n
  let F := levelSixUnitCuspFactorProduct hn
  let R (z : ℍ) := U z / F z
  let s : ℤ := P.natDegree + ∑ i ∈ finiteCuspIndices, levelSixUnitFiniteOrder hn i
  let k : ℤ := (levelSixUnitPoleOrder hn : ℤ) - s
  have hF := levelSixUnitCuspFactorProduct_ne_zero hn
  have hRa (z : ℍ) : AnalyticAt ℂ (R ∘ ofComplex) (z : ℂ) :=
    (hUa z).fun_div (analyticAt_levelSixUnitCuspFactorProduct hn z) (by
      simpa only [Function.comp_apply, ofComplex_apply] using hF z)
  have hR₀ (z : ℍ) : R z ≠ 0 := div_ne_zero (hU z) (hF z)
  have hΓ (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) (z : ℍ) : R (g • z) = R z := by
    let G : CongruenceSubgroup.Gamma0 6 :=
      ⟨g, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg)⟩
    have hu := interiorQuotient_gamma0 hUa hFac G z
    have hx : levelSixOrdinaryX (g • z) = levelSixOrdinaryX z := by
      unfold levelSixOrdinaryX
      rw [levelSixOrdinaryEta_smul _ hg]
    change U ((G : SL(2, ℤ)) • z) / F (g • z) = U z / F z
    rw [hu]
    simp only [F, levelSixUnitCuspFactorProduct, hx]
  have hRFac (z : ℍ) : levelSixUnitDeterminantProduct hn z =
      (P.eval (levelSixOrdinaryX z) * F z) * R z := by
    rw [hFac, mul_assoc, show F z * R z = U z by
      rw [mul_comm]; exact div_mul_cancel₀ _ (hF z)]
  have hfin (i : Fin 4) (hi : i ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧
      Tendsto (fun z ↦ R (levelSixOrdinaryCuspChart i z)) atImInfty (𝓝 a) := by
    obtain ⟨a, ha, hd⟩ := exists_tendsto_levelSixUnitProduct_finite_normalized hn h6 i hi
    obtain ⟨b, hb, hf⟩ := exists_tendsto_levelSixUnitCuspFactorProduct_finite_normalized hn i hi
    have hpA : AnalyticAt ℂ P.eval (levelSixOrdinaryCuspConstant i) :=
      AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)
    have hp := hpA.continuousAt.tendsto.comp (tendsto_levelSixOrdinaryCuspChart i hi)
    have hP₀ : P.eval (levelSixOrdinaryCuspConstant i) ≠ 0 :=
      interiorPolynomial_eval_cusp_ne_zero hi
    have hden := hp.mul hf
    have hden₀ := mul_ne_zero hP₀ hb
    refine ⟨_, div_ne_zero ha hden₀, (hd.div hden hden₀).congr' ?_⟩
    filter_upwards [hden.eventually_ne hden₀] with z hz
    apply (div_eq_iff hz).mpr
    dsimp only [Function.comp_apply]
    rw [hRFac]
    dsimp only [F]
    ring
  have hi := tendsto_levelSixUnitProduct_normalized hn h6
  have hj := (normalizedInteriorCuspProduct_jet hn).tendsto
  have hInf : Tendsto (fun z : ℍ ↦ cuspQ z ^ k * R z) atImInfty
      (𝓝 (levelSixUnitLeading hn)) := by
    have h := hi.div hj one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hj.eventually_ne one_ne_zero] with z hz
    apply (div_eq_iff hz).mpr
    change cuspQ z ^ levelSixUnitPoleOrder hn * levelSixUnitDeterminantProduct hn z = _
    rw [hRFac, ← zpow_natCast, show (levelSixUnitPoleOrder hn : ℤ) = k + s by dsimp [k]; omega,
      zpow_add₀ (cuspQ_ne_zero z)]
    change cuspQ z ^ k * cuspQ z ^ s * ((P.eval (levelSixOrdinaryX z) * F z) * R z) = _
    ring
  obtain ⟨hk, hconst⟩ := const_of_signed_cusp_order hR₀ hRa hΓ hfin
    (levelSixUnitLeading_ne_zero hn) hInf
  refine ⟨by change (levelSixUnitPoleOrder hn : ℤ) = s; change (_ : ℤ) - s = 0 at hk; omega,
    fun z ↦ ?_⟩
  rw [hRFac, hconst, Function.const_apply, mul_comm (levelSixUnitLeading hn)]

private theorem levelSixUnitInfinityLinear_eq_nextCoeff {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    levelSixUnitInfinityLinear hn = (levelSixUnitPoleOrder hn : ℂ) / 2 +
      (levelSixUnitInteriorPolynomial n).nextCoeff - ∑ i ∈ finiteCuspIndices,
        (levelSixUnitFiniteOrder hn i : ℂ) * levelSixOrdinaryCuspConstant i := by
  have hd := tendsto_levelSixUnitProduct_normalized_sub_one_div hn h6
  have hb := normalizedInteriorCuspProduct_jet hn
  obtain ⟨horder, hfac⟩ := levelSixUnitProduct_factorization hn h6
  have hcmp := tendsto_nhds_unique_of_eventuallyEq hd hb (Filter.Eventually.of_forall fun z ↦ by
    have he : (levelSixUnitPoleOrder hn : ℤ) = (levelSixUnitInteriorPolynomial n).natDegree +
        ∑ i ∈ finiteCuspIndices, levelSixUnitFiniteOrder hn i := horder
    dsimp only [cuspQ]
    rw [← he, zpow_natCast, hfac]
    field_simp [levelSixUnitLeading_ne_zero hn, qParam_ne_zero _])
  have hc := congrArg (fun k : ℤ ↦ (k : ℂ)) horder
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_sum] at hc
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hcmp
  change (_ : ℂ) = (_ : ℂ) + ∑ i ∈ finiteCuspIndices, (levelSixUnitFiniteOrder hn i : ℂ) at hc
  linear_combination hcmp - hc / 2

private theorem finite_cusp_weighted_order {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ finiteCuspIndices,
      (levelSixUnitFiniteOrder hn i : ℂ) * levelSixOrdinaryCuspConstant i) =
      -(levelSixUnitMinOrder hn : ℂ) / 2 - (11 / 2) * levelSixUnitPhaseCount n 6 +
        (5 / 2) * levelSixUnitPhaseCount n 2 + (7 / 2) * levelSixUnitPhaseCount n 3 := by
  have hS : finiteCuspIndices = {1, 2, 3} := by decide
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [levelSixUnitFiniteOrder, levelSixCuspWidth, levelSixOrdinaryCuspConstant]
  ring

/-- The first moment of the actual interior ordinary divisor. Here the
three signed cusp contributions have been removed, and both signs of the
matrix trace and all four orientations are still counted. -/
theorem levelSixUnitFixedOrbit_sum_value {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    letI := finite_levelSixUnitFixedOrbit n
    letI : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
    (∑ Q : LevelSixUnitFixedOrbit n, levelSixUnitFixedOrbitValue Q) =
      (levelSixUnitPhaseCount n 1 : ℂ) - 5 * levelSixUnitPhaseCount n 2 -
        7 * levelSixUnitPhaseCount n 3 + 11 * levelSixUnitPhaseCount n 6 +
        levelSixUnitAdjacentCount n := by
  classical
  let := finite_levelSixUnitFixedOrbit n
  let : Fintype (LevelSixUnitFixedOrbit n) := Fintype.ofFinite _
  have hp : (levelSixUnitPoleOrder hn : ℂ) + (levelSixUnitMinOrder hn : ℂ) =
      2 * levelSixUnitPhaseCount n 1 + levelSixUnitPhaseCount n 2 +
        levelSixUnitPhaseCount n 3 + levelSixUnitPhaseCount n 6 := by
    exact_mod_cast levelSixUnitPoleOrder_add_blockMin hn
  have h := levelSixUnitInfinityLinear_eq_nextCoeff hn h6
  rw [levelSixUnitInfinityLinear_eq_counts, nextCoeff_levelSixUnitInteriorPolynomial,
    finite_cusp_weighted_order] at h
  linear_combination h + hp / 2

end NewmanParity
