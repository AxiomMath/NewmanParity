module

public import NewmanParity.LevelSixDiagonalCuspBlocks
public import NewmanParity.EtaTaylor
import all NewmanParity.EtaTaylor
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The first two terms of a complete determinant block at infinity

The branch parameter for a block of denominator `D` is `q^(1/D)`.
Its leading factors combine by the factorization of `X^D-Y^D`.
When the affine ratio is one, deleting the identity factor gives the
product of the nontrivial root-of-unity differences instead.
-/

public section

open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private theorem exists_analyticAt_eventuallyEq_mul {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) : ∃ g, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] fun t ↦ t * g t := by
  have hn : analyticOrderAt f 0 ≠ 0 := fun h' ↦ (h.analyticOrderAt_eq_zero.mp h') h0
  have hle : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    by_cases ht : analyticOrderAt f 0 = ⊤
    · simp [ht]
    · obtain ⟨n, hr⟩ := ENat.ne_top_iff_exists.mp ht
      rw [← hr, ENat.natCast_le_natCast]
      cases n with
      | zero => exact (hn (by simpa using hr.symm)).elim
      | succ n => omega
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt h).mp hle
  exact ⟨g, hg, he.mono (fun t ht ↦ by simpa using ht)⟩

/-- The analytic pole-removed Hauptmodul is `1` with no linear term. -/
theorem levelSixRegularAnalyticJ_eventually_eq_one_add_sq :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      levelSixRegularAnalyticJ =ᶠ[𝓝 0] fun t ↦ 1 + t ^ 2 * H t := by
  have hA := analyticAt_levelSixRegularAnalyticJ
  have h0 : levelSixRegularAnalyticJ 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) complexTaylor_levelSixRegularAnalyticJ
    simpa using h
  have h1 : deriv levelSixRegularAnalyticJ 0 = 0 := by
    have h := congrArg (PowerSeries.coeff 1) complexTaylor_levelSixRegularAnalyticJ
    simpa [iteratedDeriv_one] using h
  let f : ℂ → ℂ := fun t ↦ levelSixRegularAnalyticJ t - 1
  have hf : AnalyticAt ℂ f 0 := hA.fun_sub analyticAt_const
  obtain ⟨g, hg, he⟩ := exists_analyticAt_eventuallyEq_mul hf (by simp [f, h0])
  have hfd : deriv f 0 = 0 := by
    dsimp only [f]
    rw [deriv_sub_const, h1]
  have hgd := he.deriv_eq
  have hp := (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
  change HasDerivAt (fun t ↦ t * g t) (1 * g 0 + 0 * deriv g 0) 0 at hp
  rw [hfd, hp.deriv, zero_mul, one_mul, add_zero] at hgd
  obtain ⟨H, hH, hgH⟩ := exists_analyticAt_eventuallyEq_mul hg hgd.symm
  refine ⟨H, hH, ?_⟩
  filter_upwards [he, hgH] with t ht ht'
  change levelSixRegularAnalyticJ t - 1 = _ at ht
  rw [ht'] at ht
  linear_combination ht

private theorem qParam_natCast_pow (D : ℕ) (hD : D ≠ 0) (z : ℍ) :
    qParam (D : ℝ) (z : ℂ) ^ D = qParam 1 (z : ℂ) := by
  rw [qParam, qParam, ← Complex.exp_natCast_mul, ofReal_natCast, ofReal_one, div_one]
  congr 1
  field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast hD]

/-- The root of unity used to translate the local parameter of a block. -/
@[expose] noncomputable def LevelSixDeterminantCuspBlock.phase {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) : ℂ :=
  Complex.exp (2 * Real.pi * I / B.den)

/-- Its phase is primitive for the exact effective denominator. -/
theorem LevelSixDeterminantCuspBlock.isPrimitiveRoot_phase {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) : IsPrimitiveRoot B.phase B.den :=
  Complex.isPrimitiveRoot_exp B.den B.den_pos.ne'

/-- The affine transform acts on the cusp parameter by a monomial times
an exact root of unity. -/
theorem LevelSixDeterminantCuspBlock.qParam_point {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) (z : ℍ) :
    qParam 1 (B.point k z : ℂ) = B.phase ^ k.val * qParam (B.den : ℝ) (z : ℂ) ^ B.a := by
  rw [LevelSixDeterminantCuspBlock.phase, qParam, qParam, B.point_coe, ofReal_one, ofReal_natCast,
    div_one, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  ring

private theorem IsPrimitiveRoot.prod_fin_sub_mul {D : ℕ} {u : ℂ} (h : IsPrimitiveRoot u D)
    (hD : 0 < D) (x y : ℂ) :
    (∏ k : Fin D, (x - u ^ k.val * y)) = x ^ D - y ^ D := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ x - u ^ k * y),
    h.pow_sub_pow_eq_prod_sub_mul x y hD]
  have hi := h.injOn_pow
  have he : (Finset.range D).image (fun k ↦ u ^ k) = Polynomial.nthRootsFinset D 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      exact (Polynomial.mem_nthRootsFinset hD _).mpr (by rw [← pow_mul, Nat.mul_comm, pow_mul,
        h.pow_eq_one, one_pow])
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn hi, Finset.card_range]
  rw [← he, Finset.prod_image hi]

private theorem IsPrimitiveRoot.prod_fin_sub_nonzero {D : ℕ} {u : ℂ}
    (h : IsPrimitiveRoot u D) (hD : 0 < D) :
    (∏ k : Fin D, if k.val = 0 then 1 else 1 - u ^ k.val) = (D : ℂ) := by
  cases D with
  | zero => cases hD
  | succ d =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 - u ^ (k + 1))]
    simpa [Nat.cast_succ] using h.prod_one_sub_pow_eq_order

private theorem analyticAt_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun t ↦ ∏ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_mul
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem event_prod_add_pow_mul {ι : Type*} (s : Finset ι)
    {F G : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (F i) 0)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (G i) 0) (N : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      (fun t ↦ ∏ i ∈ s, (F i t + t ^ N * G i t)) =ᶠ[𝓝 0]
        fun t ↦ (∏ i ∈ s, F i t) + t ^ N * H t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, analyticAt_const, Filter.Eventually.of_forall (by simp)⟩
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hgi := hg i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, AnalyticAt ℂ (F j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨H, hH, he⟩ := ih hfs (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    refine ⟨fun t ↦ F i t * H t + G i t * (∏ j ∈ s, F j t) + t ^ N * G i t * H t,
      ((hfi.fun_mul hH).fun_add (hgi.fun_mul (analyticAt_prod s hfs))).fun_add
        (((analyticAt_id.fun_pow N).fun_mul hgi).fun_mul hH), ?_⟩
    filter_upwards [he] with t ht
    simp only [Finset.prod_insert hi]
    rw [ht]
    ring

namespace LevelSixDeterminantCuspBlock

variable {n : ℕ} (B : LevelSixDeterminantCuspBlock n)

/-- The pole order contributed by the full block, after omitting the
identity shift when its affine ratio is one. -/
@[expose] def poleOrder : ℕ := if B.a = B.den then B.den - 1 else max B.a B.den

/-- The contribution of this block before normalizing its pole. -/
@[expose] noncomputable def reducedProduct (z : ℍ) : ℂ :=
  ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) else 1

/-- The part of the normalized block visible through the linear term of the
usual width-one cusp parameter. -/
@[expose] noncomputable def cuspModel (q : ℂ) : ℂ :=
  if B.a < B.den then 1 - q ^ (B.den - B.a)
  else if B.den < B.a then q ^ (B.a - B.den) - 1
  else B.den

private noncomputable def factorModel (k : Fin B.den) : ℂ → ℂ :=
  if B.a = B.den ∧ k.val = 0 then fun _ ↦ 1 else fun t ↦
    t ^ (max B.a B.den - B.den) - (B.phase⁻¹) ^ k.val * t ^ (max B.a B.den - B.a)

private theorem analyticAt_factorModel (k : Fin B.den) :
    AnalyticAt ℂ (B.factorModel k) 0 := by
  by_cases hk : B.a = B.den ∧ k.val = 0
  · unfold factorModel
    rw [ite_eq_left hk]
    exact analyticAt_const
  · unfold factorModel
    rw [ite_eq_right hk]
    exact (analyticAt_id.fun_pow _).fun_sub (analyticAt_const.fun_mul (analyticAt_id.fun_pow _))

private theorem prod_factorModel (t : ℂ) :
    (∏ k : Fin B.den, B.factorModel k t) = B.cuspModel (t ^ B.den) := by
  have h := B.isPrimitiveRoot_phase.inv
  rcases lt_trichotomy B.a B.den with ha | ha | ha
  · simp only [factorModel, cuspModel, ha, ite_true, ha.ne, false_and, ite_false,
      max_eq_right ha.le, Nat.sub_self, pow_zero]
    rw [IsPrimitiveRoot.prod_fin_sub_mul h B.den_pos, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · simp only [factorModel, cuspModel, ha, lt_irrefl, ite_false, true_and, max_self, Nat.sub_self,
      pow_zero, mul_one]
    rw [← IsPrimitiveRoot.prod_fin_sub_nonzero h B.den_pos]
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    by_cases hk : k.val = 0 <;> simp [hk]
  · simp only [factorModel, cuspModel, ha, ite_true, not_lt_of_ge ha.le, ha.ne', false_and,
      ite_false, max_eq_left ha.le, Nat.sub_self, pow_zero]
    rw [IsPrimitiveRoot.prod_fin_sub_mul h B.den_pos, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem norm_factor {u t : ℂ} {a D : ℕ} (ht : t ≠ 0) (hu : u ≠ 0)
    (x y : ℂ) :
    t ^ max a D * (x / t ^ D - y / (u * t ^ a)) =
      t ^ (max a D - D) * x - u⁻¹ * t ^ (max a D - a) * y := by
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  · apply (div_eq_iff (pow_ne_zero _ ht)).mpr
    calc
      _ = (t ^ (max a D - D) * t ^ D) * x := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      _ = _ := by ring
  · apply (div_eq_iff (mul_ne_zero hu (pow_ne_zero _ ht))).mpr
    calc
      _ = (u⁻¹ * u) * (t ^ (max a D - a) * t ^ a) * y := by
        rw [inv_mul_cancel₀ hu, one_mul, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      _ = _ := by ring

private theorem j_eq_regular_div (z : ℍ) :
    levelSixAnalyticJ z = levelSixRegularAnalyticJ (qParam 1 (z : ℂ)) / qParam 1 (z : ℂ) :=
  (eq_div_iff (qParam_ne_zero _)).mpr (by
    simpa only [mul_comm (levelSixAnalyticJ z), levelSixRegularAnalyticJ] using
      qParam_mul_levelSixAnalyticJ z)

private def factorPole (k : Fin B.den) : ℕ :=
  if B.a = B.den ∧ k.val = 0 then 0 else max B.a B.den

private theorem sum_factorPole : (∑ k : Fin B.den, B.factorPole k) = B.den * B.poleOrder := by
  by_cases ha : B.a = B.den
  · have hp : 0 < B.den := B.den_pos
    simp only [factorPole, poleOrder, ha, true_and, max_self, ite_true]
    generalize B.den = D at hp ⊢
    cases D with
    | zero => cases hp
    | succ D =>
      rw [Fin.sum_univ_succ]
      simp [Nat.mul_comm]
  · simp [factorPole, poleOrder, ha]

private theorem normalizedFactor_eventually {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (he : levelSixRegularAnalyticJ =ᶠ[𝓝 0] fun t ↦ 1 + t ^ 2 * H t) (k : Fin B.den) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z : ℍ in atImInfty, let t := qParam (B.den : ℝ) (z : ℂ)
        t ^ B.factorPole k *
          (if ¬ (B.a = B.den ∧ k.val = 0) then levelSixAnalyticJ z -
            levelSixAnalyticJ (B.point k z) else 1) =
          B.factorModel k t + t ^ (B.den + 1) * G t := by
  by_cases hk : B.a = B.den ∧ k.val = 0
  · refine ⟨fun _ ↦ 0, analyticAt_const, .of_forall (fun z ↦ ?_)⟩
    simp [factorPole, factorModel, hk]
  let u := B.phase ^ k.val
  let M := max B.a B.den
  let V : ℂ → ℂ := fun t ↦ u * t ^ B.a
  let W : ℂ → ℂ := fun t ↦ t ^ B.den
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.fun_mul (analyticAt_id.fun_pow _)
  have hW : AnalyticAt ℂ W 0 := analyticAt_id.fun_pow _
  have hV0 : V 0 = 0 := by simp [V, B.a_pos.ne']
  have hW0 : W 0 = 0 := by simp [W, B.den_pos.ne']
  have hAV : AnalyticAt ℂ (H ∘ V) 0 := (show AnalyticAt ℂ H (V 0) by rwa [hV0]).comp hV
  have hAW : AnalyticAt ℂ (H ∘ W) 0 := (show AnalyticAt ℂ H (W 0) by rwa [hW0]).comp hW
  refine ⟨fun t ↦ t ^ (M - 1) * H (W t) -
      (u⁻¹ * u ^ 2) * t ^ (M + B.a - B.den - 1) * H (V t),
    ((analyticAt_id.fun_pow _).fun_mul hAW).fun_sub
      ((analyticAt_const.fun_mul (analyticAt_id.fun_pow _)).fun_mul hAV), ?_⟩
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hTV : Tendsto (V ∘ T) atImInfty (𝓝 0) := hV0 ▸ hV.continuousAt.tendsto.comp hT
  have hTW : Tendsto (W ∘ T) atImInfty (𝓝 0) := hW0 ▸ hW.continuousAt.tendsto.comp hT
  have hL : M - B.den + B.den * 2 = (B.den + 1) + (M - 1) := by
    have := B.den_pos
    have := le_max_right B.a B.den
    dsimp only [M]
    omega
  have hR : M - B.a + B.a * 2 = (B.den + 1) + (M + B.a - B.den - 1) := by
    have := B.a_pos
    have := le_max_left B.a B.den
    have := le_max_right B.a B.den
    dsimp only [M]
    omega
  filter_upwards [he.comp_tendsto hTW, he.comp_tendsto hTV] with z hz hw
  change levelSixRegularAnalyticJ (W (T z)) = _ at hz
  change levelSixRegularAnalyticJ (V (T z)) = _ at hw
  dsimp only [Function.comp_apply] at hz hw
  change T z ^ B.factorPole k * (if ¬ _ then _ else _) = B.factorModel k (T z) + _
  simp only [factorPole, factorModel, hk, not_false_eq_true, ite_true, ite_false]
  rw [j_eq_regular_div z, j_eq_regular_div (B.point k z),
    ← qParam_natCast_pow _ B.den_pos.ne' z, B.qParam_point k z]
  change T z ^ M * (levelSixRegularAnalyticJ (W (T z)) / W (T z) -
    levelSixRegularAnalyticJ (V (T z)) / V (T z)) = _
  rw [hz, hw]
  have ht : T z ≠ 0 := qParam_ne_zero _
  have hu : u ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hN := norm_factor ht hu (a := B.a) (D := B.den)
    (1 + W (T z) ^ 2 * H (W (T z))) (1 + V (T z) ^ 2 * H (V (T z)))
  change _ = _ at hN
  rw [hN, ← inv_pow]
  have hl : T z ^ (M - B.den) * W (T z) ^ 2 = T z ^ (B.den + 1) * T z ^ (M - 1) := by
    dsimp only [W]
    rw [← pow_mul, ← pow_add, hL, pow_add]
  have hr : T z ^ (M - B.a) * V (T z) ^ 2 =
      u ^ 2 * (T z ^ (B.den + 1) * T z ^ (M + B.a - B.den - 1)) := by
    dsimp only [V]
    rw [mul_pow, mul_left_comm]
    congr 1
    rw [← pow_mul, ← pow_add, hR, pow_add]
  linear_combination H (W (T z)) * hl - u⁻¹ * H (V (T z)) * hr


/-- The actual normalized block differs from its explicit cusp model by a
holomorphic remainder of order strictly greater than one in `q`. -/
theorem normalizedProduct_eventually_eq_cuspModel :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z : ℍ in atImInfty,
      let q := qParam 1 (z : ℂ)
      let t := qParam (B.den : ℝ) (z : ℂ)
      q ^ B.poleOrder * B.reducedProduct z = B.cuspModel q + t ^ (B.den + 1) * H t := by
  classical
  obtain ⟨A, hA, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  choose G hG hG' using fun k : Fin B.den ↦ B.normalizedFactor_eventually hA he k
  obtain ⟨H, hH, hH'⟩ := event_prod_add_pow_mul Finset.univ
    (fun k _ ↦ B.analyticAt_factorModel k) (fun k _ ↦ hG k) (B.den + 1)
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  have ht : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hG'' := eventually_all.mpr hG'
  refine ⟨H, hH, ?_⟩
  filter_upwards [hG'', hH'.comp_tendsto ht] with z hZ hW
  change _ = _ at hW
  change qParam 1 (z : ℂ) ^ B.poleOrder * B.reducedProduct z =
    B.cuspModel (qParam 1 (z : ℂ)) + T z ^ (B.den + 1) * H (T z)
  rw [← qParam_natCast_pow _ B.den_pos.ne' z, ← pow_mul, ← B.sum_factorPole,
    ← Finset.prod_pow_eq_pow_sum, reducedProduct, ← Finset.prod_mul_distrib]
  simp_rw [hZ]
  exact hW.trans (congrArg (· + T z ^ (B.den + 1) * H (T z)) (B.prod_factorModel (T z)))


/-- The leading coefficient of the normalized block. -/
@[expose] noncomputable def cuspLeading : ℂ :=
  if B.a < B.den then 1 else if B.den < B.a then -1 else B.den

/-- The coefficient of the width-one parameter in the normalized block. -/
@[expose] noncomputable def cuspLinear : ℂ :=
  if B.a + 1 = B.den then -1 else if B.den + 1 = B.a then 1 else 0

/-- The leading coefficient is nonzero, including in the equal-denominator case. -/
theorem cuspLeading_ne_zero : B.cuspLeading ≠ 0 := by
  unfold cuspLeading
  split_ifs <;> simp [show B.den ≠ 0 from B.den_pos.ne']

private theorem pow_div_eq_pow_pred {q : ℂ} (hq : q ≠ 0) {m : ℕ} (hm : 0 < m) :
    q ^ m / q = q ^ (m - 1) := by
  apply (div_eq_iff hq).mpr
  rw [← pow_succ, Nat.sub_add_cancel hm]

private theorem tendsto_cuspModel_sub_leading_div :
    Tendsto (fun q : ℂ ↦ (B.cuspModel q - B.cuspLeading) / q) (𝓝[≠] 0)
      (𝓝 B.cuspLinear) := by
  have hQ : Tendsto (fun q : ℂ ↦ q) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  rcases lt_trichotomy B.a B.den with h | h | h
  · have h' : B.den + 1 ≠ B.a := by omega
    simp only [cuspModel, cuspLeading, cuspLinear, h, h', ite_true, ite_false]
    have he : (fun q : ℂ ↦ (1 - q ^ (B.den - B.a) - 1) / q) =ᶠ[𝓝[≠] 0]
        fun q ↦ -q ^ (B.den - B.a - 1) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      change q ≠ 0 at hq
      rw [sub_right_comm, sub_self, zero_sub, neg_div, pow_div_eq_pow_pred hq (by omega)]
    apply Tendsto.congr' he.symm
    convert (hQ.pow (B.den - B.a - 1)).neg using 1
    by_cases hh : B.a + 1 = B.den
    · simp [hh, show B.den - B.a - 1 = 0 by omega]
    · simp [hh, show B.den - B.a - 1 ≠ 0 by omega]
  · simp [cuspModel, cuspLeading, cuspLinear, h]
  · have h' : B.a + 1 ≠ B.den := by omega
    simp only [cuspModel, cuspLeading, cuspLinear, h, h', not_lt_of_ge h.le, ite_true, ite_false]
    have he : (fun q : ℂ ↦ (q ^ (B.a - B.den) - 1 - -1) / q) =ᶠ[𝓝[≠] 0]
        fun q ↦ q ^ (B.a - B.den - 1) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      change q ≠ 0 at hq
      rw [sub_neg_eq_add, sub_add_cancel, pow_div_eq_pow_pred hq (by omega)]
    apply Tendsto.congr' he.symm
    convert (hQ.pow (B.a - B.den - 1)) using 1
    by_cases hh : B.den + 1 = B.a
    · simp [hh, show B.a - B.den - 1 = 0 by omega]
    · simp [hh, show B.a - B.den - 1 ≠ 0 by omega]

/-- After subtracting the leading coefficient and dividing by `q`, the
normalized block converges to its explicit linear coefficient. -/
theorem tendsto_normalizedProduct_sub_leading_div :
    Tendsto (fun z : ℍ ↦ (qParam 1 (z : ℂ) ^ B.poleOrder * B.reducedProduct z -
      B.cuspLeading) / qParam 1 (z : ℂ)) atImInfty (𝓝 B.cuspLinear) := by
  obtain ⟨H, hH, he⟩ := B.normalizedProduct_eventually_eq_cuspModel
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  let Q : ℍ → ℂ := fun z ↦ qParam 1 (z : ℂ)
  have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hQ : Tendsto Q atImInfty (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty zero_lt_one,
      .of_forall (fun z ↦ qParam_ne_zero (z : ℂ))⟩
  have hE := hT.mul (hH.continuousAt.tendsto.comp hT)
  have h := (B.tendsto_cuspModel_sub_leading_div.comp hQ).add hE
  simp only [zero_mul, add_zero] at h
  apply Tendsto.congr' _ h
  filter_upwards [he] with z hz
  change (B.cuspModel (Q z) - B.cuspLeading) / Q z + T z * H (T z) =
    (Q z ^ B.poleOrder * B.reducedProduct z - B.cuspLeading) / Q z
  change Q z ^ B.poleOrder * B.reducedProduct z =
    B.cuspModel (Q z) + T z ^ (B.den + 1) * H (T z) at hz
  rw [hz]
  have he' : T z ^ (B.den + 1) = T z * Q z := by
    rw [pow_succ', qParam_natCast_pow _ B.den_pos.ne' z]
  rw [he']
  apply (eq_div_iff (qParam_ne_zero _)).mpr
  rw [add_mul, div_mul_cancel₀ _ (qParam_ne_zero _)]
  ring


end LevelSixDeterminantCuspBlock

end NewmanParity
