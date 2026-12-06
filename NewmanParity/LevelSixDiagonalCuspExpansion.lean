module

public import NewmanParity.LevelSixCuspBlockExpansion
public import NewmanParity.LevelSixDiagonalPolynomial
import all NewmanParity.LevelSixDiagonalCuspBlocks
import all NewmanParity.LevelSixCuspBlockExpansion
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exact pole order and first coefficient of the diagonal product

Only unequal ratios with numerator and denominator differing by one
contribute to the linear coefficient. Relative to the leading
coefficient, each contributes `-1`, regardless of its sign.
-/

public section

open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private noncomputable def cuspQ (z : ℍ) : ℂ := qParam 1 (z : ℂ)

private theorem cuspQ_tendsto : Tendsto cuspQ atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty zero_lt_one

private theorem cuspQ_ne_zero (z : ℍ) : cuspQ z ≠ 0 := qParam_ne_zero _

private def CuspJet (f : ℍ → ℂ) (a b : ℂ) : Prop :=
  Tendsto (fun z ↦ (f z - a) / cuspQ z) atImInfty (𝓝 b)

private theorem CuspJet.tendsto {f : ℍ → ℂ} {a b : ℂ} (h : CuspJet f a b) :
    Tendsto f atImInfty (𝓝 a) := by
  have he := (tendsto_const_nhds (x := a)).add (cuspQ_tendsto.mul h)
  simp only [zero_mul, add_zero] at he
  apply Tendsto.congr' _ he
  filter_upwards with z
  rw [mul_div_cancel₀ _ (cuspQ_ne_zero z), add_sub_cancel]

private theorem CuspJet.const (a : ℂ) : CuspJet (fun _ ↦ a) a 0 := by
  simp [CuspJet]

private theorem CuspJet.fun_mul {f g : ℍ → ℂ} {a b c d : ℂ}
    (hf : CuspJet f a b) (hg : CuspJet g c d) :
    CuspJet (fun z ↦ f z * g z) (a * c) (b * c + a * d) := by
  have ht := (hf.mul hg.tendsto).add ((tendsto_const_nhds (x := a)).mul hg)
  apply Tendsto.congr' _ ht
  filter_upwards with z
  field_simp [cuspQ_ne_zero z]
  ring

private theorem CuspJet.fun_add {f g : ℍ → ℂ} {a b c d : ℂ}
    (hf : CuspJet f a b) (hg : CuspJet g c d) :
    CuspJet (fun z ↦ f z + g z) (a + c) (b + d) := by
  have ht := hf.add hg
  apply Tendsto.congr' _ ht
  filter_upwards with z
  field_simp [cuspQ_ne_zero z]
  ring

private theorem CuspJet.fun_pow {f : ℍ → ℂ} {a b : ℂ}
    (hf : CuspJet f a b) (n : ℕ) :
    CuspJet (fun z ↦ f z ^ n) (a ^ n) (n * a ^ (n - 1) * b) := by
  induction n with
  | zero => simpa using CuspJet.const 1
  | succ n ih =>
    have hm := ih.fun_mul hf
    rw [pow_succ a n]
    simp_rw [Nat.cast_succ, Nat.add_sub_cancel]
    change CuspJet (fun z ↦ f z ^ (n + 1)) _ _
    simp_rw [pow_succ (f _) n]
    convert hm using 1
    cases n with
    | zero => simp
    | succ n =>
      simp [pow_succ a n]
      ring

private theorem CuspJet.prod_of_leading_one {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (b : ι → ℂ) (hf : ∀ i ∈ s, CuspJet (f i) 1 (b i)) :
    CuspJet (fun z ↦ ∏ i ∈ s, f i z) 1 (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using CuspJet.const 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi, one_mul, mul_one] using
      (hf i (Finset.mem_insert_self i s)).fun_mul
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem CuspJet.sum {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (a b : ι → ℂ) (hf : ∀ i ∈ s, CuspJet (f i) (a i) (b i)) :
    CuspJet (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using CuspJet.const 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).fun_add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private theorem CuspJet.congr {f g : ℍ → ℂ} {a b : ℂ}
    (hf : CuspJet f a b) (he : ∀ z, f z = g z) : CuspJet g a b :=
  hf.congr' (.of_forall fun z ↦ congrArg (fun y ↦ (y - a) / cuspQ z) (he z))

private theorem cuspJet_cuspQ : CuspJet cuspQ 0 1 := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards with z
  simp [cuspQ_ne_zero z]

private theorem cuspJet_cuspQ_mul_J :
    CuspJet (fun z ↦ cuspQ z * levelSixAnalyticJ z) 1 0 := by
  obtain ⟨H, hH, he⟩ := levelSixRegularAnalyticJ_eventually_eq_one_add_sq
  have hl := cuspQ_tendsto.mul (hH.continuousAt.tendsto.comp cuspQ_tendsto)
  simp only [zero_mul] at hl
  apply Tendsto.congr' _ hl
  filter_upwards [he.comp_tendsto cuspQ_tendsto] with z hz
  change cuspQ z * H (cuspQ z) = (cuspQ z * levelSixAnalyticJ z - 1) / cuspQ z
  change levelSixRegularAnalyticJ (cuspQ z) = 1 + cuspQ z ^ 2 * H (cuspQ z) at hz
  have h := qParam_mul_levelSixAnalyticJ z
  change cuspQ z * levelSixAnalyticJ z = levelSixRegularAnalyticJ (cuspQ z) at h
  rw [h, hz]
  field_simp [cuspQ_ne_zero z]
  ring

/-- The total effective pole order of the actual reduced diagonal product. -/
@[expose] noncomputable def levelSixDiagonalPoleOrder {n : ℕ} (hn : 0 < n) : ℕ := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  exact ∑ B : LevelSixDeterminantCuspBlock n, B.poleOrder

/-- The nonzero leading coefficient of the actual reduced diagonal product. -/
@[expose] noncomputable def levelSixDiagonalLeading {n : ℕ} (hn : 0 < n) : ℂ := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  exact ∏ B : LevelSixDeterminantCuspBlock n, B.cuspLeading

/-- The exact number of cusp blocks with adjacent affine numerator and denominator. -/
@[expose] noncomputable def levelSixDiagonalAdjacentCount {n : ℕ} (hn : 0 < n) : ℕ := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  exact ∑ B : LevelSixDeterminantCuspBlock n,
    if B.a + 1 = B.den ∨ B.den + 1 = B.a then 1 else 0

/-- No diagonal cusp block has zero leading coefficient. -/
theorem levelSixDiagonalLeading_ne_zero {n : ℕ} (hn : 0 < n) :
    levelSixDiagonalLeading hn ≠ 0 := by
  unfold levelSixDiagonalLeading
  exact Finset.prod_ne_zero_iff.mpr (fun B _ ↦ B.cuspLeading_ne_zero)

private theorem cuspJet_diagonal {n : ℕ} (hn : 0 < n) :
    CuspJet (fun z ↦ cuspQ z ^ levelSixDiagonalPoleOrder hn *
      levelSixDeterminantDiagonalProduct hn z)
      (levelSixDiagonalLeading hn)
      (levelSixDiagonalLeading hn * -(levelSixDiagonalAdjacentCount hn : ℂ)) := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  let P (B : LevelSixDeterminantCuspBlock n) (z : ℍ) :=
    B.cuspLeading⁻¹ * (cuspQ z ^ B.poleOrder * B.reducedProduct z)
  let D (B : LevelSixDeterminantCuspBlock n) : ℕ :=
    if B.a + 1 = B.den ∨ B.den + 1 = B.a then 1 else 0
  have hP (B : LevelSixDeterminantCuspBlock n) : CuspJet (P B) 1 (-(D B : ℂ)) := by
    have hB := (CuspJet.const (B.cuspLeading⁻¹)).fun_mul
      (B.tendsto_normalizedProduct_sub_leading_div : CuspJet
        (fun z ↦ cuspQ z ^ B.poleOrder * B.reducedProduct z) B.cuspLeading B.cuspLinear)
    rw [zero_mul, zero_add, inv_mul_cancel₀ B.cuspLeading_ne_zero] at hB
    change CuspJet (P B) 1 _ at hB
    have he : B.cuspLeading⁻¹ * B.cuspLinear = -(D B : ℂ) := by
      by_cases h₁ : B.a + 1 = B.den
      · have hl : B.a < B.den := by omega
        simp [D, LevelSixDeterminantCuspBlock.cuspLeading,
          LevelSixDeterminantCuspBlock.cuspLinear, h₁, hl]
      by_cases h₂ : B.den + 1 = B.a
      · have hl : B.den < B.a := by omega
        simp [D, LevelSixDeterminantCuspBlock.cuspLeading,
          LevelSixDeterminantCuspBlock.cuspLinear, h₁, h₂, hl, not_lt_of_ge hl.le]
      · simp [D, LevelSixDeterminantCuspBlock.cuspLinear, h₁, h₂]
    rwa [he] at hB
  have hs := CuspJet.prod_of_leading_one Finset.univ P (fun B ↦ -(D B : ℂ)) (fun B _ ↦ hP B)
  rw [Finset.sum_neg_distrib, ← Nat.cast_sum] at hs
  have hp := (CuspJet.const (levelSixDiagonalLeading hn)).fun_mul hs
  simp only [mul_one, zero_add] at hp
  apply hp.congr
  intro z
  rw [levelSixDeterminantDiagonalProduct_eq_cuspBlocks]
  change (∏ B : LevelSixDeterminantCuspBlock n, B.cuspLeading) * (∏ B, P B z) =
    cuspQ z ^ (∑ B : LevelSixDeterminantCuspBlock n, B.poleOrder) *
      (∏ B : LevelSixDeterminantCuspBlock n, B.reducedProduct z)
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun B _ ↦ ?_)
  dsimp only [P]
  rw [← mul_assoc, mul_inv_cancel₀ B.cuspLeading_ne_zero, one_mul]

/-- After exact normalization the actual determinant product converges to its
explicit nonzero leading coefficient. -/
theorem tendsto_levelSixDiagonal_normalized {n : ℕ} (hn : 0 < n) :
    Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ) ^ levelSixDiagonalPoleOrder hn *
      levelSixDeterminantDiagonalProduct hn z) atImInfty (𝓝 (levelSixDiagonalLeading hn)) :=
  (cuspJet_diagonal hn).tendsto

/-- The first relative correction to the normalized diagonal is minus the
number of cusp blocks with successive numerator and denominator. -/
theorem tendsto_levelSixDiagonal_normalized_sub_leading_div {n : ℕ} (hn : 0 < n) :
    Tendsto (fun z : ℍ ↦ (qParam 1 (z : ℂ) ^ levelSixDiagonalPoleOrder hn *
      levelSixDeterminantDiagonalProduct hn z - levelSixDiagonalLeading hn) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (levelSixDiagonalLeading hn * -(levelSixDiagonalAdjacentCount hn : ℂ))) :=
  cuspJet_diagonal hn

private theorem cuspJet_cuspQ_pow (k : ℕ) :
    CuspJet (fun z ↦ cuspQ z ^ k) (if k = 0 then 1 else 0) (if k = 1 then 1 else 0) := by
  have h := cuspJet_cuspQ.fun_pow k
  cases k with
  | zero => simpa using h
  | succ k => cases k with
    | zero => simpa using h
    | succ k => simpa using h

private theorem cuspJet_eval_analyticJ (P : Polynomial ℂ) :
    CuspJet (fun z ↦ cuspQ z ^ P.natDegree * P.eval (levelSixAnalyticJ z)) P.leadingCoeff
      (if P.natDegree = 0 then 0 else P.coeff (P.natDegree - 1)) := by
  let m := P.natDegree
  let S := Finset.range (m + 1)
  let f (i : ℕ) (z : ℍ) := P.coeff i * (cuspQ z ^ (m - i) *
    (cuspQ z * levelSixAnalyticJ z) ^ i)
  let a (i : ℕ) : ℂ := if i = m then P.coeff i else 0
  let b (i : ℕ) : ℂ := if i + 1 = m then P.coeff i else 0
  have h (i : ℕ) (hi : i ∈ S) : CuspJet (f i) (a i) (b i) := by
    have h₀ : m - i = 0 ↔ i = m := by
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      omega
    have h₁ : m - i = 1 ↔ i + 1 = m := by omega
    have he := ((CuspJet.const (P.coeff i)).fun_mul
      ((cuspJet_cuspQ_pow (m - i)).fun_mul (cuspJet_cuspQ_mul_J.fun_pow i)))
    simp only [one_pow, mul_zero, mul_one, add_zero, zero_mul, zero_add, h₀, h₁] at he
    simpa [f, a, b, mul_ite] using he
  have hA : ∑ i ∈ S, a i = P.leadingCoeff := by
    simp [S, a, Finset.sum_ite_eq', Polynomial.coeff_natDegree, m]
  have hB : ∑ i ∈ S, b i = if m = 0 then 0 else P.coeff (m - 1) := by
    by_cases hm : m = 0
    · simp [b, hm]
    · have hE (i : ℕ) : i + 1 = m ↔ i = m - 1 := by omega
      simp only [hm, ite_false, b, hE, Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_range.mpr (show m - 1 < m + 1 by omega))]
  have hS := CuspJet.sum S f a b h
  rw [hA, hB] at hS
  apply hS.congr
  intro z
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  have hi' : i ≤ m := by
    have ht := Finset.mem_range.mp hi
    omega
  dsimp only [f]
  rw [mul_pow, ← mul_assoc (cuspQ z ^ (m - i)), ← pow_add, Nat.sub_add_cancel hi']
  ring

/-- The actual diagonal polynomial has the exact degree and first two
coefficients computed from its cusp blocks. -/
theorem levelSixDiagonalPolynomial_degree_and_leading {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z) :
    P.natDegree = levelSixDiagonalPoleOrder hn ∧ P.leadingCoeff = levelSixDiagonalLeading hn ∧
      P.nextCoeff = -(P.leadingCoeff * (levelSixDiagonalAdjacentCount hn : ℂ)) := by
  let s := levelSixDiagonalPoleOrder hn
  let m := P.natDegree
  let F := levelSixDeterminantDiagonalProduct hn
  let c := levelSixDiagonalLeading hn
  have hpoly := (cuspJet_eval_analyticJ P).congr
    (fun z ↦ congrArg ((cuspQ z ^ m) * ·) (hP z))
  have hdiag := cuspJet_diagonal hn
  have hc : c ≠ 0 := levelSixDiagonalLeading_ne_zero hn
  have hP0 : P ≠ 0 := by
    intro h
    have hz : Tendsto (fun z ↦ cuspQ z ^ s * F z) atImInfty (𝓝 0) := by
      have ht (z : ℍ) : F z = 0 := by
        dsimp only [F]
        rw [← hP z, h, Polynomial.eval_zero]
      simp only [ht, mul_zero, tendsto_const_nhds]
    exact hc (tendsto_nhds_unique hdiag.tendsto hz)
  have hvanish {r u : ℕ} (hru : r < u) {d : ℂ}
      (h : Tendsto (fun z ↦ cuspQ z ^ r * F z) atImInfty (𝓝 d)) :
      Tendsto (fun z ↦ cuspQ z ^ u * F z) atImInfty (𝓝 0) := by
    have he := (cuspQ_tendsto.pow (u - r)).mul h
    rw [zero_pow (Nat.sub_ne_zero_of_lt hru), zero_mul] at he
    apply Tendsto.congr' _ he
    filter_upwards with z
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hru.le]
  have hdeg : m = s := by
    rcases lt_trichotomy m s with h | h | h
    · exact (hc (tendsto_nhds_unique hdiag.tendsto (hvanish h hpoly.tendsto))).elim
    · exact h
    · exact (Polynomial.leadingCoeff_ne_zero.mpr hP0
        (tendsto_nhds_unique hpoly.tendsto (hvanish h hdiag.tendsto))).elim
  change CuspJet (fun z ↦ cuspQ z ^ m * F z) _ _ at hpoly
  rw [hdeg] at hpoly
  have hlead := tendsto_nhds_unique hpoly.tendsto hdiag.tendsto
  refine ⟨hdeg, hlead, ?_⟩
  rw [hlead] at hpoly
  change Tendsto (fun z ↦ (cuspQ z ^ s * F z - c) / cuspQ z) atImInfty
    (𝓝 P.nextCoeff) at hpoly
  simpa only [hlead, mul_neg] using tendsto_nhds_unique hpoly hdiag


/-- The sum of the roots, counted with their multiplicities in the actual
diagonal polynomial, is the number of adjacent cusp ratios. -/
theorem levelSixDiagonalPolynomial_sum_roots {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z) :
    P.roots.sum = (levelSixDiagonalAdjacentCount hn : ℂ) := by
  obtain ⟨_, hL, hN⟩ := levelSixDiagonalPolynomial_degree_and_leading hn P hP
  have hnz : P.leadingCoeff ≠ 0 := hL ▸ levelSixDiagonalLeading_ne_zero hn
  have h := (IsAlgClosed.splits P).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [hN, neg_mul] at h
  exact (mul_left_cancel₀ hnz (neg_inj.mp h)).symm


end NewmanParity
