import NewmanParity.CMEffectiveClassPolynomial
import NewmanParity.ExecutableDegreeSelectors
import NewmanParity.EtaExamples
import NewmanParity.SquarefreeParity

/-!
# Executable determination of the square-free even order

The even Lambert series is multiplied by a series of constant coefficient one.
This replaces the rational evaluation by a homogeneous polynomial evaluation,
so finite binary support arithmetic computes its order without divisions or
queries to the partition function.
-/

open scoped BigOperators LaurentSeries

namespace NewmanParity.BinarySeriesWindow

open BinaryPolynomialSupport

/-- Keep only the exponents below the truncation width. -/
def cut (k : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter (· < k)

/-- The product in a finite binary window. -/
def mul (k : ℕ) (s t : Finset ℕ) : Finset ℕ :=
  sumRange (fun i ↦ if i ∈ s then cut k (shift i t) else ∅) (degree s + 1)

/-- Powers in a finite binary window. -/
def pow (k : ℕ) (s : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => mul k (pow k s n) s

/-- Finite eta factors with exponents multiplied by `d`. -/
def etaFactors (k d : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => mul k (etaFactors k d n) (add {0} {d * (n + 1)})

/-- Evaluate the homogeneous lift of a polynomial of degree at most `w`. -/
def homogeneous (k w : ℕ) (s a b : Finset ℕ) : Finset ℕ :=
  sumRange (fun i ↦ if i ∈ s then mul k (pow k a i) (pow k b (w - i)) else ∅) (w + 1)

private noncomputable abbrev ideal (k : ℕ) : Ideal (PowerSeries (ZMod 2)) :=
  Ideal.span {PowerSeries.X ^ k}

noncomputable abbrev Jet (k : ℕ) := (PowerSeries (ZMod 2)) ⧸ ideal k

noncomputable abbrev project (k : ℕ) : PowerSeries (ZMod 2) →+* Jet k :=
  Ideal.Quotient.mk (ideal k)

noncomputable abbrev read (k : ℕ) (s : Finset ℕ) : Jet k :=
  project k (toPolynomial s : PowerSeries (ZMod 2))

theorem project_eq_iff {k : ℕ} {a b : PowerSeries (ZMod 2)} :
    project k a = project k b ↔ ∀ n < k, a.coeff n = b.coeff n := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem project_X_pow (k : ℕ) : project k PowerSeries.X ^ k = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

@[simp] theorem read_cut (k : ℕ) (s : Finset ℕ) : read k (cut k s) = read k s := by
  apply project_eq_iff.mpr
  intro i hi
  simp [cut, hi, Polynomial.coeff_coe]

@[simp] theorem read_empty (k : ℕ) : read k ∅ = 0 := by simp [read]

@[simp] theorem read_singleton (k i : ℕ) :
    read k {i} = project k PowerSeries.X ^ i := by
  simp [read, toPolynomial, ← Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem read_add (k : ℕ) (s t : Finset ℕ) :
    read k (add s t) = read k s + read k t := by simp [read]

@[simp] theorem read_shift (k n : ℕ) (s : Finset ℕ) :
    read k (shift n s) = project k PowerSeries.X ^ n * read k s := by simp [read]

@[simp] theorem read_sumRange (k : ℕ) (f : ℕ → Finset ℕ) (n : ℕ) :
    read k (sumRange f n) = ∑ i ∈ Finset.range n, read k (f i) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, read_add, Finset.sum_range_succ, ih]

@[simp] theorem read_mul (k : ℕ) (s t : Finset ℕ) :
    read k (mul k s t) = read k s * read k t := by
  have hs : s ⊆ Finset.range (degree s + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_degree hi))
  rw [mul, read_sumRange, show read k s = ∑ i ∈ s, project k PowerSeries.X ^ i by
    change ((project k).comp Polynomial.coeToPowerSeries.ringHom) (toPolynomial s) = _
    simp [toPolynomial, ← Polynomial.C_mul_X_pow_eq_monomial], Finset.sum_mul]
  simp only [apply_ite, read_cut, read_shift, read_empty]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hi ↦ hs hi

@[simp] theorem read_pow (k : ℕ) (s : Finset ℕ) (n : ℕ) :
    read k (pow k s n) = read k s ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ]

@[simp] theorem read_etaFactors (k d n : ℕ) :
    read k (etaFactors k d n) =
      ∏ i ∈ Finset.range n, (1 + project k PowerSeries.X ^ (d * (i + 1))) := by
  induction n with
  | zero => simp [etaFactors]
  | succ n ih => rw [etaFactors, read_mul, ih, Finset.prod_range_succ, read_add,
      read_singleton, read_singleton, pow_zero]

private theorem read_etaFactors_eq_expand (k d : ℕ) (hd : d ≠ 0) :
    read k (etaFactors k d k) = project k ((etaProduct (ZMod 2)).expand d hd) := by
  let f := project k
  let a : ℕ → PowerSeries (ZMod 2) := fun N ↦
    ∏ i ∈ Finset.range N, (1 - PowerSeries.X ^ (i + 1))
  have he : ∀ᶠ N in Filter.atTop, ∀ n ∈ Finset.range k,
      (a N).coeff n = (etaProduct (ZMod 2)).coeff n := by
    rw [Filter.eventually_all_finset]
    exact fun n _ ↦ Filter.tendsto_finset_range.eventually
      (coeff_etaProduct_eventually_eq (ZMod 2) n)
  obtain ⟨N, hN, hn⟩ := ((Filter.eventually_ge_atTop k).and he).exists
  have heq : f ((etaProduct (ZMod 2)).expand d hd) = f ((a N).expand d hd) := by
    apply project_eq_iff.mpr
    intro n hn'
    simp only [PowerSeries.coeff_expand]
    split_ifs
    · exact (hn _ (Finset.mem_range.mpr ((Nat.div_le_self n d).trans_lt hn'))).symm
    · rfl
  have hpow {i : ℕ} (hi : k ≤ d * (i + 1)) : f PowerSeries.X ^ (d * (i + 1)) = 0 := by
    rw [← Nat.add_sub_of_le hi, pow_add,
      show f PowerSeries.X ^ k = 0 from project_X_pow k, zero_mul]
  have hneg (x : PowerSeries (ZMod 2)) : 1 - x = 1 + x := by
    ext n
    simp only [map_add, sub_eq_add_neg, map_neg, CharTwo.neg_eq]
  rw [heq, read_etaFactors]
  simp only [a, hneg, map_prod, map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul, f]
  apply Finset.prod_subset (Finset.range_mono hN)
  intro i _ hi
  rw [hpow (by
    have hi' : k ≤ i := Nat.le_of_not_gt fun h ↦ hi (Finset.mem_range.mpr h)
    exact hi'.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd)))),
    add_zero]

private theorem read_etaFactors_one (k : ℕ) :
    read k (etaFactors k 1 k) = project k (etaProduct (ZMod 2)) := by
  rw [read_etaFactors_eq_expand k 1 (by decide), PowerSeries.expand_one]
  rfl

/-- A window of the dilation of the admissibility Lambert series, evaluated by divisor counts. -/
def admissibilityDilation (k d : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun i ↦
    d ∣ i ∧ ((i / d).divisors.filter (fun m ↦ m.Coprime 6)).card % 2 = 1

private theorem read_admissibilityDilation (k : ℕ) {d : ℕ} (hd : d ≠ 0) :
    read k (admissibilityDilation k d) = project k (dilate d admissibilitySeries) := by
  apply project_eq_iff.mpr
  intro i hi
  simp only [admissibilityDilation, Polynomial.coeff_coe, coeff_toPolynomial, Finset.mem_filter,
    Finset.mem_range, hi, true_and, coeff_dilate hd, coeff_admissibilitySeries_eq_card]
  by_cases hm : d ∣ i
  · simp only [hm, true_and, ite_true]
    rw [← ZMod.natCast_mod ((i / d).divisors.filter (fun m ↦ m.Coprime 6)).card 2]
    split_ifs with h
    · simp [h]
    · have hz : ((i / d).divisors.filter (fun m ↦ m.Coprime 6)).card % 2 = 0 := by omega
      simp [hz]
  · simp [hm]

/-- A window of the sum of all positive divisor dilations. -/
def divisorDilationSum (k D : ℕ) : Finset ℕ :=
  sumRange (fun d ↦ if d ∈ D.divisors then admissibilityDilation k d else ∅) k

private theorem read_divisorDilationSum (k D : ℕ) :
    read k (divisorDilationSum k D) =
      project k (∑ d ∈ D.divisors, dilate d admissibilitySeries) := by
  rw [divisorDilationSum, read_sumRange, map_sum]
  have h (d : ℕ) :
      read k (if d ∈ D.divisors then admissibilityDilation k d else ∅) =
        if d ∈ D.divisors then project k (dilate d admissibilitySeries) else 0 := by
    split_ifs with hd
    · exact read_admissibilityDilation k (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))
    · exact read_empty k
  simp only [h]
  rw [← Finset.sum_filter]
  apply Finset.sum_subset (fun d hd ↦ (Finset.mem_filter.mp hd).2)
  intro d hd hout
  have hdk : k ≤ d := Nat.le_of_not_gt (fun h ↦ hout (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr h, hd⟩))
  rw [← map_zero (project k)]
  apply project_eq_iff.mpr
  intro n hn
  rw [coeff_dilate (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [coeff_admissibilitySeries_eq_card]
  · have hnd : ¬ d ∣ n := fun h ↦ (not_lt_of_ge (Nat.le_of_dvd hnpos h)) (hn.trans_le hdk)
    simp [hnd]

private theorem read_homogeneous {k w : ℕ} {s a b : Finset ℕ}
    {A B T : PowerSeries (ZMod 2)} (hw : degree s ≤ w)
    (ha : read k a = project k A) (hb : read k b = project k B) (hAB : T * B = A) :
    read k (homogeneous k w s a b) =
      project k ((toPolynomial s).eval₂ PowerSeries.C T * B ^ w) := by
  rw [homogeneous, read_sumRange, Polynomial.eval₂_eq_sum_range' PowerSeries.C
    (show (toPolynomial s).natDegree < w + 1 by rwa [natDegree_toPolynomial, Nat.lt_succ_iff]),
    Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_toPolynomial]
  by_cases hm : i ∈ s
  · simp only [hm, ite_true, read_mul, read_pow, ha, hb, map_one, one_mul,
      ← map_pow, ← map_mul]
    rw [← hAB, mul_pow, mul_assoc, ← pow_add, show i + (w - i) = w by omega]
  · simp [hm]

open Polynomial

private noncomputable def etaDenominator : PowerSeries (ZMod 2) := etaProduct (ZMod 2) ^ 12

private noncomputable def etaNumerator : PowerSeries (ZMod 2) :=
  PowerSeries.X * ((etaProduct (ZMod 2)).expand 3 (by decide)) ^ 12

private theorem levelThreeTInv_mul_etaDenominator :
    levelThreeTInv (ZMod 2) * etaDenominator = etaNumerator := by
  rw [levelThreeTInv, etaDenominator, etaNumerator, mul_assoc, ← mul_pow, etaRatioInv, mul_assoc,
    PowerSeries.invOfUnit_mul _ _ (by simp), mul_one]

/-- The numerator of the even Lambert series after clearing its unit denominator. -/
def evenNumeratorWindow (k D : ℕ) (g : Finset ℕ) : Finset ℕ :=
  let a := shift 1 (pow k (etaFactors k 3 k) 12)
  let b := pow k (etaFactors k 1 k) 12
  let w := degree g
  let l := reflect w (euler g)
  add (homogeneous k w l a b) (mul k (homogeneous k w g a b) (divisorDilationSum k D))

private noncomputable def normalization (G : (ZMod 2)[X]) : PowerSeries (ZMod 2) :=
  G.eval₂ PowerSeries.C (levelThreeTInv (ZMod 2)) * etaDenominator ^ G.natDegree

private noncomputable def normalizedNumerator (D : ℕ) (G : (ZMod 2)[X]) : PowerSeries (ZMod 2) :=
  ((eulerDerivative G).reflect G.natDegree).eval₂ PowerSeries.C (levelThreeTInv (ZMod 2)) *
    etaDenominator ^ G.natDegree +
    normalization G * ∑ d ∈ D.divisors, dilate d admissibilitySeries

private theorem read_evenNumeratorWindow (k D : ℕ) (g : Finset ℕ) :
    read k (evenNumeratorWindow k D g) = project k (normalizedNumerator D (toPolynomial g)) := by
  let G := toPolynomial g
  let w := degree g
  let a := shift 1 (pow k (etaFactors k 3 k) 12)
  let b := pow k (etaFactors k 1 k) 12
  let l := reflect w (euler g)
  have hg : G.natDegree = w := natDegree_toPolynomial g
  have ha : read k a = project k etaNumerator := by
    simp only [a, read_shift, read_pow, read_etaFactors_eq_expand k 3 (by decide), etaNumerator,
      map_mul, map_pow, pow_one]
  have hb : read k b = project k etaDenominator := by
    simp only [b, read_pow, read_etaFactors_one, etaDenominator, map_pow]
  have hl : toPolynomial l = (eulerDerivative G).reflect w := by
    simp only [l, toPolynomial_reflect, toPolynomial_euler, G]
  have hw : degree l ≤ w := by
    rw [← natDegree_toPolynomial, hl]
    exact Polynomial.natDegree_reflect_le.trans
      (max_le le_rfl (hg ▸ natDegree_eulerDerivative_le G))
  change read k (add (homogeneous k w l a b) (mul k (homogeneous k w g a b) _)) = _
  rw [read_add, read_mul, read_homogeneous hw ha hb levelThreeTInv_mul_etaDenominator,
    read_homogeneous (show degree g ≤ w from le_rfl) ha hb levelThreeTInv_mul_etaDenominator,
    read_divisorDilationSum, hl]
  simp only [normalizedNumerator, normalization, ← map_mul, ← map_add, natDegree_toPolynomial]
  rfl

private theorem eval₂_coe_powerSeries (P : (ZMod 2)[X]) (s : PowerSeries (ZMod 2)) :
    ((P.eval₂ PowerSeries.C s : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) =
      P.eval₂ HahnSeries.C (s : LaurentSeries (ZMod 2)) := by
  simp only [Polynomial.eval₂_eq_sum_range,
    map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C]

private theorem normalization_constantCoeff {G : (ZMod 2)[X]} (hG : G.eval 0 = 1) :
    (normalization G).constantCoeff = 1 := by
  have heval : (G.eval₂ PowerSeries.C (levelThreeTInv (ZMod 2))).constantCoeff = G.eval 0 := by
    simp only [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, map_mul,
      map_pow, PowerSeries.constantCoeff_C, levelThreeTInv, PowerSeries.constantCoeff_X, zero_mul]
  simp [normalization, etaDenominator, heval, hG]

private theorem normalizedNumerator_eq_mul_evenLambert {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    normalizedNumerator D G = normalization G * evenLambertSeries D := by
  dsimp only
  let P := cmHilbertClassPolynomialModTwo D hD hsq
  let G := edgePolynomial P
  let L := eulerDerivative G
  let t := levelThreeT (ZMod 2)
  let s := levelThreeTInv (ZMod 2)
  let F := HahnSeries.ofPowerSeries ℤ (ZMod 2)
  have hp : P.Monic := monic_cmHilbertClassPolynomialModTwo D hD hsq
  have htord : t.orderTop = ((-1 : ℤ) : WithTop ℤ) := orderTop_levelThreeT_zmod_two
  have ht : t ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.orderTop_zero] at htord
    exact WithTop.top_ne_coe htord
  have : Invertible t := invertibleOfNonzero ht
  have hg : G.eval₂ HahnSeries.C t ≠ 0 :=
    eval₂_ne_zero_of_orderTop_eq_neg_one htord (monic_edgePolynomial hp).ne_zero
  have hR : G.reflect G.natDegree = G := reverse_edgePolynomial hp
  have hreflect (R : (ZMod 2)[X]) (hR : R.natDegree ≤ G.natDegree) :
      (R.reflect G.natDegree).eval₂ HahnSeries.C (s : LaurentSeries (ZMod 2)) =
        R.eval₂ HahnSeries.C t / t ^ G.natDegree := by
    apply (eq_div_iff (pow_ne_zero _ ht)).mpr
    rw [show (s : LaurentSeries (ZMod 2)) = t⁻¹ from coe_levelThreeTInv (ZMod 2)]
    simpa only [invOf_eq_inv] using eval₂_reflect_mul_pow HahnSeries.C t G.natDegree R hR
  have hreflectG := hreflect G le_rfl
  rw [hR] at hreflectG
  have hreflectL := hreflect L (natDegree_eulerDerivative_le G)
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change F (normalizedNumerator D G) = F (normalization G * evenLambertSeries D)
  have heven := coe_evenLambertSeries_eq_edgeQuotient_add_divisors hd hD hsq
  change F (evenLambertSeries D) = L.eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t + _ at heven
  rw [map_mul, heven]
  simp only [normalizedNumerator, normalization, map_add, map_mul, map_pow]
  rw [show (F (G.eval₂ PowerSeries.C s)) = G.eval₂ HahnSeries.C (s : LaurentSeries (ZMod 2))
      from eval₂_coe_powerSeries G s,
    show (F ((L.reflect G.natDegree).eval₂ PowerSeries.C s)) =
      (L.reflect G.natDegree).eval₂ HahnSeries.C (s : LaurentSeries (ZMod 2)) from
      eval₂_coe_powerSeries (L.reflect G.natDegree) s,
    hreflectG, hreflectL, ← map_sum]
  rw [mul_add]
  congr 1
  field_simp [hg, ht]

private theorem mem_evenNumeratorWindow_iff {k n D : ℕ} {g : Finset ℕ} (hn : n < k) :
    n ∈ evenNumeratorWindow k D g ↔ (normalizedNumerator D (toPolynomial g)).coeff n ≠ 0 := by
  have he := project_eq_iff.mp (read_evenNumeratorWindow k D g) n hn
  rw [Polynomial.coeff_coe, coeff_toPolynomial] at he
  rw [← he]
  by_cases hm : n ∈ evenNumeratorWindow k D g <;> simp [hm]

private theorem order_normalizedNumerator {D m : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (hsq : Squarefree D) (hm : IsLeast (ParityMultipliers D 0) m) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    (normalizedNumerator D G).order = m := by
  dsimp only
  rw [normalizedNumerator_eq_mul_evenLambert hd hD hsq, PowerSeries.order_mul,
    order_evenLambertSeries_eq_iff.mpr hm, show
      (normalization (edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq))).order = 0 by
    apply PowerSeries.order_eq_nat.mpr
    refine ⟨?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      normalization_constantCoeff
        (eval_zero_edgePolynomial (monic_cmHilbertClassPolynomialModTwo D hD hsq))]
    exact one_ne_zero,
    zero_add]

private def computedEdge (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : Finset ℕ :=
  binaryEdgeFromCoefficients (cmHilbertClassCoefficients D hD hsq)

private theorem toPolynomial_computedEdge (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    toPolynomial (computedEdge D hD hsq) =
      edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq) :=
  toPolynomial_binaryEdgeFromCoefficients (monic_cmHilbertClassPolynomialInt D hD hsq)
    (getD_cmHilbertClassCoefficients_eq D hD hsq)

private def computedBound (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : ℕ :=
  (12 * ((cmHilbertClassCoefficients D hD hsq).length - 1) + 2) *
    ∏ p ∈ D.primeFactors, (p + 1)

private theorem computedBound_eq (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    computedBound D hD hsq = (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1) := by
  rw [computedBound, length_cmHilbertClassCoefficients, Nat.add_sub_cancel,
    natDegree_cmHilbertClassPolynomialInt]

private theorem boundedWindow_exists (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    ∃ n : ℕ, n ≤ computedBound D hD hsq ∧
      n ∈ evenNumeratorWindow (n + 1) D (computedEdge D hD hsq) := by
  have hd : 0 < D := by omega
  obtain ⟨m, hm, hb⟩ := exists_isLeast_evenParityMultiplier_le hd hD hsq
  have ho := order_normalizedNumerator hd hD hsq hm
  refine ⟨m, (computedBound_eq D hD hsq).symm ▸ hb, ?_⟩
  rw [mem_evenNumeratorWindow_iff (Nat.lt_succ_self _), toPolynomial_computedEdge]
  exact (PowerSeries.order_eq_nat.mp ho).1

/-- The first nonzero coefficient in the bounded, normalized even-series window. Each test
computes only the coefficients up to that exponent, and does not count partitions. -/
def squarefreeEvenMultiplierOfWindow (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : ℕ :=
  let cs := cmHilbertClassCoefficients D hD hsq
  let g := binaryEdgeFromCoefficients cs
  let bound := (12 * (cs.length - 1) + 2) * ∏ p ∈ D.primeFactors, (p + 1)
  Nat.find (show ∃ n : ℕ, n ≤ bound ∧ n ∈ evenNumeratorWindow (n + 1) D g from
    boundedWindow_exists D hD hsq)

/-- The finite computation returns exactly the least even multiplier. -/
theorem isLeast_squarefreeEvenMultiplierOfWindow {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D) :
    IsLeast (ParityMultipliers D 0) (squarefreeEvenMultiplierOfWindow D hD hsq) := by
  have hd : 0 < D := by omega
  obtain ⟨m, hm, hb⟩ := exists_isLeast_evenParityMultiplier_le hd hD hsq
  have ho := order_normalizedNumerator hd hD hsq hm
  obtain ⟨hcoeff, hzero⟩ := PowerSeries.order_eq_nat.mp ho
  suffices he : Nat.find (boundedWindow_exists D hD hsq) = m by
    change IsLeast (ParityMultipliers D 0) (Nat.find (boundedWindow_exists D hD hsq))
    rwa [he]
  apply Nat.le_antisymm
  · refine Nat.find_min' (boundedWindow_exists D hD hsq)
      ⟨(computedBound_eq D hD hsq).symm ▸ hb, ?_⟩
    rw [mem_evenNumeratorWindow_iff (Nat.lt_succ_self _), toPolynomial_computedEdge]
    exact hcoeff
  · by_contra! hlt
    have hx := (Nat.find_spec (boundedWindow_exists D hD hsq)).2
    rw [mem_evenNumeratorWindow_iff (Nat.lt_succ_self _), toPolynomial_computedEdge] at hx
    exact hx (hzero _ hlt)

end NewmanParity.BinarySeriesWindow

namespace NewmanParity

open BinarySeriesWindow

/-- Use the degree gap and least prime factor in the distinct case; in the tie case,
use the first nonzero coefficient of the checked finite binary window. -/
def squarefreeEvenMultiplierComputed (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) : ℕ :=
  let cs := cmHilbertClassCoefficients D hD hsq
  let r := (parityDegreeGapsFromCoefficients cs).2
  if r = D.minFac then squarefreeEvenMultiplierOfWindow D hD hsq else min r D.minFac

/-- The executable output is least and has the prescribed Laurent order, with both square-free
cases and the effective bound. The actual coefficient provider is part of the computation. -/
theorem squarefreeEvenMultiplierComputed_spec {D : ℕ} (hD : D % 24 = 23) (hsq : Squarefree D) :
    let G := edgePolynomial (cmHilbertClassPolynomialModTwo D hD hsq)
    let L := eulerDerivative G
    let t := levelThreeT (ZMod 2)
    let r := cmEvenDegreeCandidate D hD hsq
    let m := squarefreeEvenMultiplierComputed D hD hsq
    IsLeast (ParityMultipliers D 0) m ∧
      ((L.eval₂ HahnSeries.C t / G.eval₂ HahnSeries.C t) +
        ∑ d ∈ D.divisors, (dilate d admissibilitySeries : LaurentSeries (ZMod 2))).orderTop =
        ((m : ℤ) : WithTop ℤ) ∧
      (r ≠ D.minFac → m = min r D.minFac) ∧
      (r = D.minFac → D.minFac < m ∧
        m ≤ (12 * cmClassNumber D + 2) * ∏ p ∈ D.primeFactors, (p + 1)) := by
  dsimp only
  have hd : 0 < D := by omega
  obtain ⟨_, _, m, hm, hord, hdistinct, htie⟩ := prescribe_partitionParity_squarefree hd hD hsq
  suffices he : squarefreeEvenMultiplierComputed D hD hsq = m by
    rw [he]
    exact ⟨hm, hord, hdistinct, htie⟩
  rw [squarefreeEvenMultiplierComputed]
  dsimp only
  rw [parityDegreeGapsFromHilbertCoefficients_eq hD hsq
    (getD_cmHilbertClassCoefficients_eq D hD hsq)]
  dsimp only
  split_ifs with heq
  · exact (isLeast_squarefreeEvenMultiplierOfWindow hD hsq).unique hm
  · exact (hdistinct heq).symm

end NewmanParity
