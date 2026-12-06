import NewmanParity.CosetSlashSymmetric
import NewmanParity.CosetSlashSturm
import NewmanParity.DiscriminantDilate
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A modular equation for the reduced discriminant dilate

The actual translates of `Δ(mz)` form the roots of a monic equation. The
coefficient of complementary index `r` is a level-one form of weight `12r`;
in characteristic two its series is a polynomial in `Δ(q)` of degree at
most `r`. Every coefficient descends from the common width `m` to width one.
-/

open UpperHalfPlane ModularForm PowerSeries
open scoped MatrixGroups ModularForm BigOperators

namespace NewmanParity

private theorem expand_injective' {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand (R := R) m hm) := by
  intro F G h
  ext n
  have hc := congrArg (PowerSeries.coeff (m * n)) h
  simpa only [PowerSeries.coeff_expand_mul] using hc

set_option maxHeartbeats 600000 in
-- This uses the whole family of translated forms and their dependent weights.
/-- A monic relation over the cyclotomic residue field, written in its finite
sum form. The coefficient at power `i` has degree at most the complementary
weight index in the reduced discriminant. -/
theorem exists_discriminantDilate_relation_cyclotomic (m : ℕ) [NeZero m] (hm : Odd m) :
    ∃ M : ℕ, ∃ B : ℕ → Polynomial (CyclotomicCuspRing.k m),
      (∀ i < M, (B i).natDegree ≤ M - i) ∧
      ((deltaSeries (CyclotomicCuspRing.k m)).expand m (NeZero.ne _)) ^ M +
        ∑ i ∈ Finset.range M, (B i).eval₂ PowerSeries.C (deltaSeries _) *
          ((deltaSeries (CyclotomicCuspRing.k m)).expand m (NeZero.ne _)) ^ i = 0 := by
  classical
  let Γ := CongruenceSubgroup.Gamma0 m
  let Q := SL(2, ℤ) ⧸ Γ
  let _ : Fintype Q := Fintype.ofFinite _
  let _ := CongruenceSubgroup.Gamma_normal m
  let A := CyclotomicCuspRing.A m
  let K := CyclotomicCuspRing.k m
  let c := CyclotomicCuspRing.embed m
  let ρ := CyclotomicCuspRing.reduce m
  let f := discriminantDilateForm m
  let hm₀ := NeZero.ne m
  have hc := CyclotomicCuspRing.embed_injective m
  have hmp : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm₀
  have hper : (m : ℝ) ∈ (CongruenceSubgroup.Gamma m : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma]
    exact AddSubgroup.mem_zmultiples _
  have hper₁ : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [show Γ = CongruenceSubgroup.Gamma0 m from rfl, CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  choose P hP using exists_discriminantDilate_cuspLift m hm
  let S (r : ℕ) : PowerSeries A :=
    ∑ s ∈ (Finset.univ : Finset Q).powersetCard r, ∏ q ∈ s, P q
  have hS (r : ℕ) : PowerSeries.map c (S r) =
      (qExpansion 1 (cosetSlashSymmetric f r)).expand m hm₀ := by
    rw [← qExpansion_nat_eq_expand one_mem_strictPeriods_SL _ m hm₀]
    rw [qExpansion_cosetSlashSymmetric (CongruenceSubgroup.Gamma_le_Gamma0 m) hmp hper f r]
    simp only [S, map_sum, map_prod]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun q _ ↦ hP q
  choose F hF hwidth using fun r ↦ exists_lift_of_map_eq_expand hc hm₀ (hS r)
  choose B hB hδ using fun r ↦ exists_polynomial_delta_of_levelOne_reduction c hc ρ r
    (cosetSlashSymmetric f r) (F r) (hF r)
  let M := Fintype.card Q
  let P₀ : Polynomial (PowerSeries K) :=
    ∏ q : Q, (Polynomial.X + Polynomial.C (PowerSeries.map ρ (P q)))
  let δ := deltaSeries K
  let y := δ.expand m hm₀
  refine ⟨M, fun i ↦ B (M - i), fun i _ ↦ hB _, ?_⟩
  change y ^ M + ∑ i ∈ Finset.range M, (B (M - i)).eval₂ PowerSeries.C δ * y ^ i = 0
  apply expand_injective' hm₀
  rw [map_zero, map_add, map_pow, map_sum]
  have hcoeff (i : ℕ) (hi : i ≤ M) : P₀.coeff i =
      ((B (M - i)).eval₂ PowerSeries.C δ).expand m hm₀ := by
    rw [← hδ, ← PowerSeries.map_expand, hwidth]
    dsimp only [P₀]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [M] using hi)]
    simp only [S, map_sum, map_prod, Finset.card_univ, M]
  have hmonic : P₀.Monic := Polynomial.monic_prod_of_monic _ _ fun q _ ↦ Polynomial.monic_X_add_C _
  have hdeg : P₀.natDegree = M := by
    dsimp only [P₀, M]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun q _ ↦ Polynomial.monic_X_add_C _)]
    simp
  have htop : P₀.coeff M = 1 := by rw [← hdeg, Polynomial.coeff_natDegree, hmonic]
  have he : P₀.eval (y.expand m hm₀) = 0 := by
    let q₀ : Q := QuotientGroup.mk (1 : SL(2, ℤ))
    have hP₀ : P q₀ = ((deltaSeries A).expand m hm₀).expand m hm₀ := by
      apply PowerSeries.map_injective c hc
      rw [hP, PowerSeries.map_expand, PowerSeries.map_expand, map_deltaSeries]
      have he : cosetSlash Γ f q₀ = f := by simp [q₀]
      rw [he, qExpansion_nat_eq_expand hper₁ f m hm₀, qExpansion_discriminantDilateForm]
    have hz : PowerSeries.map ρ (P q₀) = y.expand m hm₀ := by
      rw [hP₀, PowerSeries.map_expand, PowerSeries.map_expand, map_deltaSeries]
    let ev := Polynomial.evalRingHom (y.expand m hm₀)
    change ev P₀ = 0
    dsimp only [P₀]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ q₀)
    change (Polynomial.X + Polynomial.C (PowerSeries.map ρ (P q₀))).eval (y.expand m hm₀) = 0
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, hz]
    rw [← two_mul, show (2 : PowerSeries K) = (PowerSeries.C (2 : K)) from rfl,
      show (2 : K) = 0 from CharP.cast_eq_zero K 2, map_zero, zero_mul]
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, htop, one_mul, add_comm] at he
  rw [← he]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [map_mul, map_pow, hcoeff i (Nat.le_of_lt (Finset.mem_range.mp hi))]

section Descend

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

private noncomputable def seriesProjection (L : K →ₗ[ZMod 2] ZMod 2) :
    PowerSeries K →+ PowerSeries (ZMod 2) where
  toFun := fun P ↦ PowerSeries.mk fun n ↦ L (P.coeff n)
  map_zero' := by ext n; simp
  map_add' := by intro P Q; ext n; simp

private theorem coeff_seriesProjection (L : K →ₗ[ZMod 2] ZMod 2) (P : PowerSeries K) (n : ℕ) :
    (seriesProjection L P).coeff n = L (P.coeff n) := by simp [seriesProjection]

private theorem seriesProjection_map (L : K →ₗ[ZMod 2] ZMod 2)
    (hL : ∀ a : ZMod 2, L (algebraMap (ZMod 2) K a) = a) (P : PowerSeries (ZMod 2)) :
    seriesProjection L (PowerSeries.map (algebraMap (ZMod 2) K) P) = P := by
  ext n
  rw [coeff_seriesProjection, PowerSeries.coeff_map, hL]

private theorem seriesProjection_mul_map (L : K →ₗ[ZMod 2] ZMod 2)
    (P : PowerSeries K) (Q : PowerSeries (ZMod 2)) :
    seriesProjection L (P * PowerSeries.map (algebraMap (ZMod 2) K) Q) = seriesProjection L P * Q := by
  ext n
  rw [coeff_seriesProjection, PowerSeries.coeff_mul, map_sum, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [PowerSeries.coeff_map, coeff_seriesProjection, mul_comm (P.coeff a.1),
    ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem seriesProjection_C (L : K →ₗ[ZMod 2] ZMod 2) (a : K) :
    seriesProjection L (C a) = C (L a) := by
  ext n
  rw [coeff_seriesProjection, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

private theorem seriesProjection_eval_delta (L : K →ₗ[ZMod 2] ZMod 2)
    (B : Polynomial K) {n : ℕ} (hn : B.natDegree < n) :
    seriesProjection L (B.eval₂ PowerSeries.C (deltaSeries K)) =
      (∑ j ∈ Finset.range n, Polynomial.monomial j (L (B.coeff j))).eval₂ PowerSeries.C
        (deltaSeries (ZMod 2)) := by
  rw [Polynomial.eval₂_eq_sum_range' _ hn]
  change _ = Polynomial.eval₂RingHom PowerSeries.C (deltaSeries (ZMod 2)) _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : deltaSeries K ^ j =
      PowerSeries.map (algebraMap (ZMod 2) K) (deltaSeries (ZMod 2) ^ j) := by simp
  rw [he, seriesProjection_mul_map, seriesProjection_C]
  exact (Polynomial.eval₂_monomial _ _).symm

end Descend

/-- The monic equation for the actual odd discriminant dilate descends to
binary coefficients. A linear projection of the residue field to its prime
field preserves the leading coefficient and commutes with the binary series. -/
theorem exists_discriminantDilate_relation_modTwo (m : ℕ) [NeZero m] (hm : Odd m) :
    ∃ M : ℕ, ∃ B : ℕ → Polynomial (ZMod 2),
      (∀ i < M, (B i).natDegree ≤ M - i) ∧
      ((deltaSeries (ZMod 2)).expand m (NeZero.ne _)) ^ M +
        ∑ i ∈ Finset.range M, (B i).eval₂ PowerSeries.C (deltaSeries _) *
          ((deltaSeries (ZMod 2)).expand m (NeZero.ne _)) ^ i = 0 := by
  classical
  let K := CyclotomicCuspRing.k m
  let ι := CyclotomicCuspRing.fromBinary m
  let _ : Algebra (ZMod 2) K := ι.toAlgebra
  let L := (Algebra.linearMap (ZMod 2) K).leftInverse
  have hL (a : ZMod 2) : L (ι a) = a :=
    LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr ι.injective) a
  obtain ⟨M, B, hB, rel⟩ := exists_discriminantDilate_relation_cyclotomic m hm
  let B' (i : ℕ) := ∑ j ∈ Finset.range (M - i + 1), Polynomial.monomial j (L ((B i).coeff j))
  refine ⟨M, B', ?_, ?_⟩
  · intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · let y := (deltaSeries (ZMod 2)).expand m (NeZero.ne m)
    have hy : PowerSeries.map ι y = (deltaSeries K).expand m (NeZero.ne m) := by
      dsimp only [y]
      rw [PowerSeries.map_expand, map_deltaSeries]
    rw [← hy] at rel
    have h := congrArg (seriesProjection L) rel
    change seriesProjection L (_ + _) = seriesProjection L 0 at h
    rw [map_add, map_sum, map_zero, ← map_pow] at h
    rw [show seriesProjection L (PowerSeries.map ι (y ^ M)) = y ^ M from
      seriesProjection_map L hL _] at h
    convert h using 2
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change _ = seriesProjection L ((B i).eval₂ PowerSeries.C (deltaSeries K) * (PowerSeries.map ι y)^i)
    rw [← (PowerSeries.map ι).map_pow]
    have hs := seriesProjection_mul_map L ((B i).eval₂ PowerSeries.C (deltaSeries K)) (y ^ i)
    change seriesProjection L (_ * PowerSeries.map ι (y ^ i)) = _ at hs
    rw [hs, seriesProjection_eval_delta L (B i)
      (Nat.lt_succ_of_le (hB i (Finset.mem_range.mp hi)))]

end NewmanParity
