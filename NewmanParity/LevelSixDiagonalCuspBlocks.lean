module

public import NewmanParity.LevelSixDeterminantCuspData
import all NewmanParity.LevelSixCuspIndex
import all NewmanParity.LevelSixHauptmodulCusps
import all NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.IntegerScaleCusps
import NewmanParity.LevelSixCuspInjectivity
import Mathlib.Tactic.Linarith

/-!
# Complete translation blocks in the diagonal expansion

The cusp translation and the Hermite upper-right entry together make one
complete residue interval modulo the effective denominator. The only
identically zero affine factor in such a block is the identity translate
when the numerator and denominator are equal.
-/

public section

open Complex Filter ModularGroup UpperHalfPlane
open scoped BigOperators MatrixGroups

namespace NewmanParity

/-- A full translation block, with each shift represented separately by
an element of `Fin (d * levelSixCuspWidth i)`. -/
@[ext] structure LevelSixDeterminantCuspBlock (n : ℕ) where
  i : Fin 4
  a : ℕ
  d : ℕ
  a_pos : 0 < a
  d_pos : 0 < d
  det_eq : a * d = n
  width_dvd_a : levelSixCuspWidth i ∣ a

/-- The denominator of the affine parameter for this block. -/
@[expose] def LevelSixDeterminantCuspBlock.den {n : ℕ} (B : LevelSixDeterminantCuspBlock n) : ℕ :=
  B.d * levelSixCuspWidth B.i

/-- Every effective denominator is positive. -/
theorem LevelSixDeterminantCuspBlock.den_pos {n : ℕ} (B : LevelSixDeterminantCuspBlock n) :
    0 < B.den := Nat.mul_pos B.d_pos (levelSixCuspWidth_pos B.i)

private def LevelSixDeterminantCuspData.toBlock {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    LevelSixDeterminantCuspBlock n :=
  ⟨x.cusp.val.1, x.a, x.d, x.a_pos, Nat.zero_lt_of_lt x.b_lt_d, x.det_eq, x.width_dvd_a⟩

private def LevelSixDeterminantCuspData.toBlockShift {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    Fin x.toBlock.den := ⟨x.b + x.d * x.cusp.val.2.val, by
  change x.b + x.d * x.cusp.val.2.val < x.d * levelSixCuspWidth x.cusp.val.1
  calc
    _ < x.d + x.d * x.cusp.val.2.val := Nat.add_lt_add_right x.b_lt_d _
    _ = x.d * (x.cusp.val.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left x.d (Nat.succ_le_of_lt x.cusp.property)⟩

private def LevelSixDeterminantCuspBlock.toCuspData {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) : LevelSixDeterminantCuspData n := by
  have hk : k.val / B.d < levelSixCuspWidth B.i := by
    apply (Nat.div_lt_iff_lt_mul B.d_pos).mpr
    simpa only [LevelSixDeterminantCuspBlock.den, Nat.mul_comm] using k.isLt
  have hwidth : levelSixCuspWidth B.i ≤ 6 := Nat.le_of_dvd (by decide)
    (levelSixCuspWidth_dvd B.i)
  exact ⟨⟨(B.i, ⟨k.val / B.d, hk.trans_le hwidth⟩), hk⟩,
    B.a, k.val % B.d, B.d, B.a_pos, Nat.mod_lt _ B.d_pos, B.det_eq, B.width_dvd_a⟩

/-- The combined shifts are exactly the full residue interval in every block. -/
def levelSixDeterminantCuspBlockEquiv (n : ℕ) :
    LevelSixDeterminantCuspData n ≃ (Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) where
  toFun x := ⟨x.toBlock, x.toBlockShift⟩
  invFun x := x.1.toCuspData x.2
  left_inv x := by
    apply LevelSixDeterminantCuspData.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (x.b + x.d * x.cusp.val.2.val) / x.d = x.cusp.val.2.val
        rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.b_lt_d),
          Nat.div_eq_of_lt x.b_lt_d, zero_add]
    · rfl
    · change (x.b + x.d * x.cusp.val.2.val) % x.d = x.b
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.b_lt_d]
    · rfl
  right_inv := by
    rintro ⟨B, k⟩
    change (⟨B, ⟨k.val % B.d + B.d * (k.val / B.d), _⟩⟩ :
      Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) = ⟨B, k⟩
    congr 1
    exact Fin.ext (Nat.mod_add_div k.val B.d)

/-- The actual affine point for one shift in a block. -/
noncomputable def LevelSixDeterminantCuspBlock.point {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) (z : ℍ) : ℍ :=
  positiveAffine B.a k.val B.den (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos) z

/-- The point is exactly the affine parameter with numerator `a*z+k` and
positive integer denominator `d*w`. -/
theorem LevelSixDeterminantCuspBlock.point_coe {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) (z : ℍ) : (B.point k z : ℂ) = ((B.a : ℂ) * (z : ℂ) + k.val) / B.den := by
  rw [LevelSixDeterminantCuspBlock.point]
  simpa only [Int.cast_natCast] using positiveAffine_coe B.a k.val B.den
    (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos) z

private theorem LevelSixDeterminantCuspBlock.point_im {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) (z : ℍ) : (B.point k z).im = ((B.a : ℝ) * z.im) / B.den := by
  change ((B.point k z : ℂ)).im = _
  rw [B.point_coe, ← Complex.ofReal_natCast B.den, Complex.div_ofReal_im]
  simp [Complex.add_im, Complex.mul_im]

private theorem LevelSixDeterminantCuspBlock.tendsto_point {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) :
    Tendsto (B.point k) atImInfty atImInfty :=
  positiveAffine_tendsto B.a k.val B.den (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos)

/-- The diagonal factor in block coordinates is the actual difference of
Hauptmodul values, evaluated at the indicated affine point. -/
theorem LevelSixDeterminantCuspBlock.diagonalFactor_eq {n : ℕ} (hn : 0 < n)
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn
        ((levelSixDeterminantCuspBlockEquiv n).symm ⟨B, k⟩).coset z =
      levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) := by
  change levelSixDeterminantDiagonalFactor hn (B.toCuspData k).coset z = _
  rw [(B.toCuspData k).diagonalFactor_eq]
  have hd : (B.d : ℂ) * (levelSixCuspWidth B.i : ℂ) = (B.den : ℂ) := by
    rw [LevelSixDeterminantCuspBlock.den, Nat.cast_mul]
  change levelSixAnalyticJ z - levelSixAnalyticJ (ofComplex
    (((B.a : ℂ) * (z : ℂ) + (↑(k.val % B.d) : ℂ) +
        (B.d : ℂ) * (↑(k.val / B.d) : ℂ)) /
      ((B.d : ℂ) * (levelSixCuspWidth B.i : ℂ)))) = _
  have h := congrArg (fun x : ℕ ↦ (x : ℂ)) (Nat.mod_add_div k.val B.d)
  push_cast at h
  rw [hd, add_assoc, h, ← B.point_coe, ofComplex_apply]

/-- A complete block omits exactly its identity translate, if there is one. -/
theorem LevelSixDeterminantCuspBlock.factor_eq_zero_iff {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) (k : Fin B.den) :
    (fun z ↦ levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z)) = 0 ↔
      B.a = B.den ∧ k.val = 0 := by
  constructor
  · intro hzero
    obtain ⟨Y, hY⟩ := levelSixAnalyticJ_eq_of_high_mem_translation_orbit
    have he : ∀ᶠ z : ℍ in atImInfty, Y < z.im :=
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).eventually_gt_atTop Y
    obtain ⟨z, hz, hv⟩ := (he.and ((B.tendsto_point k).eventually he)).exists
    have hJ : levelSixAnalyticJ z = levelSixAnalyticJ (B.point k z) :=
      sub_eq_zero.mp (congrFun hzero z)
    obtain ⟨m, hm⟩ := hY hz hv hJ
    have hi := congrArg UpperHalfPlane.im hm
    rw [modular_T_zpow_smul, vadd_im, B.point_im] at hi
    have hdR : (0 : ℝ) < B.den := by exact_mod_cast B.den_pos
    have hA : B.a = B.den := by
      have hh := (eq_div_iff hdR.ne').mp hi
      have hc : (B.a : ℝ) = B.den := by
        apply mul_right_cancel₀ z.im_pos.ne'
        linarith only [hh]
      exact_mod_cast hc
    refine ⟨hA, ?_⟩
    have ht := congrArg ((↑) : ℍ → ℂ) hm
    rw [coe_T_zpow_smul_eq, B.point_coe, hA] at ht
    have hdC : (B.den : ℂ) ≠ 0 := by exact_mod_cast B.den_pos.ne'
    have hg : (m : ℂ) = (k.val : ℂ) / (B.den : ℂ) := by
      rw [add_div, mul_div_cancel_left₀ _ hdC] at ht
      exact add_left_cancel ht
    have hgR := congrArg Complex.re hg
    rw [← Complex.ofReal_natCast B.den, Complex.div_ofReal_re, Complex.natCast_re,
      Complex.intCast_re] at hgR
    have h₀ : (0 : ℤ) ≤ m := by
      exact_mod_cast (show (0 : ℝ) ≤ m from hgR ▸ div_nonneg (by positivity) hdR.le)
    have h₁ : m < (1 : ℤ) := by
      exact_mod_cast (show (m : ℝ) < 1 from hgR ▸ (div_lt_one hdR).mpr (by exact_mod_cast k.isLt))
    have hm₀ : m = 0 := by omega
    rw [hm₀, Int.cast_zero, eq_comm, div_eq_zero_iff, or_iff_left hdC] at hg
    exact_mod_cast hg
  · rintro ⟨ha, hk⟩
    funext z
    have he : B.point k z = z := by
      apply UpperHalfPlane.ext
      rw [B.point_coe, ha, hk, Nat.cast_zero, add_zero]
      exact mul_div_cancel_left₀ _ (by exact_mod_cast B.den_pos.ne')
    simp only [he, sub_self, Pi.zero_apply]

private noncomputable def levelSixDiagonalBlockIndexEquiv {n : ℕ} (hn : 0 < n) :
    (Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) ≃ LevelSixDeterminantCoset n :=
  (levelSixDeterminantCuspBlockEquiv n).symm.trans (levelSixDeterminantCuspDataEquiv hn)

/-- There are finitely many block coordinates for a positive determinant. -/
theorem finite_levelSixDeterminantCuspBlock {n : ℕ} (hn : 0 < n) :
    Finite (LevelSixDeterminantCuspBlock n) := by
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let e := levelSixDiagonalBlockIndexEquiv hn
  refine Finite.of_injective (fun B : LevelSixDeterminantCuspBlock n ↦ e ⟨B, ⟨0, B.den_pos⟩⟩)
    (fun _ _ h ↦ congrArg Sigma.fst (e.injective h))

/-- The exact reduced product in cusp blocks. The missing identity term
is represented by `1`, so that every block uses the whole interval `Fin B.den`. -/
@[expose] noncomputable def levelSixDiagonalCuspBlockProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  exact ∏ B : LevelSixDeterminantCuspBlock n, ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) else 1

/-- The actual determinant product is exactly the cusp-block product, with
no representatives added or discarded other than the identically zero factors. -/
theorem levelSixDeterminantDiagonalProduct_eq_cuspBlocks {n : ℕ} (hn : 0 < n) (z : ℍ) :
    levelSixDeterminantDiagonalProduct hn z = levelSixDiagonalCuspBlockProduct hn z := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  let X := Σ B : LevelSixDeterminantCuspBlock n, Fin B.den
  let e := levelSixDiagonalBlockIndexEquiv hn
  let f (x : X) (w : ℍ) := levelSixAnalyticJ w - levelSixAnalyticJ (x.1.point x.2 w)
  let p (x : X) := ¬ (x.1.a = x.1.den ∧ x.2.val = 0)
  have hfac (x : X) : levelSixDeterminantDiagonalFactor hn (e x) = f x := by
    funext w
    unfold e levelSixDiagonalBlockIndexEquiv
    rw [Equiv.trans_apply, levelSixDeterminantCuspDataEquiv_apply]
    exact x.1.diagonalFactor_eq hn x.2 w
  let E : Subtype p ≃ LevelSixMovingDeterminantCoset hn := e.subtypeEquiv (by
    intro x
    change p x ↔ levelSixDeterminantDiagonalFactor hn (e x) ≠ 0
    rw [hfac]
    exact not_congr (x.1.factor_eq_zero_iff x.2).symm)
  let : Fintype (Subtype p) := Fintype.ofFinite _
  calc
    levelSixDeterminantDiagonalProduct hn z = ∏ x : Subtype p, f x.val z := by
      change (∏ C : LevelSixMovingDeterminantCoset hn,
        levelSixDeterminantDiagonalFactor hn C.val z) = _
      symm
      exact Fintype.prod_equiv E (fun x ↦ f x.val z)
        (fun C ↦ levelSixDeterminantDiagonalFactor hn C.val z)
        (fun x ↦ (congrFun (hfac x.val) z).symm)
    _ = ∏ x : X, if p x then f x z else 1 := by
      rw [← Finset.prod_filter]
      symm
      exact Finset.prod_subtype _ (fun x ↦ by simp) (fun x ↦ f x z)
    _ = levelSixDiagonalCuspBlockProduct hn z := by
      rw [Fintype.prod_sigma]
      rfl

end NewmanParity
