module

public import NewmanParity.LevelSixDiagonalResiduePairing
public import NewmanParity.LevelSixWeightFourTransport
import all NewmanParity.LevelSixDiagonalResiduePairing
import all NewmanParity.LevelSixTwistedWitnessCount
import all NewmanParity.LevelSixFixedMobius
import all NewmanParity.LevelSixDiagonalResidue
import Mathlib.Tactic.FieldSimp

/-!
# Resolving a ramified residue into actual projective witnesses

The reference value is independent of the choice of a fixing witness.
At order two, the other witness has negative multiplier, so the two
simple-residue terms together account for the entire ramified residue.
-/

public section

open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

private abbrev rawPos {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LevelSixNormalizedTwistedFixed hn z) : 0 < levelSixAtkinDegree M.atTwo M.atThree * n :=
  Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn

/-- The actual positive real Möbius matrix of a normalized raw fixed matrix. -/
noncomputable abbrev LevelSixNormalizedTwistedFixed.realMatrix {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LevelSixNormalizedTwistedFixed hn z) :=
  M.raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos M.atTwo M.atThree) hn)

private theorem rawReal_det_pos {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LevelSixNormalizedTwistedFixed hn z) : 0 < M.realMatrix.det.val := by
  rw [M.raw.realMatrix_det]
  exact_mod_cast (rawPos M)

private theorem witness_equiv_rel {n : ℕ} {hn : 0 < n} {z : ℍ}
    (W : LevelSixVanishingTwistedWitness hn z) :
    TwistWitnessRel W (levelSixTwistedWitnessEquiv hn z W) := by
  change TwistWitnessRel W (Classical.choose (vanishingTwistedWitness_rel_exists W))
  exact Classical.choose_spec (vanishingTwistedWitness_rel_exists W)

/-- The unique positive-lower-left raw matrix for a fixed-transform witness. -/
noncomputable def levelSixFixedRawOfWitness {n : ℕ} {hn : 0 < n}
    {C : LevelSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) :
    LevelSixNormalizedTwistedFixed hn z :=
  levelSixTwistedWitnessEquiv hn z ⟨C, g.val, g.property⟩

private theorem levelSixFixedRawOfWitness_act {n : ℕ} {hn : 0 < n}
    {C : LevelSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) (w : ℍ) :
    (levelSixFixedRawOfWitness g).realMatrix • w =
      g.val.val ((Quotient.out C.val).realMatrix hn • w) :=
  (witness_equiv_rel ⟨C, g.val, g.property⟩).2 w

private noncomputable def witnessMultiplier {n : ℕ} {hn : 0 < n}
    {C : LevelSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) : ℂ :=
  fixedMobiusMultiplier ((levelSixFixedRawOfWitness g).realMatrix) z

private theorem witnessMultiplier_mul {n : ℕ} {hn : 0 < n}
    {C : LevelSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z)
    (s : levelSixProjectiveGroup) (hs : s.val z = z)
    {B : GL (Fin 2) ℝ} (hB : 0 < B.det.val) (hact : ∀ w : ℍ, B • w = s.val w) :
    witnessMultiplier (⟨s * g.val, by
      change s.val (g.val.val ((Quotient.out C.val).realMatrix hn • z)) = z
      rw [g.property, hs]⟩ : LevelSixDiagonalFixedWitness hn (Quotient.out C.val) z) =
        fixedMobiusMultiplier B z * witnessMultiplier g := by
  let G := Quotient.out C.val
  let g' : LevelSixDiagonalFixedWitness hn G z := ⟨s * g.val, by
    change s.val (g.val.val (G.realMatrix hn • z)) = z
    exact (congrArg s.val g.property).trans hs⟩
  let A := (levelSixFixedRawOfWitness g).realMatrix
  let A' := (levelSixFixedRawOfWitness g').realMatrix
  change fixedMobiusMultiplier A' z = fixedMobiusMultiplier B z * fixedMobiusMultiplier A z
  have wf (w : ℍ) : A' • w = B • (A • w) := by
    rw [show A' • w = _ from levelSixFixedRawOfWitness_act g' w, hact,
      show A • w = _ from levelSixFixedRawOfWitness_act g w]
    rfl
  have hz : B • z = z := (hact z).trans hs
  let w : ℍ := (1 : ℝ) +ᵥ z
  have hw : (w : ℂ) - (z : ℂ) ≠ 0 := by
    change (1 : ℂ) + (z : ℂ) - (z : ℂ) ≠ 0
    simp
  have hCay : fixedCayley z w ≠ 0 := div_ne_zero hw (sub_ne_zero.mpr (cayley_conj_ne z w))
  apply mul_right_cancel₀ hCay
  calc
    _ = fixedCayley z (A' • w : ℍ) :=
      (fixedCayley_smul A' (rawReal_det_pos (levelSixFixedRawOfWitness g')) z
        (levelSixFixedRawOfWitness g').fixes w).symm
    _ = _ := by
      rw [wf, fixedCayley_smul B hB z hz,
        fixedCayley_smul A (rawReal_det_pos (levelSixFixedRawOfWitness g)) z
          (levelSixFixedRawOfWitness g).fixes,
        mul_assoc]

/-- The residue of a factor resolved into its actual projective fixed
witnesses. This uses every witness once; the ordinary factor is counted
only once on the analytic side even at order two. -/
theorem exists_analyticAt_levelSixDiagonalWitness_sumResidues {n : ℕ} {hn : 0 < n}
    {z : ℍ} (C : LevelSixMovingDeterminantCoset hn)
    (hC : levelSixDeterminantDiagonalFactor hn C.val z = 0) :
    let G := Quotient.out C.val
    let W := LevelSixDiagonalFixedWitness hn G z
    letI : Finite W := finite_levelSixDiagonalFixedWitness hn G z
    letI : Fintype W := Fintype.ofFinite W
    ∀ g : W, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (z : ℂ) ∧
      H (z : ℂ) = ∑ h : W, (levelSixFixedRawOfWitness h).simpleWeightFourResidue ∧
      (fun w ↦ (w - (z : ℂ)) *
        levelSixDiagonalWeightFourKernel n (levelSixFixedRawOfWitness g).realMatrix w)
          =ᶠ[𝓝[≠] (z : ℂ)] H := by
  classical
  dsimp only
  let G := Quotient.out C.val
  let W := LevelSixDiagonalFixedWitness hn G z
  let : Finite W := finite_levelSixDiagonalFixedWitness hn G z
  let : Fintype W := Fintype.ofFinite W
  intro g
  let M := levelSixFixedRawOfWitness g
  let A := M.realMatrix
  let ρ := witnessMultiplier g
  have hA : 0 < A.det.val := rawReal_det_pos M
  have hcard := card_levelSixDiagonalFixedWitness hn G z (by rwa [Quotient.out_eq C.val])
  have horder : analyticOrderAt
      (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) (z : ℂ) =
      (Fintype.card W : ℕ∞) := by
    rw [analyticOrderAt_levelSixAnalyticJ_eq_card_stabilizer, ← hcard, Nat.card_eq_fintype_card]
  rcases analyticOrderAt_levelSixAnalyticJ_eq_one_or_two z with h₁ | h₂
  · obtain ⟨H, hH, hHz, hloc⟩ := M.exists_analytic_simpleWeightFourResidue h₁
    refine ⟨H, hH, hHz.trans ?_, hloc⟩
    have hW : Fintype.card W = 1 := by exact_mod_cast horder.symm.trans h₁
    have huniv : (Finset.univ : Finset W) = {g} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hW]
    rw [huniv, Finset.sum_singleton]
  · have hW : Fintype.card W = 2 := by exact_mod_cast horder.symm.trans h₂
    have h₂' : analyticOrderAt
        (fun w : ℂ ↦ levelSixAnalyticJ (ofComplex w) - levelSixAnalyticJ z) (z : ℂ) =
        ((2 : ℕ) : ℕ∞) := by simpa using h₂
    have hρ : ρ ^ 2 ≠ 1 := fixedMobiusMultiplier_pow_ne_one_of_moving hA z M.fixes h₂' M.moving
    have hρ₀ : ρ ≠ 0 := by
      change fixedMobiusMultiplier A z ≠ 0
      rw [fixedMobiusMultiplier_eq_det_div_denom_sq hA z M.fixes]
      exact div_ne_zero (by exact_mod_cast hA.ne') (pow_ne_zero _ (denom_ne_zero A z))
    obtain ⟨s, B, hB, hact, hs, hneg⟩ := exists_stabilizer_realMatrix_of_pow_eq_one z h₂'
      (show (-1 : ℂ)^2 = 1 by norm_num)
    let g' : W := ⟨s * g.val, by
      change s.val (g.val.val (G.realMatrix hn • z)) = z
      rw [g.property, ← hact, hs]⟩
    have hρ' : witnessMultiplier g' = -ρ := by
      have h := witnessMultiplier_mul g s ((hact z).symm.trans hs) hB hact
      change witnessMultiplier g' = _ at h
      rw [hneg, neg_one_mul] at h
      exact h
    have hneq : g ≠ g' := by
      intro h
      rw [← h] at hρ'
      exact hρ₀ (by linear_combination hρ' / 2)
    have huniv : (Finset.univ : Finset W) = {g, g'} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hW, hneq]
    obtain ⟨H, hH, hHz, hloc⟩ := exists_analyticAt_levelSixDiagonalWeightFourKernel n hA z
      M.fixes (by decide : 0 < (2 : ℕ)) h₂' M.moving
    refine ⟨H, hH, hHz.trans ?_, hloc⟩
    rw [huniv, Finset.sum_pair hneq]
    have hcoef : (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4 = ρ ^ 2 := by
      change _ = fixedMobiusMultiplier A z ^ 2
      rw [fixedMobiusMultiplier_eq_det_div_denom_sq hA z M.fixes, div_pow, ← pow_mul]
    change (n : ℂ) * (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4 *
      (((2 : ℕ) : ℂ) / (1 - ρ ^ 2)) =
      (n : ℂ) * ρ ^ 2 / (1 - ρ) + (n : ℂ) * (witnessMultiplier g') ^ 2 / (1 - witnessMultiplier g')
    rw [mul_div_assoc, hcoef, hρ', Nat.cast_ofNat]
    have hz₁ : 1 - ρ ≠ 0 := by
      intro h
      exact hρ (by rw [← sub_eq_zero.mp h, one_pow])
    have hz₂ : 1 - -ρ ≠ 0 := by
      intro h
      have he : ρ = -1 := by linear_combination h
      exact hρ (by rw [he]; norm_num)
    field_simp [sub_ne_zero.mpr hρ.symm, hz₁, hz₂]
    ring

end NewmanParity
