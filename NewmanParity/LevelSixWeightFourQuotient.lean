module

public import NewmanParity.LevelSixWeightFourDifferential
import all NewmanParity.LevelSixWeightFourDifferential
import all NewmanParity.LevelSixWeightFourTransport
import all NewmanParity.LevelSixDiagonalInvariance
import all NewmanParity.LevelSixProjectiveCosets
import Mathlib.Tactic.FieldSimp

/-!
# The weight-zero quotient of the determinant differential

The weight-zero quantity is defined before multiplication by the derivative
of the Hauptmodul. This avoids a division by a derivative that vanishes at
ramification. Both bad primes are included in the actual coset permutation.
-/

public section

open Complex Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators

namespace NewmanParity

private theorem realMatrix_det_pos {n : ℕ} (hn : 0 < n) (M : LevelSixDeterminantMatrix n) :
    0 < (M.realMatrix hn).det.val := by
  rw [M.realMatrix_det]
  exact_mod_cast hn

/-- The transported eta form is well-defined on the ordinary left coset. -/
noncomputable def levelSixDeterminantTransportEta {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) : ℍ → ℂ :=
  Quotient.liftOn C (fun M ↦ levelSixWeightFourTransport (M.realMatrix hn) levelSixWeightFourEta)
    (by
      rintro M N ⟨g, hg⟩
      apply levelSixWeightFourTransport_left_invariant (realMatrix_det_pos hn M)
        (realMatrix_det_pos hn N) ⟨levelSixGammaPerm g, levelSixGammaPerm_mem g⟩
      intro z
      change g • N = M at hg
      rw [← hg, LevelSixDeterminantMatrix.realMatrix_smul_smul, levelSixGammaPerm_apply])

@[simp] theorem levelSixDeterminantTransportEta_mk {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) :
    levelSixDeterminantTransportEta hn (Quotient.mk _ M) =
      levelSixWeightFourTransport (M.realMatrix hn) levelSixWeightFourEta := by
  unfold levelSixDeterminantTransportEta
  rfl

private theorem levelSixDeterminantTransportEta_out {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) :
    levelSixDeterminantTransportEta hn C =
      levelSixWeightFourTransport ((Quotient.out C).realMatrix hn) levelSixWeightFourEta := by
  conv_lhs => rw [← Quotient.out_eq C]
  rfl

private noncomputable def determinantEtaRatio {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) (w : ℍ) : ℂ :=
  levelSixDeterminantTransportEta hn C w / levelSixWeightFourEta w

private theorem transport_etaRatio_right {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val)
    (hE : levelSixWeightFourTransport A levelSixWeightFourEta = levelSixWeightFourEta) (z : ℍ) :
    levelSixWeightFourTransport B levelSixWeightFourEta (A • z) /
      levelSixWeightFourEta (A • z) =
    levelSixWeightFourTransport (B * A) levelSixWeightFourEta z / levelSixWeightFourEta z := by
  rw [levelSixWeightFourTransport_mul _ _ hA]
  rw [← congrFun hE z]
  unfold levelSixWeightFourTransport
  have ha : (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (by exact_mod_cast hA.ne')) (pow_ne_zero 4 (denom_ne_zero A z))
  rw [mul_div_mul_left _ _ ha]

private theorem determinantEtaRatio_gammaRight {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (C : LevelSixDeterminantCoset n) (z : ℍ) :
    determinantEtaRatio hn C (levelSixGammaPerm g z) =
      determinantEtaRatio hn (gammaCosetRightEquiv g C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  let A : GL (Fin 2) ℝ := (g : SL(2, ℤ))
  let B := M.realMatrix hn
  let D := (gammaRightMultiply g M).realMatrix hn
  have ha : 0 < A.det.val := by simp [A]
  have hBA : 0 < (B * A).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos (realMatrix_det_pos hn M) ha
  have hact (w : ℍ) : (B * A) • w = D • w := by
    rw [mul_smul]
    exact (gammaRightMultiply_realMatrix_smul hn g M w).symm
  change levelSixWeightFourTransport B levelSixWeightFourEta (A • z) /
      levelSixWeightFourEta (A • z) =
      levelSixWeightFourTransport D levelSixWeightFourEta z / levelSixWeightFourEta z
  rw [transport_etaRatio_right ha (levelSixWeightFourTransport_gamma g),
    levelSixWeightFourTransport_congr hBA (realMatrix_det_pos hn _) hact]

private theorem determinantEtaRatio_atkin {n : ℕ} (hn : 0 < n) (p : Bool)
    (C : LevelSixDeterminantCoset n) (z : ℍ) :
    determinantEtaRatio hn C (levelSixAtkinPerm p z) =
      determinantEtaRatio hn (atkinCosetEquiv p C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  let A := (genMatrix p).realMatrix (genDegree_pos p)
  let B := M.realMatrix hn
  let D := (M.atkinConj p).realMatrix hn
  let g : levelSixProjectiveGroup := ⟨levelSixAtkinPerm p, levelSixAtkinPerm_mem p⟩
  have ha : 0 < A.det.val := realMatrix_det_pos (genDegree_pos p) _
  have hBA : 0 < (B * A).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos (realMatrix_det_pos hn M) ha
  have hact (w : ℍ) : (B * A) • w = g.val (D • w) := by
    rw [mul_smul, show A • w = levelSixAtkinPerm p w from genMatrix_act p w]
    exact atkinConj_act hn p M w
  obtain ⟨G, hG, hGact, hEG⟩ := levelSixProjectiveGroup_exists_weightFourMatrix g
  have hEA : levelSixWeightFourTransport A levelSixWeightFourEta = levelSixWeightFourEta := by
    rw [levelSixWeightFourTransport_congr ha hG (fun w ↦ (genMatrix_act p w).trans (hGact w).symm),
      hEG]
  change levelSixWeightFourTransport B levelSixWeightFourEta (levelSixAtkinPerm p z) /
      levelSixWeightFourEta (levelSixAtkinPerm p z) =
      levelSixWeightFourTransport D levelSixWeightFourEta z / levelSixWeightFourEta z
  rw [← genMatrix_act p z, transport_etaRatio_right ha hEA,
    levelSixWeightFourTransport_left_invariant hBA (realMatrix_det_pos hn _) g hact]

/-- The quotient of the actual determinant differential by the first
Hauptmodul derivative, defined without dividing by that derivative. -/
noncomputable def levelSixDeterminantWeightFourQuotient {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := movingFintype hn
  ∑ C : LevelSixMovingDeterminantCoset hn,
    (n : ℂ) * determinantEtaRatio hn C.val z / levelSixDeterminantDiagonalFactor hn C.val z

/-- Multiplying by the first derivative recovers the genuine differential. -/
theorem levelSixDeterminantWeightFourDifferential_eq_deriv_mul_quotient {n : ℕ}
    (hn : 0 < n) (z : ℍ) :
    levelSixDeterminantWeightFourDifferential hn (z : ℂ) =
      deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) *
        levelSixDeterminantWeightFourQuotient hn z := by
  classical
  let : Fintype (LevelSixMovingDeterminantCoset hn) := movingFintype hn
  unfold levelSixDeterminantWeightFourDifferential levelSixDeterminantWeightFourQuotient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  let M := Quotient.out C.val
  rw [levelSixDiagonalWeightFourKernel_coe n (realMatrix_det_pos hn M), determinantEtaRatio,
    levelSixDeterminantTransportEta_out, levelSixDeterminantDiagonalFactor_out]
  ring

private theorem quotient_invariant_of_coset_equiv {n : ℕ} (hn : 0 < n)
    (g : Equiv.Perm ℍ) (e : LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n)
    (hf : ∀ C z, levelSixDeterminantDiagonalFactor hn C (g z) =
      levelSixDeterminantDiagonalFactor hn (e C) z)
    (hE : ∀ C z, determinantEtaRatio hn C (g z) = determinantEtaRatio hn (e C) z) (z : ℍ) :
    levelSixDeterminantWeightFourQuotient hn (g z) =
      levelSixDeterminantWeightFourQuotient hn z := by
  classical
  let : Fintype (LevelSixMovingDeterminantCoset hn) := movingFintype hn
  have hzero (C : LevelSixDeterminantCoset n) :
      levelSixDeterminantDiagonalFactor hn C = 0 ↔
        levelSixDeterminantDiagonalFactor hn (e C) = 0 := by
    constructor
    · intro h
      funext w
      rw [← hf, h]
      rfl
    · intro h
      funext w
      obtain ⟨w', rfl⟩ := g.surjective w
      rw [hf, h]
      rfl
  let E : LevelSixMovingDeterminantCoset hn ≃ LevelSixMovingDeterminantCoset hn :=
    e.subtypeEquiv (fun C ↦ not_congr (hzero C))
  unfold levelSixDeterminantWeightFourQuotient
  apply Fintype.sum_equiv E
  intro C
  change (n : ℂ) * determinantEtaRatio hn C.val (g z) /
      levelSixDeterminantDiagonalFactor hn C.val (g z) =
    (n : ℂ) * determinantEtaRatio hn (e C.val) z / levelSixDeterminantDiagonalFactor hn (e C.val) z
  rw [hf, hE]

/-- The actual quotient is invariant under the whole extended projective group. -/
theorem levelSixDeterminantWeightFourQuotient_invariant {n : ℕ} (hn : 0 < n)
    (g : levelSixProjectiveGroup) (z : ℍ) :
    levelSixDeterminantWeightFourQuotient hn (g.val z) =
      levelSixDeterminantWeightFourQuotient hn z := by
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply,
    quotient_invariant_of_coset_equiv hn (levelSixGammaPerm γ) (gammaCosetRightEquiv γ)
      (diagonalFactor_gammaRight hn γ) (determinantEtaRatio_gammaRight hn γ)]
  have hAtkin (p : Bool) (w : ℍ) :
      levelSixDeterminantWeightFourQuotient hn (levelSixAtkinPerm p w) =
        levelSixDeterminantWeightFourQuotient hn w :=
    quotient_invariant_of_coset_equiv hn (levelSixAtkinPerm p) (atkinCosetEquiv p)
      (diagonalFactor_atkin hn p) (determinantEtaRatio_atkin hn p) w
  cases b <;> cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, hAtkin]

end NewmanParity
