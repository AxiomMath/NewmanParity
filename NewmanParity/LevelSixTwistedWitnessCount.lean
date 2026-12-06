module

public import NewmanParity.LevelSixFixedMatrixScale
public import NewmanParity.LevelSixRamifiedDiagonalOrder
import all NewmanParity.LevelSixCMOrbits
import all NewmanParity.LevelSixProjectiveCosets
import all NewmanParity.LevelSixTwistFixedForms
import Mathlib.Tactic.Group

/-!
# Counting projective witnesses by positive raw twisted matrices

Each vanishing moving coset carries a stabilizer torsor of witnesses.
A witness has a unique positive-lower-left integral representative in one
of the four determinant branches. Conversely, fractional linear
factorization of a raw matrix gives back its coset and exact witness.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private theorem gamma_mul_optionalAtkin (p t : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6, levelSixGammaPerm g * optionalAtkin p t =
      optionalAtkin p t * levelSixGammaPerm h := by
  cases t
  · exact ⟨g, by simp [optionalAtkin]⟩
  · obtain ⟨h, hh⟩ := levelSixAtkinPerm_mul_gamma0 p g⁻¹
    refine ⟨h⁻¹, ?_⟩
    have hi := congrArg Inv.inv hh
    simpa only [_root_.mul_inv_rev, ← map_inv, inv_inv, levelSixAtkinPerm_inv, optionalAtkin,
      ite_true] using hi

private theorem levelSixProjectiveGroup_rightNormalForm (g : levelSixProjectiveGroup) :
    ∃ (δ : CongruenceSubgroup.Gamma0 6) (b c : Bool),
      g.val = levelSixAtkinRepresentative b c * levelSixGammaPerm δ := by
  obtain ⟨γ, b, c, hg⟩ := levelSixProjectiveGroup_normalForm g.property
  obtain ⟨γ₂, h₂⟩ := gamma_mul_optionalAtkin false b γ
  obtain ⟨γ₃, h₃⟩ := gamma_mul_optionalAtkin true c γ₂
  exact ⟨γ₃, b, c, by rw [hg, levelSixAtkinRepresentative, ← mul_assoc, h₂, mul_assoc, h₃,
    ← mul_assoc]⟩

private theorem LevelSixDeterminantMatrix.neg_coset {n : ℕ} (D : LevelSixDeterminantMatrix n) :
    (Quotient.mk _ D.neg : LevelSixDeterminantCoset n) = Quotient.mk _ D := by
  let G : SL(2, ℤ) := -1
  let g : CongruenceSubgroup.Gamma0 6 := ⟨G, CongruenceSubgroup.Gamma0_mem.mpr (by
    simp [G])⟩
  apply Quotient.sound
  refine ⟨g, LevelSixDeterminantMatrix.ext ?_⟩
  rw [D.smul_matrix]
  change -(1 : Matrix (Fin 2) (Fin 2) ℤ) * D.matrix = -D.matrix
  simp

private theorem levelSixAtkinIntegral_mul_injective (b c : Bool) (n : ℕ) :
    Function.Injective (fun D : LevelSixDeterminantMatrix n ↦
      (levelSixAtkinIntegral b c).mul D) := by
  intro D E h
  let W := (levelSixAtkinIntegral b c).matrix
  have he := congrArg (fun X ↦ W.adjugate * X.matrix) h
  change W.adjugate * (W * D.matrix) = W.adjugate * (W * E.matrix) at he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, (levelSixAtkinIntegral b c).determinant] at he
  apply LevelSixDeterminantMatrix.ext
  ext i j
  have hn : ((levelSixAtkinDegree b c : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (levelSixAtkinDegree_pos b c).ne'
  exact mul_left_cancel₀ hn (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) he)

/-- A normalized raw fixed matrix for a moving twisted factor. Its lower-left
entry is positive and its two diagonal entries are divisible by its branch degree. -/
@[ext] structure LevelSixNormalizedTwistedFixed {n : ℕ} (hn : 0 < n) (z : ℍ) where
  atTwo : Bool
  atThree : Bool
  raw : LevelSixDeterminantMatrix (levelSixAtkinDegree atTwo atThree * n)
  lowerLeft_pos : 0 < raw.matrix 1 0
  diag_dvd : ∀ i : Fin 2, (levelSixAtkinDegree atTwo atThree : ℤ) ∣ raw.matrix i i
  fixes : raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos atTwo atThree) hn) • z = z
  moving : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ
    (raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos atTwo atThree) hn) • w)) ≠ 0

/-- An ordinary moving coset together with an actual projective map carrying
its chosen representative's value at the point back to that point. -/
@[ext] structure LevelSixVanishingTwistedWitness {n : ℕ} (hn : 0 < n) (z : ℍ) where
  coset : LevelSixMovingDeterminantCoset hn
  g : levelSixProjectiveGroup
  fixes : g.val ((Quotient.out coset.val).realMatrix hn • z) = z

private noncomputable def LevelSixNormalizedTwistedFixed.act {n : ℕ} {hn : 0 < n} {z : ℍ}
    (E : LevelSixNormalizedTwistedFixed hn z) (w : ℍ) : ℍ :=
  E.raw.realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos E.atTwo E.atThree) hn) • w

private def TwistWitnessRel {n : ℕ} {hn : 0 < n} {z : ℍ}
    (W : LevelSixVanishingTwistedWitness hn z) (E : LevelSixNormalizedTwistedFixed hn z) : Prop :=
  (∃ D : LevelSixDeterminantMatrix n, (levelSixAtkinIntegral E.atTwo E.atThree).mul D = E.raw ∧
    (Quotient.mk _ D : LevelSixDeterminantCoset n) = W.coset.val) ∧
  ∀ w : ℍ, E.act w = W.g.val ((Quotient.out W.coset.val).realMatrix hn • w)

private theorem normalizedTwistedFixed_rel_exists {n : ℕ} {hn : 0 < n} {z : ℍ}
    (E : LevelSixNormalizedTwistedFixed hn z) :
    ∃ W : LevelSixVanishingTwistedWitness hn z, TwistWitnessRel W E := by
  obtain ⟨D, hD⟩ := levelSixAtkinIntegral_exists_mul E.atTwo E.atThree E.raw E.diag_dvd
  let C := (Quotient.mk _ D : LevelSixDeterminantCoset n)
  let V := levelSixAtkinRepresentative E.atTwo E.atThree
  have hV : V ∈ levelSixProjectiveGroup := levelSixAtkinRepresentative_mem _ _
  have hact (w : ℍ) : E.act w = V (D.realMatrix hn • w) := by
    unfold LevelSixNormalizedTwistedFixed.act
    rw [← hD, LevelSixDeterminantMatrix.realMatrix_mul_smul (levelSixAtkinDegree_pos _ _) hn,
      levelSixAtkinIntegral_realMatrix_smul]
  have hm : levelSixDeterminantDiagonalFactor hn C ≠ 0 := by
    intro h
    apply E.moving
    funext w
    change levelSixAnalyticJ w - levelSixAnalyticJ (E.act w) = 0
    rw [hact, levelSixAnalyticJ_invariant hV]
    simpa only [Pi.zero_apply, levelSixDeterminantDiagonalFactor_mk, C] using congrFun h w
  obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq C).symm
  change γ • Quotient.out C = D at hγ
  let g : levelSixProjectiveGroup := ⟨V * levelSixGammaPerm γ,
    levelSixProjectiveGroup.mul_mem hV (levelSixGammaPerm_mem γ)⟩
  have he (w : ℍ) : E.act w = g.val ((Quotient.out C).realMatrix hn • w) := by
    rw [hact, ← hγ, LevelSixDeterminantMatrix.realMatrix_smul_smul]
    simp only [g, Equiv.Perm.mul_apply, levelSixGammaPerm_apply]
  let W : LevelSixVanishingTwistedWitness hn z := ⟨⟨C, hm⟩, g, (he z).symm.trans E.fixes⟩
  exact ⟨W, ⟨D, hD, rfl⟩, he⟩

private theorem vanishingTwistedWitness_rel_exists {n : ℕ} {hn : 0 < n} {z : ℍ}
    (W : LevelSixVanishingTwistedWitness hn z) :
    ∃ E : LevelSixNormalizedTwistedFixed hn z, TwistWitnessRel W E := by
  let M := Quotient.out W.coset.val
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_rightNormalForm W.g
  let D := γ • M
  let V := levelSixAtkinIntegral b c
  let hp := Nat.mul_pos (levelSixAtkinDegree_pos b c) hn
  let A := V.mul D
  have hact (w : ℍ) : A.realMatrix hp • w = W.g.val (M.realMatrix hn • w) := by
    dsimp only [A, V, D]
    rw [LevelSixDeterminantMatrix.realMatrix_mul_smul (levelSixAtkinDegree_pos b c) hn,
      levelSixAtkinIntegral_realMatrix_smul,
      LevelSixDeterminantMatrix.realMatrix_smul_smul, hγ, Equiv.Perm.mul_apply,
      levelSixGammaPerm_apply]
  have hfix : A.realMatrix hp • z = z := (hact z).trans W.fixes
  have hdiag (i : Fin 2) : (levelSixAtkinDegree b c : ℤ) ∣ A.matrix i i := by
    simpa only [one_smul] using levelSixAtkinTwist_diag_dvd D 1 b c i
  have hmov : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ (A.realMatrix hp • w)) ≠ 0 := by
    intro h
    apply W.coset.property
    funext w
    have he := congrFun h w
    rw [hact, levelSixAnalyticJ_invariant W.g.property] at he
    simpa only [levelSixDeterminantDiagonalFactor_out] using he
  have hA₀ : A.matrix 1 0 ≠ 0 := by
    intro he
    have hsc := A.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hp z hfix he
    apply hmov
    funext w
    rw [A.realMatrix_smul_eq_self_of_eq_smul_one hp _ hsc w, sub_self, Pi.zero_apply]
  have hD : (Quotient.mk _ D : LevelSixDeterminantCoset n) = W.coset.val := by
    rw [← Quotient.out_eq W.coset.val]
    exact Quotient.sound ⟨γ, rfl⟩
  by_cases hpos : 0 < A.matrix 1 0
  · exact ⟨⟨b, c, A, hpos, hdiag, hfix, hmov⟩, ⟨D, rfl, hD⟩, hact⟩
  · have hneg : 0 < A.neg.matrix 1 0 := by
      change 0 < -(A.matrix 1 0)
      omega
    have hdiag' (i : Fin 2) : (levelSixAtkinDegree b c : ℤ) ∣ A.neg.matrix i i :=
      dvd_neg.mpr (hdiag i)
    have ha' (w : ℍ) : A.neg.realMatrix hp • w = W.g.val (M.realMatrix hn • w) :=
      (A.realMatrix_neg_smul hp w).trans (hact w)
    have hfix' : A.neg.realMatrix hp • z = z := (ha' z).trans W.fixes
    have hm' : (fun w : ℍ ↦ levelSixAnalyticJ w -
        levelSixAnalyticJ (A.neg.realMatrix hp • w)) ≠ 0 := by
      simpa only [LevelSixDeterminantMatrix.realMatrix_neg_smul] using hmov
    refine ⟨⟨b, c, A.neg, hneg, hdiag', hfix', hm'⟩, ⟨D.neg, ?_, D.neg_coset.trans hD⟩, ha'⟩
    apply LevelSixDeterminantMatrix.ext
    exact Matrix.mul_neg _ _

private theorem TwistWitnessRel_right_unique {n : ℕ} {hn : 0 < n} {z : ℍ}
    {W : LevelSixVanishingTwistedWitness hn z} {E F : LevelSixNormalizedTwistedFixed hn z}
    (hE : TwistWitnessRel W E) (hF : TwistWitnessRel W F) : E = F := by
  rsuffices ⟨heb, hec, heM⟩ :
      E.atTwo = F.atTwo ∧ E.atThree = F.atThree ∧ E.raw.matrix = F.raw.matrix
  · rcases E with ⟨eb, ec, eM, eh, ed, ef, en⟩
    rcases F with ⟨fb, fc, fM, fh, fd, ff, fn⟩
    cases heb
    cases hec
    cases LevelSixDeterminantMatrix.ext heM
    rfl
  exact levelSixAtkinBranch_eq_of_same_fixed_action hn E.raw F.raw z E.lowerLeft_pos F.lowerLeft_pos
    E.fixes F.fixes (fun w ↦ (hE.2 w).trans (hF.2 w).symm)

private theorem TwistWitnessRel_left_unique {n : ℕ} {hn : 0 < n} {z : ℍ}
    {W X : LevelSixVanishingTwistedWitness hn z} {E : LevelSixNormalizedTwistedFixed hn z}
    (hW : TwistWitnessRel W E) (hX : TwistWitnessRel X E) : W = X := by
  obtain ⟨⟨D, hD, hDC⟩, hWa⟩ := hW
  obtain ⟨⟨F, hF, hFC⟩, hXa⟩ := hX
  obtain rfl := levelSixAtkinIntegral_mul_injective E.atTwo E.atThree n (hD.trans hF.symm)
  have hc : W.coset = X.coset := Subtype.ext (hDC.symm.trans hFC)
  apply LevelSixVanishingTwistedWitness.ext hc
  apply Subtype.ext
  apply Equiv.ext
  intro w
  let M := (Quotient.out W.coset.val).realMatrix hn
  have he := (hWa (M⁻¹ • w)).symm.trans (hXa (M⁻¹ • w))
  rw [← hc] at he
  change W.g.val (M • (M⁻¹ • w)) = X.g.val (M • (M⁻¹ • w)) at he
  rwa [smul_inv_smul] at he

/-- Each actual extended witness of a vanishing moving coset corresponds to
exactly one normalized raw fixed matrix, including at ramified points. -/
noncomputable def levelSixTwistedWitnessEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LevelSixVanishingTwistedWitness hn z ≃ LevelSixNormalizedTwistedFixed hn z := by
  classical
  choose f hf using fun W : LevelSixVanishingTwistedWitness hn z ↦
    vanishingTwistedWitness_rel_exists W
  apply Equiv.ofBijective f
  constructor
  · intro W X h
    exact TwistWitnessRel_left_unique (hf W) (h ▸ hf X)
  · intro E
    obtain ⟨W, hW⟩ := normalizedTwistedFixed_rel_exists E
    exact ⟨W, TwistWitnessRel_right_unique (hf W) hW⟩

private abbrev VanishingCoset {n : ℕ} (hn : 0 < n) (z : ℍ) :=
  { C : LevelSixMovingDeterminantCoset hn // levelSixDeterminantDiagonalFactor hn C.val z = 0 }

private def vanishingTwistedWitnessSigmaEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LevelSixVanishingTwistedWitness hn z ≃
      (Σ C : VanishingCoset hn z, LevelSixDiagonalFixedWitness hn (Quotient.out C.val.val) z) where
  toFun W := ⟨⟨W.coset, by
    rw [← Quotient.out_eq W.coset.val]
    exact (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn _ z).2 ⟨⟨W.g, W.fixes⟩⟩⟩,
      ⟨W.g, W.fixes⟩⟩
  invFun W := ⟨W.1.val, W.2.val, W.2.property⟩
  left_inv := by rintro ⟨C, g, hg⟩; rfl
  right_inv := by rintro ⟨⟨C, hC⟩, g, hg⟩; rfl

private noncomputable def vanishingTwistedWitnessProdEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LevelSixVanishingTwistedWitness hn z ≃
      VanishingCoset hn z × MulAction.stabilizer levelSixProjectiveGroup z := by
  classical
  let S := MulAction.stabilizer levelSixProjectiveGroup z
  let W (C : VanishingCoset hn z) := LevelSixDiagonalFixedWitness hn (Quotient.out C.val.val) z
  have hW (C : VanishingCoset hn z) : Nonempty (W C) := by
    apply (levelSixDeterminantDiagonalFactor_mk_eq_zero_iff hn _ z).1
    rw [Quotient.out_eq C.val.val]
    exact C.property
  let E (C : VanishingCoset hn z) : W C ≃ S :=
    levelSixDiagonalFixedWitnessEquivStabilizer hn _ z (Classical.choice (hW C))
  exact (vanishingTwistedWitnessSigmaEquiv hn z).trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaEquivProd (VanishingCoset hn z) S))

/-- Only finitely many normalized twisted matrices fix a point while giving
nonzero diagonal factors. -/
theorem finite_levelSixNormalizedTwistedFixed {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Finite (LevelSixNormalizedTwistedFixed hn z) := by
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let S := MulAction.stabilizer levelSixProjectiveGroup z
  let : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  have E := (levelSixTwistedWitnessEquiv hn z).symm.trans (vanishingTwistedWitnessProdEquiv hn z)
  exact Finite.of_injective E E.injective

/-- The contribution of a point to the actual diagonal root divisor is the
number of normalized raw fixed matrices divided by its stabilizer order.
The identity witnesses, whose factors are zero functions, are excluded. -/
theorem card_normalizedTwistedFixed_eq_rootMultiplicity_mul_card_stabilizer {n : ℕ}
    (hn : 0 < n) (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (z : ℍ) : Nat.card (LevelSixNormalizedTwistedFixed hn z) =
      P.rootMultiplicity (levelSixAnalyticJ z) *
        Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) := by
  have E := (levelSixTwistedWitnessEquiv hn z).symm.trans (vanishingTwistedWitnessProdEquiv hn z)
  rw [Nat.card_congr E, Nat.card_prod,
    rootMultiplicity_levelSixDeterminantDiagonalPolynomial hn P hP]


end NewmanParity
