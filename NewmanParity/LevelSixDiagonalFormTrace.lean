module

public import NewmanParity.LevelSixTwistedWitnessCount
public import NewmanParity.LevelSixDiagonalCuspExpansion
import all NewmanParity.LevelSixTwistFixedForms
import NewmanParity.LevelSixHauptmodulFibers
import NewmanParity.LevelSixDiagonalPolynomial

/-!
# The actual diagonal trace as a sum over fixed forms

All four determinant branches contribute, including imprimitive forms and
forms of nonsplit discriminant. At each orbit the contribution is the number
of raw forms divided by the order of the extended stabilizer. Matrices that
preserve the Hauptmodul identically are omitted, exactly as in the reduced
diagonal product.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The raw quadratic data in one branch: the determinant and trace specify
the discriminant before any removal of quadratic content. -/
structure LevelSixDiagonalFormIndex (n : ℕ) where
  atTwo : Bool
  atThree : Bool
  trace : ℤ
  discriminant : ℕ
  discriminant_pos : 0 < discriminant
  discriminant_eq : (discriminant : ℤ) = 4 * (levelSixAtkinDegree atTwo atThree * n : ℕ) - trace ^ 2

namespace LevelSixDiagonalFormIndex

/-- The actual elliptic matrix attached to a raw quadratic datum. -/
def matrix {n : ℕ} (I : LevelSixDiagonalFormIndex n) (Q : LevelSixCMForm I.discriminant) :
    LevelSixEllipticMatrix (levelSixAtkinDegree I.atTwo I.atThree * n) I.trace (Q.b : ZMod 12) :=
  LevelSixEllipticMatrix.ofOrientedForm I.discriminant_eq ⟨Q, rfl⟩

private theorem toOrientedForm_matrix_val {n : ℕ} (I : LevelSixDiagonalFormIndex n)
    (Q : LevelSixCMForm I.discriminant) : ((I.matrix Q).toOrientedForm I.discriminant_eq).val = Q :=
  congrArg Subtype.val ((levelSixEllipticMatrixEquiv I.discriminant_eq).right_inv ⟨Q, rfl⟩)

private theorem raw_matrix_diag_dvd_iff {n : ℕ} (I : LevelSixDiagonalFormIndex n)
    (Q : LevelSixCMForm I.discriminant) :
    (∀ i : Fin 2, (levelSixAtkinDegree I.atTwo I.atThree : ℤ) ∣ (I.matrix Q).matrix i i) ↔
      (2 * (levelSixAtkinDegree I.atTwo I.atThree : ℤ) ∣ I.trace - Q.b) ∧
      (2 * (levelSixAtkinDegree I.atTwo I.atThree : ℤ) ∣ I.trace + Q.b) := by
  rw [(I.matrix Q).twist_diag_dvd_iff I.discriminant_eq _, I.toOrientedForm_matrix_val]

private theorem raw_matrix_of_point {n : ℕ} (I : LevelSixDiagonalFormIndex n)
    (hn : 0 < n) (Q : LevelSixCMForm I.discriminant) (z : ℍ) :
    (I.matrix Q).realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos _ _) hn) • z = z ↔
      z = Q.point I.discriminant_pos := by
  rw [(I.matrix Q).realMatrix_smul_eq_self_iff I.discriminant_pos I.discriminant_eq,
    I.toOrientedForm_matrix_val]

end LevelSixDiagonalFormIndex

/-- An explicit discriminant, trace and form in the fiber above a point of
`ℍ`. The two divisibility constraints are on the trace and middle
coefficient of the form. -/
structure LevelSixDiagonalFixedForm {n : ℕ} (hn : 0 < n) (z : ℍ) where
  index : LevelSixDiagonalFormIndex n
  form : LevelSixCMForm index.discriminant
  minus_dvd : (2 * (levelSixAtkinDegree index.atTwo index.atThree : ℤ)) ∣ index.trace - form.b
  plus_dvd : (2 * (levelSixAtkinDegree index.atTwo index.atThree : ℤ)) ∣ index.trace + form.b
  point_eq : form.point index.discriminant_pos = z
  moving : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ
    ((index.matrix form).realMatrix (Nat.mul_pos (levelSixAtkinDegree_pos _ _) hn) • w)) ≠ 0

private noncomputable def LevelSixDiagonalFixedForm.toNormalized {n : ℕ} {hn : 0 < n} {z : ℍ}
    (Q : LevelSixDiagonalFixedForm hn z) : LevelSixNormalizedTwistedFixed hn z := by
  let M := Q.index.matrix Q.form
  refine ⟨Q.index.atTwo, Q.index.atThree, M.toDeterminantMatrix, M.lowerLeft_pos,
    (Q.index.raw_matrix_diag_dvd_iff Q.form).mpr ⟨Q.minus_dvd, Q.plus_dvd⟩, ?_, ?_⟩
  · rw [M.toDeterminantMatrix_realMatrix]
    exact (Q.index.raw_matrix_of_point hn Q.form z).mpr Q.point_eq.symm
  · simpa only [M.toDeterminantMatrix_realMatrix] using Q.moving

private theorem LevelSixDiagonalFixedForm.toNormalized_injective {n : ℕ} {hn : 0 < n} {z : ℍ} :
    Function.Injective (LevelSixDiagonalFixedForm.toNormalized (hn := hn) (z := z)) := by
  rintro ⟨⟨b, c, r, d, hd, hd'⟩, Q, hm, hp, hz, hmov⟩
    ⟨⟨b', c', r', d', h'd, h'd'⟩, R, hm', hp', hz', hmov'⟩ h
  have hb : b = b' := congrArg LevelSixNormalizedTwistedFixed.atTwo h
  have hc : c = c' := congrArg LevelSixNormalizedTwistedFixed.atThree h
  subst b' c'
  have hM := congrArg (fun E : LevelSixNormalizedTwistedFixed hn z ↦ E.raw.matrix) h
  have ht : r = r' := by
    have h₁ := (LevelSixDiagonalFormIndex.matrix ⟨b, c, r, d, hd, hd'⟩ Q).trace
    have h₂ := (LevelSixDiagonalFormIndex.matrix ⟨b, c, r', d', h'd, h'd'⟩ R).trace
    exact h₁.symm.trans ((congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ A 0 0 + A 1 1) hM).trans h₂)
  subst r'
  have hD : d = d' := by exact_mod_cast hd'.trans h'd'.symm
  subst d'
  have hQ : Q = R := LevelSixCMForm.point_injective hd (hz.trans hz'.symm)
  subst R
  rfl

private theorem LevelSixDiagonalFixedForm.toNormalized_surjective {n : ℕ} {hn : 0 < n} {z : ℍ} :
    Function.Surjective (LevelSixDiagonalFixedForm.toNormalized (hn := hn) (z := z)) := by
  intro A
  let e := levelSixAtkinDegree A.atTwo A.atThree
  let hp := Nat.mul_pos (levelSixAtkinDegree_pos A.atTwo A.atThree) hn
  obtain ⟨d, r, β, E, hd, hD, hz, hM, _⟩ :=
    A.raw.exists_normalized_elliptic_of_fixed hp z A.fixes A.lowerLeft_pos.ne'
  have hE : E.matrix = A.raw.matrix := by
    rcases hM with hM | hM
    · exact hM
    · have he := E.lowerLeft_pos
      rw [hM, Matrix.neg_apply] at he
      have ha := A.lowerLeft_pos
      omega
  let I : LevelSixDiagonalFormIndex n := ⟨A.atTwo, A.atThree, r, d, hd, hD⟩
  let Q := (E.toOrientedForm hD).val
  have hQ (i j : Fin 2) : (I.matrix Q).matrix i j = E.matrix i j := by
    have hh : (levelSixEllipticMatrixEquiv hD).symm ((levelSixEllipticMatrixEquiv hD) E) = E :=
      (levelSixEllipticMatrixEquiv hD).left_inv E
    exact congrArg (fun M : LevelSixEllipticMatrix (e * n) r β ↦ M.matrix i j) hh
  have he : (I.matrix Q).toDeterminantMatrix = A.raw := by
    apply LevelSixDeterminantMatrix.ext
    exact Matrix.ext fun i j ↦ (hQ i j).trans (congrFun (congrFun hE i) j)
  have hact' (w : ℍ) : (I.matrix Q).realMatrix hp • w = A.raw.realMatrix hp • w := by
    rw [← (I.matrix Q).toDeterminantMatrix_realMatrix, he]
  obtain ⟨h₀, h₁⟩ := (I.raw_matrix_diag_dvd_iff Q).mp (fun i ↦ by
    rw [hQ, hE]
    exact A.diag_dvd i)
  have hm : (fun w : ℍ ↦ levelSixAnalyticJ w - levelSixAnalyticJ
      ((I.matrix Q).realMatrix hp • w)) ≠ 0 := by
    simpa only [hact'] using A.moving
  let F : LevelSixDiagonalFixedForm hn z := ⟨I, Q, h₀, h₁, hz.symm, hm⟩
  refine ⟨F, ?_⟩
  apply LevelSixNormalizedTwistedFixed.ext
  · rfl
  · rfl
  · exact heq_of_eq he

/-- Raw trace/form data enumerate the normalized twisted matrices without
additional multiplicity or a primitivity assumption. -/
noncomputable def levelSixDiagonalFixedFormEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LevelSixDiagonalFixedForm hn z ≃ LevelSixNormalizedTwistedFixed hn z :=
  Equiv.ofBijective _ ⟨LevelSixDiagonalFixedForm.toNormalized_injective,
    LevelSixDiagonalFixedForm.toNormalized_surjective⟩

/-- Finiteness includes the trace, branch and form data, not just the CM points. -/
theorem finite_levelSixDiagonalFixedForm {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Finite (LevelSixDiagonalFixedForm hn z) := by
  let : Finite (LevelSixNormalizedTwistedFixed hn z) := finite_levelSixNormalizedTwistedFixed hn z
  exact Finite.of_injective _ (levelSixDiagonalFixedFormEquiv hn z).injective

/-- Division by the actual projective stabilizer converts the raw form count
into the polynomial root multiplicity, also at a ramified point. -/
theorem card_diagonalFixedForm_eq_rootMultiplicity_mul_card_stabilizer {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z)
    (z : ℍ) : Nat.card (LevelSixDiagonalFixedForm hn z) =
      P.rootMultiplicity (levelSixAnalyticJ z) *
        Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) := by
  rw [Nat.card_congr (levelSixDiagonalFixedFormEquiv hn z),
    card_normalizedTwistedFixed_eq_rootMultiplicity_mul_card_stabilizer hn P hP]

/-- Values of the Hauptmodul at fixed points of precisely the admissible raw
forms. Since the Hauptmodul separates extended orbits, this set indexes the
orbits supporting the reduced diagonal trace. -/
def levelSixDiagonalFormSupport {n : ℕ} (hn : 0 < n) : Set ℂ :=
  { x | ∃ z : ℍ, levelSixAnalyticJ z = x ∧ Nonempty (LevelSixDiagonalFixedForm hn z) }

private theorem surjective_levelSixAnalyticJ : Function.Surjective levelSixAnalyticJ := by
  intro x
  obtain ⟨o, ho⟩ := surjective_levelSixAnalyticOrbitJ x
  refine Quotient.inductionOn o ?_ ho
  intro z hz
  exact ⟨z, hz⟩

private theorem card_levelSixProjectiveStabilizer_pos (z : ℍ) :
    0 < Nat.card (MulAction.stabilizer levelSixProjectiveGroup z) := by
  let : Finite (MulAction.stabilizer levelSixProjectiveGroup z) :=
    (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  exact Nat.card_pos

private theorem levelSixDiagonalFormSupport_eq_roots {n : ℕ} (hn : 0 < n)
    (P : Polynomial ℂ)
    (hP : ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = levelSixDeterminantDiagonalProduct hn z) :
    levelSixDiagonalFormSupport hn = {x | x ∈ P.roots} := by
  ext x
  obtain ⟨z, hz⟩ := surjective_levelSixAnalyticJ x
  constructor
  · rintro ⟨w, hw, hF⟩
    let : Nonempty (LevelSixDiagonalFixedForm hn w) := hF
    let : Finite (LevelSixDiagonalFixedForm hn w) := finite_levelSixDiagonalFixedForm hn w
    have hp : 0 < Nat.card (LevelSixDiagonalFixedForm hn w) := Nat.card_pos
    rw [card_diagonalFixedForm_eq_rootMultiplicity_mul_card_stabilizer hn P hP, hw] at hp
    simpa only [Set.mem_ofPred_eq, Polynomial.count_roots, ← Multiset.count_pos] using
      (Nat.pos_of_mul_pos_right hp)
  · intro hx
    refine ⟨z, hz, ?_⟩
    have hc : 0 < P.rootMultiplicity x := by
      rw [← Polynomial.count_roots]
      exact Multiset.count_pos.mpr hx
    have hcard : 0 < Nat.card (LevelSixDiagonalFixedForm hn z) := by
      rw [card_diagonalFixedForm_eq_rootMultiplicity_mul_card_stabilizer hn P hP, hz]
      exact Nat.mul_pos hc (card_levelSixProjectiveStabilizer_pos z)
    by_contra! hempty
    let : IsEmpty (LevelSixDiagonalFixedForm hn z) := hempty
    simp at hcard

/-- Only finitely many extended orbits contribute to the global fixed-form
trace. -/
theorem finite_levelSixDiagonalFormSupport {n : ℕ} (hn : 0 < n) :
    (levelSixDiagonalFormSupport hn).Finite := by
  classical
  obtain ⟨P, _, hP⟩ := exists_levelSixDeterminantDiagonalPolynomial hn
  rw [levelSixDiagonalFormSupport_eq_roots hn P hP]
  exact (P.roots.toFinset.finite_toSet).subset fun _ hx ↦ Multiset.mem_toFinset.mpr hx

/-- The actual weighted fixed-form trace is the adjacent cusp-block count.
The sum ranges over extended orbits (indexed by their Hauptmodul values).
Any section of the Hauptmodul on the support gives the same result. -/
theorem levelSixDiagonalFixedForm_sum {n : ℕ} (hn : 0 < n) (repr : ℂ → ℍ)
    (hrepr : ∀ x ∈ levelSixDiagonalFormSupport hn, levelSixAnalyticJ (repr x) = x) :
    ∑ x ∈ (finite_levelSixDiagonalFormSupport hn).toFinset,
        x * ((Nat.card (LevelSixDiagonalFixedForm hn (repr x)) : ℂ) /
          (Nat.card (MulAction.stabilizer levelSixProjectiveGroup (repr x)) : ℂ)) =
      (levelSixDiagonalAdjacentCount hn : ℂ) := by
  classical
  obtain ⟨P, _, hP⟩ := exists_levelSixDeterminantDiagonalPolynomial hn
  have hS : (finite_levelSixDiagonalFormSupport hn).toFinset = P.roots.toFinset := by
    ext x
    simp [levelSixDiagonalFormSupport_eq_roots hn P hP]
  have hs₀ : ∀ x ∈ P.roots.toFinset, levelSixAnalyticJ (repr x) = x := by
    intro x hx
    apply hrepr x
    rw [← Set.Finite.mem_toFinset (finite_levelSixDiagonalFormSupport hn), hS]
    exact hx
  have hsum := Finset.sum_multiset_map_count P.roots (fun x : ℂ ↦ x)
  rw [Multiset.map_id'] at hsum
  rw [← levelSixDiagonalPolynomial_sum_roots hn P hP, hsum, hS]
  apply Finset.sum_congr rfl
  intro x hx
  have hp := card_diagonalFixedForm_eq_rootMultiplicity_mul_card_stabilizer hn P hP (repr x)
  rw [hs₀ x hx] at hp
  rw [hp, Nat.cast_mul, mul_div_cancel_right₀, Polynomial.count_roots, nsmul_eq_mul, mul_comm]
  exact_mod_cast (card_levelSixProjectiveStabilizer_pos (repr x)).ne'

end NewmanParity
