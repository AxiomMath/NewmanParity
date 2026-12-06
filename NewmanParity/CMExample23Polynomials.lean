import NewmanParity.CMExample23
import NewmanParity.CMBinaryClassPolynomials
import NewmanParity.CMLevelSixDescent
import Mathlib.Tactic.LinearCombination

/-!
# The actual integer class polynomials for discriminant `-23`

The finite algebraic alternatives from the level-six self-isogeny are
separated at the common place above two. The resulting equations identify
the two actual monic class products, not only their reductions.
-/

open NumberField Polynomial UpperHalfPlane

namespace NewmanParity

private theorem sqf23 : Squarefree 23 := (show Nat.Prime 23 by norm_num).squarefree

private theorem residue_cube23 (A : ClassGroup (𝓞 (CMField 23))) :
    let r := cmClassJResidue (by decide) sqf23 A
    r ^ 3 + r + 1 = 0 := by
  let r := cmClassJResidue (by decide) sqf23 A
  have h := (eval_map_cmHilbertClassPolynomialModTwo_eq_zero_iff (by decide) sqf23 r).mpr
    ⟨A, rfl⟩
  rw [cmHilbertClassPolynomialModTwo_23] at h
  simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    eval_add, eval_pow, eval_X, eval_one, r] using h

private theorem residue_even (n : ℕ) (hn : n % 2 = 0) : (n : ComplexTwoResidue) = 0 := by
  rw [CharP.cast_eq_mod ComplexTwoResidue 2 n, hn, Nat.cast_zero]

private theorem residue_odd (n : ℕ) (hn : n % 2 = 1) : (n : ComplexTwoResidue) = 1 := by
  rw [CharP.cast_eq_mod ComplexTwoResidue 2 n, hn, Nat.cast_one]

/-- Both actual invariants at the same orientation-one CM point satisfy
 their respective cubics of discriminant `-23`. -/
theorem cmExample23_root_equations (Q : LevelSixOrientedCMForm 23 1) :
    let z := Q.val.point (by decide)
    let j := modularJ z
    let jStar := levelSixAnalyticJ z
    j ^ 3 + 3491750 * j ^ 2 - 5151296875 * j + 12771880859375 = 0 ∧
      jStar ^ 3 + 13 * jStar ^ 2 - 274 * jStar - 4265 = 0 := by
  let R := Q.val.toPositiveCMForm
  let z := Q.val.point (by decide : 0 < 23)
  let A := R.idealClass (by decide) (by decide) sqf23
  let a : integralClosure ℤ ℂ := ⟨cmClassJ 23 A, cmClassJ_isIntegral 23 (by decide) sqf23 A⟩
  let r := cmClassJResidue (by decide) sqf23 A
  have ha : (a : ℂ) = modularJ z := R.cmClassJ_idealClass (by decide) (by decide) sqf23
  have hr : complexTwoResidueMap a = r := rfl
  have hne : r ≠ 0 := cmClassJResidue_ne_zero (by decide) (by decide) sqf23 A
  have hcube : r ^ 3 + r + 1 = 0 := residue_cube23 A
  rcases cmExample23_root_alternatives Q with h₁ | h₂ | h₃ | h₄ | h₅
  · exfalso
    have h : a ^ 2 - 4834944 * a + 14670139392 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 2 - 4834944 * (a : ℂ) + 14670139392 = 0
      simpa only [ha] using h₁
    have he := congrArg complexTwoResidueMap h
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hr] at he
    rw [(show (4834944 : ComplexTwoResidue) = 0 from
        residue_even 4834944 (by decide)), (show (14670139392 : ComplexTwoResidue) = 0 from
        residue_even 14670139392 (by decide)),
      zero_mul, sub_zero, add_zero] at he
    exact (pow_ne_zero 2 hne) he
  · exfalso
    have h : a - 8000 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) - 8000 = 0
      simpa only [ha] using h₂
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_ofNat, map_zero, hr] at he
    rw [(show (8000 : ComplexTwoResidue) = 0 from
        residue_even 8000 (by decide)), sub_zero] at he
    exact hne he
  · exfalso
    have h : a ^ 2 - 1264000 * a - 681472000 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 2 - 1264000 * (a : ℂ) - 681472000 = 0
      simpa only [ha] using h₃
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, hr] at he
    rw [(show (1264000 : ComplexTwoResidue) = 0 from
        residue_even 1264000 (by decide)), (show (681472000 : ComplexTwoResidue) = 0 from
        residue_even 681472000 (by decide)),
      zero_mul, sub_zero, sub_zero] at he
    exact (pow_ne_zero 2 hne) he
  · exfalso
    have h : a ^ 2 + 191025 * a - 121287375 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 2 + 191025 * (a : ℂ) - 121287375 = 0
      simpa only [ha] using h₄
    have he := congrArg complexTwoResidueMap h
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, hr] at he
    rw [(show (191025 : ComplexTwoResidue) = 1 from
        residue_odd 191025 (by decide)), (show (121287375 : ComplexTwoResidue) = 1 from
        residue_odd 121287375 (by decide)), one_mul] at he
    have htwo : (2 : ComplexTwoResidue) = 0 := residue_even 2 (by decide)
    have hthree : r ^ 3 = 1 := by
      calc
        r ^ 3 = (r - 1) * (r ^ 2 + r - 1) + 1 - 2 * (1 - r) := by ring
        _ = 1 := by rw [he, htwo, mul_zero, zero_add, zero_mul, sub_zero]
    rw [hthree] at hcube
    exact hne (by linear_combination hcube - htwo)
  · exact h₅

open scoped BigOperators

private theorem prod_X_sub_C_dvd_of_eval {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (hf : Function.Injective f) (P : ℂ[X])
    (hP : ∀ i, P.eval (f i) = 0) :
    (∏ i, (X - C (f i))) ∣ P := by
  classical
  apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hf).set_pairwise _)
  intro i _
  exact dvd_iff_isRoot.mpr (hP i)

private theorem orientationOne : (1 : ZMod 12) = 1 ∨ (1 : ZMod 12) = 5 ∨
    (1 : ZMod 12) = 7 ∨ (1 : ZMod 12) = 11 := Or.inl rfl

/-- The exact integer classical Hilbert class polynomial for discriminant `-23`. -/
theorem cmHilbertClassPolynomialInt_23 :
    cmHilbertClassPolynomialInt 23 (by decide) sqf23 =
      X ^ 3 + 3491750 * X ^ 2 - 5151296875 * X + 12771880859375 := by
  symm
  apply eq_cmHilbertClassPolynomialInt_of_map_eq
  let P : ℂ[X] := X ^ 3 + C 3491750 * X ^ 2 - C 5151296875 * X + C 12771880859375
  have hp : P.natDegree = 3 := by
    dsimp only [P]
    compute_degree
    all_goals norm_num
  have hm : P.Monic := by
    rw [Monic, leadingCoeff, hp]
    norm_num [P, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]
  change P = cmClassPolynomial 23
  apply eq_of_monic_of_dvd_of_natDegree_le (cmClassPolynomial_monic _) hm
  · rw [cmClassPolynomial]
    apply prod_X_sub_C_dvd_of_eval (cmClassJ 23) (cmClassJ_injective 23)
    intro A
    let e := levelSixOrientedOrbit_equiv_classGroup (by decide : 0 < 23)
      (by decide) sqf23 1 orientationOne
    obtain ⟨Q, hQ⟩ := Quotient.exists_rep (e.symm A)
    have hj := levelSixOrientedOrbit_equiv_classGroup_modularJ (by decide) (by decide)
      sqf23 1 orientationOne Q
    change cmClassJ 23 (e (Quotient.mk _ Q)) = modularJ (Q.val.point (by decide)) at hj
    rw [hQ, Equiv.apply_symm_apply] at hj
    rw [hj]
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] using
      (cmExample23_root_equations Q).1
  · rw [cmClassPolynomial_natDegree, cmClassNumber_23, hp]

/-- The exact integer extended level-six class polynomial for discriminant `-23`. -/
theorem cmLevelSixClassPolynomialInt_23 :
    cmLevelSixClassPolynomialInt (by decide : 0 < 23) (by decide) sqf23 =
      X ^ 3 + 13 * X ^ 2 - 274 * X - 4265 := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_cmLevelSixClassPolynomialInt]
  let P : ℂ[X] := X ^ 3 + C 13 * X ^ 2 - C 274 * X - C 4265
  have hp : P.natDegree = 3 := by
    dsimp only [P]
    compute_degree
    all_goals norm_num
  have hm : P.Monic := by
    rw [Monic, leadingCoeff, hp]
    norm_num [P, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]
  change cmLevelSixClassPolynomial (by decide : 0 < 23) = P
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (cmLevelSixClassPolynomial_monic _) hm
  · let hd : 0 < 23 := by decide
    let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
    let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
    rw [cmLevelSixClassPolynomial]
    apply prod_X_sub_C_dvd_of_eval _ (injective_levelSixCMOrbitJ hd)
    intro A
    obtain ⟨O, hO⟩ := (levelSixOrientedCMOrbit_toExtended_bijective
      (by decide) (by decide) 1 orientationOne).2 A
    obtain ⟨Q, rfl⟩ := Quotient.exists_rep O
    rw [← hO]
    change P.eval (levelSixAnalyticJ (Q.val.point (by decide))) = 0
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] using
      (cmExample23_root_equations Q).2
  · rw [cmLevelSixClassPolynomial_natDegree (by decide) (by decide) sqf23, cmClassNumber_23, hp]

end NewmanParity
