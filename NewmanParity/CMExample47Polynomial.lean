import NewmanParity.CMExample47Arithmetic
import NewmanParity.CMBinaryClassPolynomials
import Mathlib.Tactic.LinearCombination

/-!
# The actual integer Hilbert class polynomial for discriminant `-47`

The reduction of the actual classical singular modulus belongs to the
known quintic over `𝔽₂`. At the same place this excludes every other
factor of the degree-twelve diagonal.
-/

open NumberField Polynomial UpperHalfPlane
open scoped BigOperators

namespace NewmanParity

private theorem sqf47 : Squarefree 47 := (show Nat.Prime 47 by norm_num).squarefree

private theorem residue_quintic47 (A : ClassGroup (𝓞 (CMField 47))) :
    let r := cmClassJResidue (by decide) sqf47 A
    r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1 = 0 := by
  let r := cmClassJResidue (by decide) sqf47 A
  have h := (eval_map_cmHilbertClassPolynomialModTwo_eq_zero_iff (by decide) sqf47 r).mpr
    ⟨A, rfl⟩
  rw [cmHilbertClassPolynomialModTwo_47] at h
  simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    eval_add, eval_pow, eval_X, eval_one, r] using h

private theorem residue_even (n : ℕ) (hn : n % 2 = 0) : (n : ComplexTwoResidue) = 0 := by
  rw [CharP.cast_eq_mod ComplexTwoResidue 2 n, hn, Nat.cast_zero]

private theorem residue_odd (n : ℕ) (hn : n % 2 = 1) : (n : ComplexTwoResidue) = 1 := by
  rw [CharP.cast_eq_mod ComplexTwoResidue 2 n, hn, Nat.cast_one]

private theorem residue_two : (2 : ComplexTwoResidue) = 0 := residue_even 2 (by decide)

private theorem residue_neg_one : (-1 : ComplexTwoResidue) = 1 := by
  linear_combination -residue_two

private theorem residue_neg (r : ComplexTwoResidue) : -r = r := by
  calc
    -r = (-1 : ComplexTwoResidue) * r := (neg_one_mul r).symm
    _ = r := by rw [residue_neg_one, one_mul]

private theorem degreeThree_ne_zero_of_quintic {r : ComplexTwoResidue}
    (hp : r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1 = 0) : r ^ 3 + r + 1 ≠ 0 := by
  intro hq
  have hc : r ^ 2 * (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1) +
      (r ^ 4 + r ^ 3 + r + 1) * (r ^ 3 + r + 1) -
      2 * (r ^ 7 + r ^ 6 + r ^ 5 + 2 * r ^ 4 + r ^ 3 + r ^ 2 + r) = 1 := by ring
  rw [hp, hq, residue_two, mul_zero, mul_zero, zero_mul, add_zero, sub_zero] at hc
  exact zero_ne_one hc

private theorem degreeFour_ne_zero_of_quintic {r : ComplexTwoResidue}
    (hp : r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1 = 0) : r ^ 4 + r + 1 ≠ 0 := by
  intro hq
  have hc : (r ^ 3 + r ^ 2 + r + 1) * (r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1) +
      (r ^ 4 + r ^ 2 + r) * (r ^ 4 + r + 1) -
      2 * (r ^ 8 + r ^ 7 + 2 * r ^ 6 + 3 * r ^ 5 + 2 * r ^ 4 + 2 * r ^ 3 + 2 * r ^ 2 + r) = 1 := by
    ring
  rw [hp, hq, residue_two, mul_zero, mul_zero, zero_mul, add_zero, sub_zero] at hc
  exact zero_ne_one hc

/-- The actual classical invariant at each orientation-one period for `-47`
is a root of the explicit integer quintic. -/
theorem cmExample47_root_equation (Q : LevelSixOrientedCMForm 47 1) :
    let j := modularJ (Q.val.point (by decide))
    j ^ 5 + 2257834125 * j ^ 4 - 9987963828125 * j ^ 3 + 5115161850595703125 * j ^ 2
      - 14982472850828613281250 * j + 16042929600623870849609375 = 0 := by
  let R := Q.val.toPositiveCMForm
  let z := Q.val.point (by decide : 0 < 47)
  let A := R.idealClass (by decide) (by decide) sqf47
  let a : integralClosure ℤ ℂ := ⟨cmClassJ 47 A, cmClassJ_isIntegral 47 (by decide) sqf47 A⟩
  let r := cmClassJResidue (by decide) sqf47 A
  have ha : (a : ℂ) = modularJ z := R.cmClassJ_idealClass (by decide) (by decide) sqf47
  have hr : complexTwoResidueMap a = r := rfl
  have hne : r ≠ 0 := cmClassJResidue_ne_zero (by decide) (by decide) sqf47 A
  have hp : r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + 1 = 0 := residue_quintic47 A
  rcases cmExample47_root_alternatives Q with h₀ | h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇
  · exfalso
    have h : a * (a - 54000) * (a + 32768) * (a - 8000) = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) * ((a : ℂ) - 54000) * ((a : ℂ) + 32768) * ((a : ℂ) - 8000) = 0
      simpa only [ha] using h₀
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (54000 : ComplexTwoResidue) = 0 from
        residue_even 54000 (by decide)),
      (show (32768 : ComplexTwoResidue) = 0 from
        residue_even 32768 (by decide)),
      (show (8000 : ComplexTwoResidue) = 0 from
        residue_even 8000 (by decide))] at he
    simp only [sub_zero, add_zero] at he
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hne hne) hne) hne) he
  · exfalso
    have h : a - 54000 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) - 54000 = 0
      simpa only [ha] using h₁
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_ofNat, map_zero, hr] at he
    rw [(show (54000 : ComplexTwoResidue) = 0 from
        residue_even 54000 (by decide))] at he
    exact hne (by simpa only [sub_zero] using he)
  · exfalso
    have h : a ^ 2 - 2835810000 * a + 6549518250000 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 2 - 2835810000 * (a : ℂ) + 6549518250000 = 0
      simpa only [ha] using h₂
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (2835810000 : ComplexTwoResidue) = 0 from
        residue_even 2835810000 (by decide)),
      (show (6549518250000 : ComplexTwoResidue) = 0 from
        residue_even 6549518250000 (by decide))] at he
    exact (pow_ne_zero 2 hne) (by simpa only [zero_mul, sub_zero, add_zero] using he)
  · exfalso
    have h : a ^ 2 - 52250000 * a + 12167000000 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 2 - 52250000 * (a : ℂ) + 12167000000 = 0
      simpa only [ha] using h₃
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (52250000 : ComplexTwoResidue) = 0 from
        residue_even 52250000 (by decide)),
      (show (12167000000 : ComplexTwoResidue) = 0 from
        residue_even 12167000000 (by decide))] at he
    exact (pow_ne_zero 2 hne) (by simpa only [zero_mul, sub_zero, add_zero] using he)
  · exfalso
    have h : a ^ 3 - 1122662608 * a ^ 2 + 270413882112 * a - 653249011576832 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 3 - 1122662608 * (a : ℂ) ^ 2 + 270413882112 * (a : ℂ) - 653249011576832 = 0
      simpa only [ha] using h₄
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (1122662608 : ComplexTwoResidue) = 0 from
        residue_even 1122662608 (by decide)),
      (show (270413882112 : ComplexTwoResidue) = 0 from
        residue_even 270413882112 (by decide)),
      (show (653249011576832 : ComplexTwoResidue) = 0 from
        residue_even 653249011576832 (by decide))] at he
    exact (pow_ne_zero 3 hne) (by simpa only [zero_mul, sub_zero, add_zero] using he)
  · exfalso
    have h : a ^ 3 + 3491750 * a ^ 2 - 5151296875 * a + 12771880859375 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 3 + 3491750 * (a : ℂ) ^ 2 - 5151296875 * (a : ℂ) + 12771880859375 = 0
      simpa only [ha] using h₅
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (3491750 : ComplexTwoResidue) = 0 from
        residue_even 3491750 (by decide)),
      (show (5151296875 : ComplexTwoResidue) = 1 from
        residue_odd 5151296875 (by decide)),
      (show (12771880859375 : ComplexTwoResidue) = 1 from
        residue_odd 12771880859375 (by decide))] at he
    rw [zero_mul, add_zero, one_mul, sub_eq_add_neg, residue_neg r] at he
    exact degreeThree_ne_zero_of_quintic hp he
  · exfalso
    have h : a ^ 4 + 331531596 * a ^ 3 - 429878960946 * a ^ 2 + 109873509788637459 * a
        + 20919104368024767633 = 0 := by
      apply Subtype.val_injective
      change (a : ℂ) ^ 4 + 331531596 * (a : ℂ) ^ 3 - 429878960946 * (a : ℂ) ^ 2
        + 109873509788637459 * (a : ℂ)
        + 20919104368024767633 = 0
      simpa only [ha] using h₆
    have he := congrArg complexTwoResidueMap h
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_zero, hr] at he
    rw [(show (331531596 : ComplexTwoResidue) = 0 from
        residue_even 331531596 (by decide)),
      (show (429878960946 : ComplexTwoResidue) = 0 from
        residue_even 429878960946 (by decide)),
      (show (109873509788637459 : ComplexTwoResidue) = 1 from
        residue_odd 109873509788637459 (by decide)),
      (show (20919104368024767633 : ComplexTwoResidue) = 1 from
        residue_odd 20919104368024767633 (by decide))] at he
    exact degreeFour_ne_zero_of_quintic hp (by
      simpa only [zero_mul, sub_zero, add_zero, one_mul] using he)
  · exact h₇

/-- The exact integer classical Hilbert class polynomial for discriminant `-47`. -/
theorem cmHilbertClassPolynomialInt_47 :
    cmHilbertClassPolynomialInt 47 (by decide) sqf47 =
      X ^ 5 + 2257834125 * X ^ 4 - 9987963828125 * X ^ 3 + 5115161850595703125 * X ^ 2
        - 14982472850828613281250 * X + 16042929600623870849609375 := by
  symm
  apply eq_cmHilbertClassPolynomialInt_of_map_eq
  let P : ℂ[X] := X ^ 5 + C 2257834125 * X ^ 4 - C 9987963828125 * X ^ 3
    + C 5115161850595703125 * X ^ 2 - C 14982472850828613281250 * X + C 16042929600623870849609375
  have hp : P.natDegree = 5 := by
    dsimp only [P]
    compute_degree
    all_goals norm_num
  have hm : P.Monic := by
    rw [Monic, leadingCoeff, hp]
    norm_num [P, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_ofNat]
  change P = cmClassPolynomial 47
  apply eq_of_monic_of_dvd_of_natDegree_le (cmClassPolynomial_monic _) hm
  · rw [cmClassPolynomial]
    apply Finset.prod_dvd_of_coprime
      ((pairwise_coprime_X_sub_C (cmClassJ_injective 47)).set_pairwise _)
    intro A _
    apply dvd_iff_isRoot.mpr
    let hβ : (1 : ZMod 12) = 1 ∨ (1 : ZMod 12) = 5 ∨ (1 : ZMod 12) = 7 ∨
        (1 : ZMod 12) = 11 := Or.inl rfl
    let e := levelSixOrientedOrbit_equiv_classGroup (by decide : 0 < 47) (by decide) sqf47 1 hβ
    obtain ⟨Q, hQ⟩ := Quotient.exists_rep (e.symm A)
    have hj := levelSixOrientedOrbit_equiv_classGroup_modularJ (by decide) (by decide) sqf47 1 hβ Q
    change cmClassJ 47 (e (Quotient.mk _ Q)) = modularJ (Q.val.point (by decide)) at hj
    rw [hQ, Equiv.apply_symm_apply] at hj
    rw [IsRoot.def, hj]
    simpa only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] using
      cmExample47_root_equation Q
  · rw [cmClassPolynomial_natDegree, cmClassNumber_47, hp]

end NewmanParity
