module

public import NewmanParity.CMRationalApprox
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.OfFn

/-!
# Coefficient approximation and certified integer recovery

Multiply monic linear factors in ascending coefficient order. A final rational
radius smaller than one half certifies rounding to the unique integer.
-/

public section

open Polynomial

namespace NewmanParity

open CMRationalApprox

/-- The coefficient disk sequence, with zero outside the represented degrees. -/
@[expose] def cmApproxCoeffAt (l : List CMRationalApprox) (i : ℕ) : CMRationalApprox :=
  l[i]?.getD (ofRat 0)

/-- Multiply a coefficient list by `X − z`, preserving ascending degree order. -/
@[expose] def cmApproxMulLinear (z : CMRationalApprox) (l : List CMRationalApprox) :
    List CMRationalApprox :=
  List.ofFn fun i : Fin (l.length + 1) ↦
    let b := if (i : ℕ) = 0 then ofRat 0 else cmApproxCoeffAt l ((i : ℕ) - 1)
    b.sub (z.mul (cmApproxCoeffAt l i.val))

/-- Coefficient approximations to the monic product of the linear root factors. -/
@[expose] def cmApproxRootCoeffList : List CMRationalApprox → List CMRationalApprox
  | [] => [ofRat 1]
  | z :: zs => cmApproxMulLinear z (cmApproxRootCoeffList zs)

@[simp] theorem length_cmApproxRootCoeffList (l : List CMRationalApprox) :
    (cmApproxRootCoeffList l).length = l.length + 1 := by
  induction l <;> simp [cmApproxRootCoeffList, cmApproxMulLinear, *]

private theorem natDegree_rootProduct_le (l : List ℂ) :
    ((l.map fun z ↦ X - C z).prod : ℂ[X]).natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C]
    omega

/-- Every coefficient disk sequence encloses the matching exact polynomial coefficient. -/
theorem cmApproxRootCoeffList_approximates {A : List CMRationalApprox} {Z : List ℂ}
    (h : List.Forall₂ Approximates A Z) (i : ℕ) :
    (cmApproxCoeffAt (cmApproxRootCoeffList A) i).Approximates
      (((Z.map fun z ↦ X - C z).prod : ℂ[X]).coeff i) := by
  induction h generalizing i with
  | nil =>
    cases i with
    | zero => simpa [cmApproxCoeffAt, cmApproxRootCoeffList] using ofRat_approximates 1
    | succ i =>
      change (ofRat 0).Approximates ((1 : ℂ[X]).coeff (i + 1))
      simpa only [Polynomial.coeff_one, Nat.succ_ne_zero, ite_false, Rat.cast_zero] using
        ofRat_approximates 0
  | @cons a z as zs ha h ih =>
    have hlen : as.length = zs.length := h.length_eq
    by_cases hi : i < (cmApproxRootCoeffList as).length + 1
    · rw [cmApproxCoeffAt, cmApproxRootCoeffList, cmApproxMulLinear, List.getElem?_ofFn,
        dite_eq_left hi, Option.getD_some, List.map_cons, List.prod_cons, sub_mul, coeff_sub,
        coeff_C_mul]
      cases i with
      | zero =>
        simpa only [↓reduceIte, coeff_X_mul_zero, Rat.cast_zero] using
          (ofRat_approximates 0).sub (ha.mul (ih 0))
      | succ i =>
        simpa only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, coeff_X_mul] using
          (ih i).sub (ha.mul (ih (i + 1)))
    · rw [cmApproxCoeffAt, cmApproxRootCoeffList, cmApproxMulLinear, List.getElem?_ofFn,
        dite_eq_right hi, Option.getD_none]
      have hn : (z :: zs).length < i := by
        rw [length_cmApproxRootCoeffList, hlen, List.length_cons] at *
        omega
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_rootProduct_le _).trans_lt hn)]
      simpa only [Rat.cast_zero] using ofRat_approximates 0

/-- Select a disk of radius strictly below one half and round its real center. -/
@[expose] def cmApproxRoundInteger (A : CMRationalApprox) : ℤ :=
  let B := A.ball (A.sampleIndex (1 / 2) (by norm_num))
  ⌊B.center.re + 1 / 2⌋

/-- Rounding returns the true integer whenever the disks enclose an integer. -/
theorem cmApproxRoundInteger_eq {A : CMRationalApprox} {m : ℤ}
    (h : A.Approximates (m : ℂ)) : cmApproxRoundInteger A = m := by
  let k := A.sampleIndex (1 / 2) (by norm_num)
  let B := A.ball k
  change ⌊B.center.re + 1 / 2⌋ = m
  have hk : (B.radius : ℝ) < (1 / 2 : ℝ) := by
    have hcast := (Rat.cast_lt (K := ℝ)).2 (A.sampleIndex_spec (1 / 2) (by norm_num))
    norm_num at hcast
    exact hcast
  have hd : |(m : ℝ) - (B.center.re : ℝ)| ≤ (B.radius : ℝ) := by
    simpa only [Complex.sub_re, Complex.intCast_re, CMRationalComplex.embed_re] using
      (Complex.abs_re_le_norm ((m : ℂ) - CMRationalComplex.embed B.center)).trans (h k)
  have hh := abs_lt.mp (hd.trans_lt hk)
  apply Int.floor_eq_iff.mpr
  refine ⟨(Rat.cast_le (K := ℝ)).1 ?_, (Rat.cast_lt (K := ℝ)).1 ?_⟩
  · push_cast
    norm_num
    linarith only [hh.2]
  · push_cast
    norm_num
    linarith only [hh.1]

end NewmanParity
