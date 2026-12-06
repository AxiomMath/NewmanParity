module

public import NewmanParity.HeckeProducts
import Mathlib.Tactic.Ring

/-!
# Transposition of characteristic-two Hecke coefficient actions

A matrix of coefficients can be acted on in either index. If the two actions agree
for each of the specified primes on the input matrix, the corresponding products
agree with the order of composition reversed. The divisor formula at square-free
indices then removes the dependence on the order of that composition.
-/

public section

open Finset

namespace NewmanParity

private abbrev Coefficients := ℤ → ZMod 2
private abbrev CoefficientMatrix := ℤ → ℤ → ZMod 2

private def rowAction (H : Coefficients → Coefficients) (B : CoefficientMatrix) :
    CoefficientMatrix := fun i ↦ H (B i)

private def colAction (H : Coefficients → Coefficients) (B : CoefficientMatrix) :
    CoefficientMatrix := fun i j ↦ H (fun k ↦ B k j) i

private theorem heckeModTwoCoeff_add (p : ℕ) (a b : Coefficients) :
    heckeModTwoCoeff p (a + b) = heckeModTwoCoeff p a + heckeModTwoCoeff p b := by
  funext j
  simp only [heckeModTwoCoeff, coeffAtQuotient, Pi.add_apply]
  split_ifs <;> ring

private theorem heckeBetaPrime_add (p k : ℕ) (a b : Coefficients) :
    heckeBetaPrime p k (a + b) = heckeBetaPrime p k a + heckeBetaPrime p k b := by
  induction k using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [heckeBetaPrime]
      · simpa only [heckeBetaPrime] using heckeModTwoCoeff_add p a b
      · rw [heckeBetaPrime, heckeModTwoCoeff_add, ih (k + 1) (by omega), ih k (by omega)]
        simp only [heckeBetaPrime]
        abel

private theorem rowAction_betaPrime_add (p k : ℕ) (A B : CoefficientMatrix) :
    rowAction (heckeBetaPrime p k) (A + B) =
      rowAction (heckeBetaPrime p k) A + rowAction (heckeBetaPrime p k) B := by
  funext i
  exact heckeBetaPrime_add p k (A i) (B i)

private theorem colAction_prime_add (p : ℕ) (A B : CoefficientMatrix) :
    colAction (heckeModTwoCoeff p) (A + B) =
      colAction (heckeModTwoCoeff p) A + colAction (heckeModTwoCoeff p) B := by
  funext i j
  exact congrFun (heckeModTwoCoeff_add p (fun k ↦ A k j) (fun k ↦ B k j)) i

private theorem prime_row_commute_prime_col (p q : ℕ) (B : CoefficientMatrix) :
    rowAction (heckeModTwoCoeff p) (colAction (heckeModTwoCoeff q) B) =
      colAction (heckeModTwoCoeff q) (rowAction (heckeModTwoCoeff p) B) := by
  funext i j
  simp only [rowAction, colAction, heckeModTwoCoeff, coeffAtQuotient]
  split_ifs <;> ring

private theorem betaPrime_row_commute_prime_col (p q k : ℕ) (B : CoefficientMatrix) :
    rowAction (heckeBetaPrime p k) (colAction (heckeModTwoCoeff q) B) =
      colAction (heckeModTwoCoeff q) (rowAction (heckeBetaPrime p k) B) := by
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact prime_row_commute_prime_col p q B
      · change
          rowAction (heckeBetaPrime p (k + 1))
            (rowAction (heckeModTwoCoeff p) (colAction (heckeModTwoCoeff q) B)) +
            rowAction (heckeBetaPrime p k) (colAction (heckeModTwoCoeff q) B) =
          colAction (heckeModTwoCoeff q)
            (rowAction (heckeBetaPrime p (k + 1)) (rowAction (heckeModTwoCoeff p) B) +
              rowAction (heckeBetaPrime p k) B)
        rw [prime_row_commute_prime_col, ih (k + 1) (by omega), ih k (by omega),
          colAction_prime_add]

private theorem betaPrime_row_commute_betaPrime_col (p q k l : ℕ) (B : CoefficientMatrix) :
    rowAction (heckeBetaPrime p k) (colAction (heckeBetaPrime q l) B) =
      colAction (heckeBetaPrime q l) (rowAction (heckeBetaPrime p k) B) := by
  induction l using Nat.strong_induction_on generalizing B with
  | ind l ih =>
      rcases l with _ | _ | l
      · rfl
      · exact betaPrime_row_commute_prime_col p q k B
      · change rowAction (heckeBetaPrime p k)
          (colAction (heckeBetaPrime q (l + 1)) (colAction (heckeModTwoCoeff q) B) +
            colAction (heckeBetaPrime q l) B) =
          colAction (heckeBetaPrime q (l + 1))
            (colAction (heckeModTwoCoeff q) (rowAction (heckeBetaPrime p k) B)) +
            colAction (heckeBetaPrime q l) (rowAction (heckeBetaPrime p k) B)
        rw [rowAction_betaPrime_add, ih (l + 1) (by omega), ih l (by omega),
          betaPrime_row_commute_prime_col]

private theorem betaPrime_row_eq_col_of_prime (p k : ℕ) (B : CoefficientMatrix)
    (h : rowAction (heckeModTwoCoeff p) B = colAction (heckeModTwoCoeff p) B) :
    rowAction (heckeBetaPrime p k) B = colAction (heckeBetaPrime p k) B := by
  induction k using Nat.strong_induction_on generalizing B with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact h
      · have hc : rowAction (heckeModTwoCoeff p) (colAction (heckeModTwoCoeff p) B) =
            colAction (heckeModTwoCoeff p) (colAction (heckeModTwoCoeff p) B) := by
          rw [prime_row_commute_prime_col, h]
        change rowAction (heckeBetaPrime p (k + 1)) (rowAction (heckeModTwoCoeff p) B) +
          rowAction (heckeBetaPrime p k) B =
          colAction (heckeBetaPrime p (k + 1)) (colAction (heckeModTwoCoeff p) B) +
            colAction (heckeBetaPrime p k) B
        rw [h, ih (k + 1) (by omega) _ hc, ih k (by omega) _ h]

private theorem betaPrime_row_commute_betaProduct_col (p k : ℕ) (e : ℕ → ℕ) (ps : List ℕ)
    (B : CoefficientMatrix) :
    rowAction (heckeBetaPrime p k) (colAction (heckeBetaProduct e ps) B) =
      colAction (heckeBetaProduct e ps) (rowAction (heckeBetaPrime p k) B) := by
  induction ps generalizing B with
  | nil => rfl
  | cons q ps ih =>
      change rowAction (heckeBetaPrime p k)
          (colAction (heckeBetaPrime q (e q)) (colAction (heckeBetaProduct e ps) B)) =
        colAction (heckeBetaPrime q (e q))
          (colAction (heckeBetaProduct e ps) (rowAction (heckeBetaPrime p k) B))
      rw [betaPrime_row_commute_betaPrime_col, ih]

private theorem heckeBetaProduct_append (e : ℕ → ℕ) (ps qs : List ℕ) (b : Coefficients) :
    heckeBetaProduct e (ps ++ qs) b = heckeBetaProduct e ps (heckeBetaProduct e qs b) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, heckeBetaProduct, ih]

private theorem betaProduct_row_eq_col_reverse (e : ℕ → ℕ) (ps : List ℕ)
    (B : CoefficientMatrix)
    (h : ∀ p ∈ ps, rowAction (heckeModTwoCoeff p) B = colAction (heckeModTwoCoeff p) B) :
    rowAction (heckeBetaProduct e ps) B = colAction (heckeBetaProduct e ps.reverse) B := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p List.mem_cons_self
      have hps : ∀ q ∈ ps, rowAction (heckeModTwoCoeff q) B = colAction (heckeModTwoCoeff q) B :=
        fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
      change rowAction (heckeBetaPrime p (e p)) (rowAction (heckeBetaProduct e ps) B) = _
      rw [ih hps, betaPrime_row_commute_betaProduct_col, betaPrime_row_eq_col_of_prime _ _ _ hp]
      funext i j
      simp only [colAction, List.reverse_cons, heckeBetaProduct_append, heckeBetaProduct]

/-- Equality of the two prime-index actions on a coefficient matrix extends to a product
of the prime-power recurrences, with the transposed product in reversed order. -/
theorem heckeBetaProduct_transpose (e : ℕ → ℕ) (ps : List ℕ) (B : ℤ → ℤ → ZMod 2)
    (h : ∀ p ∈ ps, ∀ i j, heckeModTwoCoeff p (B i) j = heckeModTwoCoeff p (fun k ↦ B k j) i)
    (i j : ℤ) :
    heckeBetaProduct e ps (B i) j = heckeBetaProduct e ps.reverse (fun k ↦ B k j) i := by
  exact congrFun (congrFun (betaProduct_row_eq_col_reverse e ps B fun p hp ↦ funext₂ (h p hp)) i) j


/-- At two square-free indices, transposition becomes an identity of
complementary-divisor sums. The hypothesis only concerns the single-prime
coefficient operators on the input matrix. -/
theorem heckeBeta_divisor_duality {m d D : ℕ} (hm : m ≠ 0)
    (hd : Squarefree d) (hD : Squarefree D) (B : ℤ → ℤ → ZMod 2)
    (h : ∀ p ∈ m.primeFactors, ∀ i j,
      heckeModTwoCoeff p (B i) j = heckeModTwoCoeff p (fun k ↦ B k j) i) :
    (∑ u ∈ m.divisors, if (m / u).Coprime d then B D ((d : ℤ) * (u : ℤ) ^ 2) else 0) =
      ∑ u ∈ m.divisors, if (m / u).Coprime D then B ((D : ℤ) * (u : ℤ) ^ 2) d else 0 := by
  let ps := m.primeFactors.sort (· ≤ ·)
  let e : ℕ → ℕ := m.factorization
  have hnd : ps.Nodup := m.primeFactors.sort_nodup _
  have hprime (p : ℕ) (hp : p ∈ ps) : p.Prime :=
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
  have hin : heckePrimePowerIndex e ps = m := heckePrimePowerIndex_sort hm
  have hin' : heckePrimePowerIndex e ps.reverse = m := by
    have he : heckePrimePowerIndex e ps.reverse = heckePrimePowerIndex e ps := by
      unfold heckePrimePowerIndex
      rw [List.map_reverse, List.prod_reverse]
    exact he.trans hin
  have htr := heckeBetaProduct_transpose e ps B
    (fun p hp ↦ h p ((Finset.mem_sort _).mp hp)) D d
  rw [heckeBetaProduct_apply e ps hnd hprime hd,
    heckeBetaProduct_apply e ps.reverse (List.nodup_reverse.mpr hnd)
      (fun p hp ↦ hprime p (List.mem_reverse.mp hp)) hD,
    hin, hin'] at htr
  exact htr

/-- Transposition with one index equal to one eliminates the selector on that side. -/
theorem heckeBeta_divisor_duality_at_one {m d : ℕ} (hm : m ≠ 0) (hd : Squarefree d)
    (B : ℤ → ℤ → ZMod 2)
    (h : ∀ p ∈ m.primeFactors, ∀ i j,
      heckeModTwoCoeff p (B i) j = heckeModTwoCoeff p (fun k ↦ B k j) i) :
    (∑ u ∈ m.divisors, B ((u : ℤ) ^ 2) d) =
      ∑ u ∈ m.divisors, if (m / u).Coprime d then B 1 ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  simpa only [Nat.cast_one, one_mul, ite_eq_left (Nat.coprime_one_right _)] using
    (heckeBeta_divisor_duality hm hd squarefree_one B h).symm

end NewmanParity
