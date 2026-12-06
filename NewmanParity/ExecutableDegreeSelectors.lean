import NewmanParity.BinaryPolynomialSupport
import NewmanParity.ParityDegreeSelectors

/-!
# Executable degree selectors from integer coefficients

From an ascending-degree coefficient list of the classical Hilbert class polynomial,
finite-support arithmetic computes the edge polynomial, the two numerators, and
both degree gaps. The coefficient-list specification uses zero beyond the end;
it imposes no extra normalization or padding convention.
-/

namespace NewmanParity.BinaryPolynomialSupport

open Polynomial

/-- Multiplication of the formal derivative by `X` keeps precisely the odd exponents. -/
def euler (s : Finset ℕ) : Finset ℕ := s.filter fun i ↦ i % 2 = 1

@[simp] theorem toPolynomial_euler (s : Finset ℕ) :
    toPolynomial (euler s) = eulerDerivative (toPolynomial s) := by
  ext i
  rw [coeff_eulerDerivative]
  simp only [coeff_toPolynomial, euler, Finset.mem_filter]
  rw [← ZMod.natCast_mod i 2]
  have hi : i % 2 = 0 ∨ i % 2 = 1 := by omega
  by_cases hs : i ∈ s <;> rcases hi with hi | hi <;> simp [hs, hi]

/-- The support of `(X + 1)L + G`, with `L = XG′`. -/
def evenNum (s : Finset ℕ) : Finset ℕ :=
  let l := euler s
  add (add (shift 1 l) l) s

@[simp] theorem toPolynomial_evenNum (s : Finset ℕ) :
    toPolynomial (evenNum s) = evenNumerator (toPolynomial s) := by
  simp [evenNum, evenNumerator_eq, add_mul]

end NewmanParity.BinaryPolynomialSupport

namespace NewmanParity

open Polynomial BinaryPolynomialSupport

/-- The binary edge support computed from ascending-degree integer coefficients. -/
def binaryEdgeFromCoefficients (cs : List ℤ) : Finset ℕ := edge (ofIntCoefficients cs)

/-- The executable support recovers the actual normalized edge polynomial of a monic input. -/
theorem toPolynomial_binaryEdgeFromCoefficients {cs : List ℤ} {P : ℤ[X]} (hP : P.Monic)
    (hc : ∀ i, cs[i]?.getD 0 = P.coeff i) :
    toPolynomial (binaryEdgeFromCoefficients cs) =
      edgePolynomial (P.map (Int.castRingHom (ZMod 2))) := by
  have hm := hP.map (Int.castRingHom (ZMod 2))
  have hs : (ofIntCoefficients cs).Nonempty := by
    by_contra he
    have hz := toPolynomial_ofIntCoefficients hc
    rw [Finset.not_nonempty_iff_eq_empty.mp he, toPolynomial_empty] at hz
    exact hm.ne_zero hz.symm
  rw [binaryEdgeFromCoefficients, toPolynomial_edge hs, toPolynomial_ofIntCoefficients hc]

/-- The odd degree gap and undilated even degree candidate computed from the coefficient list. -/
def parityDegreeGapsFromCoefficients (cs : List ℤ) : ℕ × ℕ :=
  let h := degree (ofIntCoefficients cs)
  let g := binaryEdgeFromCoefficients cs
  (2 * h - degree (euler g), 2 * h + 1 - degree (evenNum g))

/-- For a monic integer input, both executable gaps are those of the corresponding polynomials. -/
theorem parityDegreeGapsFromCoefficients_eq {cs : List ℤ} {P : ℤ[X]} (hP : P.Monic)
    (hc : ∀ i, cs[i]?.getD 0 = P.coeff i) :
    let g := edgePolynomial (P.map (Int.castRingHom (ZMod 2)))
    parityDegreeGapsFromCoefficients cs =
      (2 * P.natDegree - (eulerDerivative g).natDegree,
        2 * P.natDegree + 1 - (evenNumerator g).natDegree) := by
  simp only [parityDegreeGapsFromCoefficients, ← natDegree_toPolynomial,
    toPolynomial_euler, toPolynomial_evenNum, toPolynomial_binaryEdgeFromCoefficients hP hc,
    toPolynomial_ofIntCoefficients hc, hP.natDegree_map]

/-- A coefficient list for the classical Hilbert class polynomial computes the exact odd gap
and undilated even candidate used in the parity theorems. -/
theorem parityDegreeGapsFromHilbertCoefficients_eq {D : ℕ} (hD : D % 24 = 23)
    (hsq : Squarefree D) {cs : List ℤ}
    (hc : ∀ i, cs[i]?.getD 0 = (cmHilbertClassPolynomialInt D hD hsq).coeff i) :
    parityDegreeGapsFromCoefficients cs =
      (cmOddDegreeMultiplier D hD hsq, cmEvenDegreeCandidate D hD hsq) := by
  rw [parityDegreeGapsFromCoefficients_eq (monic_cmHilbertClassPolynomialInt D hD hsq) hc]
  simp only [natDegree_cmHilbertClassPolynomialInt, cmHilbertClassPolynomialModTwo,
    cmOddDegreeMultiplier, cmEvenDegreeCandidate]

end NewmanParity
