import NewmanParity.CMRationalJ
import NewmanParity.CMRationalPolynomial
import NewmanParity.CMReducedFormEnumeration

/-!
# Effective integral Hilbert class polynomial

The canonical reduced forms give the exact roots of the integral class
polynomial. Rational disks compute their monic product and stop at an
accuracy that certifies integer rounding. No partition values are queried.
-/

open Polynomial
open scoped BigOperators

namespace NewmanParity

/-- A list of the canonical triples, with their checked membership proofs. -/
def cmCanonicalReducedTripleAttachList (D : ℕ) : List (cmCanonicalReducedTriples D) :=
  (cmCanonicalReducedTripleList D).attach.map fun t ↦ ⟨t.val, by
    rw [← toFinset_cmCanonicalReducedTripleList D]
    exact List.mem_toFinset.mpr t.property⟩

@[simp] theorem map_val_cmCanonicalReducedTripleAttachList (D : ℕ) :
    (cmCanonicalReducedTripleAttachList D).map Subtype.val = cmCanonicalReducedTripleList D := by
  simp [cmCanonicalReducedTripleAttachList, List.map_map, Function.comp_def,
    List.attach_map_subtype_val]

private theorem nodup_cmCanonicalReducedTripleAttachList (D : ℕ) :
    (cmCanonicalReducedTripleAttachList D).Nodup := by
  apply List.Nodup.of_map Subtype.val
  rw [map_val_cmCanonicalReducedTripleAttachList]
  exact nodup_cmCanonicalReducedTripleList D

private theorem toFinset_cmCanonicalReducedTripleAttachList (D : ℕ) :
    (cmCanonicalReducedTripleAttachList D).toFinset = Finset.univ := by
  classical
  ext t
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  have ht : t.val ∈ (cmCanonicalReducedTripleList D).toFinset :=
    (congrArg (fun s : Finset (ℤ × ℤ × ℤ) ↦ t.val ∈ s)
      (toFinset_cmCanonicalReducedTripleList D)).mpr t.property
  unfold cmCanonicalReducedTripleAttachList
  exact List.mem_map.mpr ⟨⟨t.val, List.mem_toFinset.mp ht⟩,
    List.mem_attach _ _, Subtype.ext rfl⟩

/-- Rational disk sequences for the singular moduli indexed by the canonical forms. -/
def cmReducedRootApproximations (D : ℕ) (hd : 0 < D) : List CMRationalApprox :=
  (cmCanonicalReducedTripleAttachList D).map fun t ↦
    let Q := cmCanonicalReducedTripleToForm t
    (cmJApprox Q hd (Q.three_mul_a_sq_le (cmCanonicalReducedTripleToForm_isCanonical t).1)).val

private theorem forall₂_map_approximates {α : Type*} (l : List α)
    (f : α → CMRationalApprox) (g : α → ℂ) (h : ∀ a, (f a).Approximates (g a)) :
    List.Forall₂ CMRationalApprox.Approximates (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (h a) ih

private theorem cmReducedRootApproximations_approximates (D : ℕ) (hd : 0 < D) :
    List.Forall₂ CMRationalApprox.Approximates (cmReducedRootApproximations D hd)
      ((cmCanonicalReducedTripleAttachList D).map fun t ↦
        modularJ ((cmCanonicalReducedTripleToForm t).point hd)) := by
  exact forall₂_map_approximates _ _ _ fun t ↦ (cmJApprox _ _ _).property

private theorem map_cmHilbertClassPolynomialInt_eq_reducedTripleList_prod (D : ℕ) (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).map (Int.castRingHom ℂ) =
      (((cmCanonicalReducedTripleAttachList D).map fun t ↦
        modularJ ((cmCanonicalReducedTripleToForm t).point hd)).map fun z ↦ X - C z).prod := by
  rw [List.map_map, ← List.prod_toFinset _ (nodup_cmCanonicalReducedTripleAttachList D),
    toFinset_cmCanonicalReducedTripleAttachList]
  simpa only [Function.comp_apply, modularJ] using
    map_cmHilbertClassPolynomialInt_eq_reducedTriples_prod hd hD hsq

/-- Compute the integer coefficients of the classical Hilbert class polynomial in ascending
order for a split fundamental discriminant `−D`. -/
def cmHilbertClassCoefficients (D : ℕ) (hD : D % 24 = 23) (_hsq : Squarefree D) : List ℤ :=
  let hd : 0 < D := by omega
  (cmApproxRootCoeffList (cmReducedRootApproximations D hd)).map cmApproxRoundInteger

/-- All coefficients of the executable list agree with the actual integral Hilbert class
polynomial; a coefficient beyond the list is zero. -/
theorem getD_cmHilbertClassCoefficients_eq (D : ℕ) (hD : D % 24 = 23)
    (hsq : Squarefree D) (i : ℕ) :
    (cmHilbertClassCoefficients D hD hsq)[i]?.getD 0 =
      (cmHilbertClassPolynomialInt D hD hsq).coeff i := by
  let hd : 0 < D := by omega
  let A := cmApproxRootCoeffList (cmReducedRootApproximations D hd)
  have ha := cmApproxRootCoeffList_approximates
    (cmReducedRootApproximations_approximates D hd) i
  rw [← map_cmHilbertClassPolynomialInt_eq_reducedTripleList_prod D hd hD hsq,
    Polynomial.coeff_map] at ha
  change (cmApproxCoeffAt A i).Approximates
    (↑((cmHilbertClassPolynomialInt D hD hsq).coeff i) : ℂ) at ha
  have hround := cmApproxRoundInteger_eq ha
  change (A.map cmApproxRoundInteger)[i]?.getD 0 = _
  rw [List.getElem?_map]
  change cmApproxRoundInteger (cmApproxCoeffAt A i) = _ at hround
  unfold cmApproxCoeffAt at hround
  cases hi : A[i]? with
  | none =>
    rw [hi] at hround
    have hz : cmApproxRoundInteger (CMRationalApprox.ofRat 0) = 0 := by
      apply cmApproxRoundInteger_eq
      simpa using CMRationalApprox.ofRat_approximates 0
    simpa [hz] using hround
  | some a => simpa [hi] using hround

/-- The executable list ends at the actual leading coefficient. -/
theorem length_cmHilbertClassCoefficients (D : ℕ) (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassCoefficients D hD hsq).length =
      (cmHilbertClassPolynomialInt D hD hsq).natDegree + 1 := by
  rw [cmHilbertClassCoefficients, List.length_map, length_cmApproxRootCoeffList,
    cmReducedRootApproximations, List.length_map, natDegree_cmHilbertClassPolynomialInt]
  simpa [cmCanonicalReducedTripleAttachList] using
    length_cmCanonicalReducedTripleList (show 0 < D by omega) hD hsq

end NewmanParity
