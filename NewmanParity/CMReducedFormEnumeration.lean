import NewmanParity.CMCanonicalReducedForms
import NewmanParity.CMIntegrality
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.ProdSigma

/-!
# Finite integral input for the classical class polynomial

The exact executable enumeration loops through `a ≤ √(D/3)` and
`-a < b ≤ a`, then recovers `c` by exact integer division. Each retained
triple corresponds to one ideal class, so the product indexed by these
triples is the classical polynomial over `ℂ`.
-/

open NumberField UpperHalfPlane Polynomial
open scoped BigOperators

namespace NewmanParity

/-- The integral search limit for the first reduced coefficient. -/
def cmReducedFormLimit (D : ℕ) : ℕ := Nat.sqrt (D / 3)

/-- Coordinates for the finite search for reduced forms. -/
abbrev CMReducedFormIndex (D : ℕ) := Fin (cmReducedFormLimit D) × Fin (2 * cmReducedFormLimit D + 1)

/-- The candidate triple has `c = (b²+D)/(4a)`, using integer division. -/
def cmReducedFormTriple (D : ℕ) (p : CMReducedFormIndex D) : ℤ × ℤ × ℤ :=
  let a : ℤ := p.1.val + 1
  let b : ℤ := (p.2.val : ℤ) - cmReducedFormLimit D
  (a, b, (b ^ 2 + D) / (4 * a))

/-- The integral check for the discriminant and the canonical reduction convention. -/
def IsCMReducedFormTriple (D : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  let (a, b, c) := t
  0 < a ∧ -a < b ∧ b ≤ a ∧ a ≤ c ∧ (a = c → 0 ≤ b) ∧ b ^ 2 - 4 * a * c = -(D : ℤ)

instance (D : ℕ) (t : ℤ × ℤ × ℤ) : Decidable (IsCMReducedFormTriple D t) := by
  rcases t with ⟨a, b, c⟩
  unfold IsCMReducedFormTriple
  infer_instance

/-- Compute all the distinct canonical reduced triples using only integer arithmetic. -/
def cmCanonicalReducedTriples (D : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.univ : Finset (CMReducedFormIndex D)).image (cmReducedFormTriple D)).filter
    (IsCMReducedFormTriple D)

/-- Ordered executable list of the same canonical reduced triples. -/
def cmCanonicalReducedTripleList (D : ℕ) : List (ℤ × ℤ × ℤ) :=
  let B := cmReducedFormLimit D
  ((((List.finRange B).product (List.finRange (2 * B + 1))).map (cmReducedFormTriple D)).filter
    (fun t ↦ decide (IsCMReducedFormTriple D t))).eraseDups

@[simp] theorem toFinset_cmCanonicalReducedTripleList (D : ℕ) :
    (cmCanonicalReducedTripleList D).toFinset = cmCanonicalReducedTriples D := by
  ext t
  simp [cmCanonicalReducedTripleList, cmCanonicalReducedTriples]

theorem nodup_cmCanonicalReducedTripleList (D : ℕ) : (cmCanonicalReducedTripleList D).Nodup := by
  exact List.nodup_eraseDups

private theorem isCMReducedFormTriple_of_mem {D : ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ cmCanonicalReducedTriples D) : IsCMReducedFormTriple D t :=
  (Finset.mem_filter.mp ht).2

private theorem cmForm_a_le_limit {D : ℕ} {Q : PositiveCMForm D}
    (hQ : Q.IsReduced) : Q.a ≤ cmReducedFormLimit D := by
  have ha : (Q.a.toNat : ℤ) = Q.a := Int.toNat_of_nonneg Q.a_pos.le
  suffices h : Q.a.toNat ≤ cmReducedFormLimit D by
    have hcast : (Q.a.toNat : ℤ) ≤ cmReducedFormLimit D := by exact_mod_cast h
    simpa only [ha] using hcast
  apply Nat.le_sqrt'.mpr
  have hsq := Q.three_mul_a_sq_le hQ
  have hsq' : 3 * Q.a.toNat ^ 2 ≤ D := by exact_mod_cast (by rwa [ha] :
    (3 : ℤ) * (Q.a.toNat : ℤ)^2 ≤ D)
  omega

private theorem cmForm_triple_mem {D : ℕ} {Q : PositiveCMForm D} (hQ : Q.IsCanonicalReduced) :
    (Q.a, Q.b, Q.c) ∈ cmCanonicalReducedTriples D := by
  let B := cmReducedFormLimit D
  have hBound : Q.a ≤ B := cmForm_a_le_limit hQ.1
  have ha : 0 < Q.a := Q.a_pos
  obtain ⟨⟨hb₁, hb₂, hc⟩, hboundary⟩ := hQ
  let p : CMReducedFormIndex D :=
    (⟨(Q.a - 1).toNat, by omega⟩, ⟨(Q.b + B).toNat, by omega⟩)
  have hap : (p.1.val : ℤ) + 1 = Q.a := by dsimp [p]; omega
  have hbp : (p.2.val : ℤ) - B = Q.b := by dsimp [p]; omega
  have hcp : (Q.b ^ 2 + D) / (4 * Q.a) = Q.c := by
    rw [show Q.b ^ 2 + D = Q.c * (4 * Q.a) by linarith [Q.disc],
      Int.mul_ediv_cancel _ (show 4 * Q.a ≠ 0 by omega)]
  have hp : cmReducedFormTriple D p = (Q.a, Q.b, Q.c) := by
    simp only [cmReducedFormTriple, hap, ← show B = cmReducedFormLimit D from rfl, hbp, hcp]
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩,
    Q.a_pos, hb₁, hb₂, hc, hboundary, Q.disc⟩

/-- Exactly the canonical triples of discriminant `-D` occur in the finite computation. -/
theorem mem_cmCanonicalReducedTriples {D : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ cmCanonicalReducedTriples D ↔ IsCMReducedFormTriple D t := by
  constructor
  · exact isCMReducedFormTriple_of_mem
  · rcases t with ⟨a, b, c⟩
    rintro ⟨ha, hb₁, hb₂, hc, hboundary, hdisc⟩
    exact cmForm_triple_mem (Q := ⟨a, b, c, ha, hdisc⟩) ⟨⟨hb₁, hb₂, hc⟩, hboundary⟩

/-- Recover the canonical reduced form from a triple in the computation. -/
def cmCanonicalReducedTripleToForm {D : ℕ} (t : cmCanonicalReducedTriples D) : PositiveCMForm D :=
  ⟨t.val.1, t.val.2.1, t.val.2.2,
    (isCMReducedFormTriple_of_mem t.property).1,
    (isCMReducedFormTriple_of_mem t.property).2.2.2.2.2⟩

theorem cmCanonicalReducedTripleToForm_isCanonical {D : ℕ} (t : cmCanonicalReducedTriples D) :
    (cmCanonicalReducedTripleToForm t).IsCanonicalReduced := by
  have ht := isCMReducedFormTriple_of_mem t.property
  exact ⟨⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩, ht.2.2.2.2.1⟩

/-- The computed triples parameterize the ideal classes of the maximal order exactly once. -/
noncomputable def cmCanonicalReducedTriplesClassEquiv {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    ↥(cmCanonicalReducedTriples D) ≃ ClassGroup (𝓞 (CMField D)) := by
  let f (t : cmCanonicalReducedTriples D) := (cmCanonicalReducedTripleToForm t).idealClass hd hD hsq
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro t u h
    have htu := PositiveCMForm.eq_of_isCanonicalReduced_of_idealClass_eq hd hD hsq
      (cmCanonicalReducedTripleToForm_isCanonical t)
      (cmCanonicalReducedTripleToForm_isCanonical u) h
    exact Subtype.ext (congrArg (fun Q : PositiveCMForm D ↦ (Q.a, Q.b, Q.c)) htu)
  · intro A
    obtain ⟨⟨Q, hQ⟩, hA⟩ :=
      surjective_canonicalReducedPositiveCMForm_idealClass D hd hD hsq A
    exact ⟨⟨(Q.a, Q.b, Q.c), cmForm_triple_mem hQ⟩, hA⟩

/-- The number of computed canonical triples is the actual ideal class number. -/
theorem card_cmCanonicalReducedTriples {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmCanonicalReducedTriples D).card = cmClassNumber D := by
  simpa only [Fintype.card_coe, cmClassNumber, NumberField.classNumber] using
    Fintype.card_congr (cmCanonicalReducedTriplesClassEquiv hd hD hsq)

/-- The executable list has exactly one entry for each ideal class. -/
theorem length_cmCanonicalReducedTripleList {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmCanonicalReducedTripleList D).length = cmClassNumber D := by
  rw [← List.toFinset_card_of_nodup (nodup_cmCanonicalReducedTripleList D),
    toFinset_cmCanonicalReducedTripleList, card_cmCanonicalReducedTriples hd hD hsq]

/-- The classical CM product, reindexed by the finite integral enumeration. -/
theorem map_cmHilbertClassPolynomialInt_eq_reducedTriples_prod {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    (cmHilbertClassPolynomialInt D hD hsq).map (Int.castRingHom ℂ) =
      ∏ t : cmCanonicalReducedTriples D,
        let z := (cmCanonicalReducedTripleToForm t).point hd
        X - C (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z) := by
  rw [map_cmHilbertClassPolynomialInt, cmClassPolynomial]
  symm
  apply Fintype.prod_equiv (cmCanonicalReducedTriplesClassEquiv hd hD hsq)
  intro t
  dsimp only
  rw [show cmCanonicalReducedTriplesClassEquiv hd hD hsq t =
    (cmCanonicalReducedTripleToForm t).idealClass hd hD hsq from rfl,
    PositiveCMForm.cmClassJ_idealClass]

end NewmanParity
