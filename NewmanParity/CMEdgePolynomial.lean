import NewmanParity.CMHorizontalOrientation
import NewmanParity.CMReducedClassPolynomial
import NewmanParity.PolynomialPullback

/-!
# The reciprocal gcd consists exactly of the two horizontal directions

The ordinary residues are nonzero and distinguish ideal classes. The
source and target equations for a common root lift to both actual CM
invariants, so the only roots are the chosen eta residues and their
reciprocals. Separability then identifies the full monic gcd.
-/

open NumberField Polynomial

namespace NewmanParity

private abbrev K := AlgebraicClosure ComplexTwoResidue
private noncomputable abbrev ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

section Split

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "H" => cmHilbertClassPolynomialModTwo D hD hsq
local notation "G" => edgePolynomial H
local notation "t" => cmHorizontalResidue hd hD hsq

private theorem H_eval₂_eq_zero_iff (x : K) :
    (H).eval₂ ι x = 0 ↔
      ∃ A : Cl, x = algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A) := by
  rw [← eval_map, map_cmHilbertClassPolynomialModTwo_eq_prod hD hsq
    complexTwoAlgClosedResidueMap, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, eval_sub, eval_X, eval_C, true_and, sub_eq_zero]
  rfl

private theorem inv_substitution {x : K} (hx : x ≠ 0) :
    (x⁻¹ + 1) ^ 4 / x⁻¹ = (x + 1) ^ 4 / x ^ 3 := by
  field_simp
  rw [add_comm (1 : K)]

private noncomputable def directedResidue (i : Cl ⊕ Cl) : K := i.elim t (fun A ↦ (t A)⁻¹)

private theorem directedResidue_injective : Function.Injective (directedResidue hd hD hsq) := by
  intro a b he
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (cmHorizontalResidue_injective hd hD hsq he)
  · exact (cmHorizontalResidue_ne_inv hd hD hsq a b he).elim
  · exact (cmHorizontalResidue_ne_inv hd hD hsq b a he.symm).elim
  · exact congrArg Sum.inr (cmHorizontalResidue_injective hd hD hsq (inv_injective he))

private theorem eval₂_G_eq_zero_iff (x : K) :
    (G).eval₂ ι x = 0 ↔ ∃ i : Cl ⊕ Cl, x = directedResidue hd hD hsq i := by
  have hH := monic_cmHilbertClassPolynomialModTwo D hD hsq
  by_cases hx : x = 0
  · subst x
    rw [← map_zero ι, eval₂_at_apply, eval_zero_edgePolynomial hH, map_one, map_zero]
    refine iff_of_false one_ne_zero ?_
    rintro ⟨i, hi⟩
    rcases i with A | A
    · exact (cmHorizontalResidue_pair hd hD hsq A).1 hi.symm
    · exact inv_ne_zero (cmHorizontalResidue_pair hd hD hsq A).1 hi.symm
  rw [eval₂_edgePolynomial_eq_zero_iff_of_ne_zero ι hx hH,
    H_eval₂_eq_zero_iff hD hsq, H_eval₂_eq_zero_iff hD hsq]
  constructor
  · rintro ⟨⟨B, hb⟩, ⟨A, ha⟩⟩
    obtain ⟨L, hL | hL⟩ := exists_cmHorizontalResidue_of_pair hd hD hsq A B hx ha hb
    · exact ⟨Sum.inl L, hL⟩
    · exact ⟨Sum.inr L, hL⟩
  · rintro ⟨i, rfl⟩
    rcases i with A | A
    · exact (cmHorizontalResidue_pair hd hD hsq A).2.imp_right (fun h ↦ ⟨A, h⟩)
    · change (∃ B : Cl, ((t A)⁻¹ + 1) ^ 4 / (t A)⁻¹ =
        algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq B)) ∧
        (∃ B : Cl, ((t A)⁻¹ + 1) ^ 4 / ((t A)⁻¹) ^ 3 =
        algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq B))
      obtain ⟨ht, hT, hS⟩ := cmHorizontalResidue_pair hd hD hsq A
      rw [inv_substitution ht, ← inv_substitution (inv_ne_zero ht), inv_inv]
      exact ⟨⟨A, hS⟩, hT⟩

/-- The actual reciprocal gcd over the reduced classical Hilbert class
polynomial has the full split product of the two oriented eta roots
for every ideal class. -/
theorem edgePolynomial_C_D_factorization :
    (G).map (ZMod.castHom (dvd_refl 2) (AlgebraicClosure ComplexTwoResidue)) =
      ∏ A : Cl, ((X - C (t A)) * (X - C ((t A)⁻¹))) := by
  classical
  let P := (G).map ι
  let Q : K[X] := ∏ i : Cl ⊕ Cl, (X - C (directedResidue hd hD hsq i))
  have hH := monic_cmHilbertClassPolynomialModTwo D hD hsq
  have hH0 : (H).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact coeff_zero_cmHilbertClassPolynomialModTwo_ne_zero hd hD hsq
  have hP : P.Monic := (monic_edgePolynomial hH).map ι
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hHsep := separable_cmHilbertClassPolynomialModTwo hd hD hsq
  have hPsep : P.Separable := (Polynomial.separable_map ι).mpr
    ((separable_clearedJPolynomial hH hHsep hH0).of_dvd
      (edgePolynomial_dvd_clearedJPolynomial H))
  have hQsep : Q.Separable :=
    separable_prod_X_sub_C_iff.mpr (directedResidue_injective hd hD hsq)
  have hroots : P.roots = Q.roots := by
    apply (Multiset.Nodup.ext (nodup_roots hPsep) (nodup_roots hQsep)).mpr
    intro x
    rw [mem_roots hP.ne_zero, mem_roots hQ.ne_zero, IsRoot.def, IsRoot.def]
    dsimp only [P, Q]
    rw [eval_map, eval₂_G_eq_zero_iff hd hD hsq, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, eval_sub, eval_X, eval_C, true_and, sub_eq_zero]
  have hPQ : P = Q :=
    ((IsAlgClosed.splits P).eq_prod_roots_of_monic hP).trans
      (hroots ▸ (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ).symm
  change P = _
  rw [hPQ]
  dsimp only [Q]
  rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rfl

end Split

end NewmanParity
