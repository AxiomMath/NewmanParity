import NewmanParity.CMFrobenius
import NewmanParity.CMHorizontalOrientation
import NewmanParity.CMClassNumberExamples
import NewmanParity.CMReducedClassPolynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.ReduceModChar

/-!
# Binary reductions of the actual sample Hilbert class polynomials

Both horizontal directions above three are available. In the samples, one
of them realizes a specified power of Frobenius, because the order generator
relates the ideals over two and three. The resulting elementary polynomial
equations, together with the class count, determine the actual reduction.
-/

open NumberField Polynomial

namespace NewmanParity

private abbrev K := AlgebraicClosure ComplexTwoResidue
private noncomputable abbrev ι : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

section Roots

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "j" => fun A : Cl ↦ algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A)
local notation "p₂" => cmSplitPrimeClass hD hsq 2 (by decide) 0
local notation "p₃" => cmSplitPrimeClass hD hsq 3 (by decide) 0

private theorem cmSplitPrimeClass_pow_classNumber (p : Cl) : p ^ cmClassNumber D = 1 :=
  pow_card_eq_one

private theorem inv_horizontal_substitution {t : K} (ht : t ≠ 0) :
    (t⁻¹ + 1) ^ 4 / t⁻¹ = (t + 1) ^ 4 / t ^ 3 := by
  field_simp
  rw [add_comm (1 : K)]

include hd in
private theorem exists_horizontal_source_target (A : Cl) (B : Cl)
    (hB : B = A * p₃ ∨ B = A / p₃) :
    ∃ t : K, t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = j A ∧ (t + 1) ^ 4 / t = j B := by
  have hp := cmSplitPrimeClass_zero_eq_inv_one hD hsq 3 (by decide) (Or.inr rfl)
  have hpair (L : Cl) := cmHorizontalResidue_source_target hd hD hsq L
  rcases hB with rfl | rfl
  · refine ⟨cmHorizontalResidue hd hD hsq A, ?_⟩
    obtain ⟨h0, h₁, h₂⟩ := hpair A
    refine ⟨h0, h₁, ?_⟩
    exact h₂.trans (congrArg j (show A / cmSplitPrimeClass hD hsq 3 (by decide) 1 = A * p₃ by
      rw [div_eq_mul_inv, ← hp]))
  · obtain ⟨h0, h₁, h₂⟩ := hpair (A / p₃)
    refine ⟨(cmHorizontalResidue hd hD hsq (A / p₃))⁻¹, inv_ne_zero h0, ?_, ?_⟩
    · rw [← inv_horizontal_substitution (inv_ne_zero h0), inv_inv]
      refine h₂.trans (congrArg j ?_)
      change (A / p₃) / cmSplitPrimeClass hD hsq 3 (by decide) 1 = A
      rw [div_eq_mul_inv (A / p₃), ← hp, div_mul_cancel]
    · rw [inv_horizontal_substitution h0]
      exact h₁

include hd in
private theorem exists_horizontal_frobenius_target (A : Cl) (n : ℕ)
    (h : p₃ = p₂ ^ n ∨ p₃ = (p₂ ^ n)⁻¹) :
    ∃ t : K, t ≠ 0 ∧ (t + 1) ^ 4 / t ^ 3 = j A ∧ (t + 1) ^ 4 / t = (j A) ^ (2 ^ n) := by
  rcases cmClassJResidue_frobenius_power hd hD hsq A with hmul | hdiv
  · have hB : A * p₂ ^ n = A * p₃ ∨ A * p₂ ^ n = A / p₃ := by
      rcases h with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, div_inv_eq_mul])
    obtain ⟨t, h0, h₁, h₂⟩ := exists_horizontal_source_target hd hD hsq A _ hB
    refine ⟨t, h0, h₁, h₂.trans ?_⟩
    simpa only [map_pow] using congrArg (algebraMap ComplexTwoResidue K) (hmul n)
  · have hB : A / p₂ ^ n = A * p₃ ∨ A / p₂ ^ n = A / p₃ := by
      rcases h with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, div_eq_mul_inv])
    obtain ⟨t, h0, h₁, h₂⟩ := exists_horizontal_source_target hd hD hsq A _ hB
    refine ⟨t, h0, h₁, h₂.trans ?_⟩
    simpa only [map_pow] using congrArg (algebraMap ComplexTwoResidue K) (hdiv n)

private theorem horizontal_frobenius_elimination {x t : K} (hx : x ≠ 0) (ht : t ≠ 0)
    {m : ℕ} (h₁ : (t + 1) ^ 4 / t ^ 3 = x) (h₂ : (t + 1) ^ 4 / t = x ^ (m + 1)) :
    x ^ (3 * m + 2) - x ^ (4 * m) - 1 = 0 := by
  have h₁' := (div_eq_iff (pow_ne_zero 3 ht)).mp h₁
  have ht₂ : t ^ 2 = x ^ m := by
    apply mul_left_cancel₀ hx
    rw [← pow_succ', ← h₂, h₁']
    field_simp
  have hsq (u : K) : (u + 1) ^ 2 = u ^ 2 + 1 := by
    simpa only [frobenius_def, map_one] using map_add (frobenius K 2) u 1
  have hfour (u : K) : (u + 1) ^ 4 = u ^ 4 + 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq, hsq, ← pow_mul]
  have he : x ^ 2 * (t ^ 2) ^ 3 = (t ^ 2) ^ 4 + 1 := calc
    _ = (x * t ^ 3) ^ 2 := by ring
    _ = ((t + 1) ^ 4) ^ 2 := congrArg (· ^ (2 : ℕ)) h₁'.symm
    _ = ((t + 1) ^ 2) ^ 4 := by ring
    _ = _ := by rw [hsq, hfour]
  rw [ht₂, ← pow_mul, ← pow_mul, ← pow_add, mul_comm m 3, mul_comm m 4,
    add_comm 2] at he
  rw [he, add_sub_cancel_left, sub_self]

include hd in
private theorem cmClassJResidue_elimination (A : Cl) (n : ℕ)
    (h : p₃ = p₂ ^ n ∨ p₃ = (p₂ ^ n)⁻¹) :
    let m := 2 ^ n - 1
    (j A) ^ (3 * m + 2) - (j A) ^ (4 * m) - 1 = 0 := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_horizontal_frobenius_target hd hD hsq A n h
  have hx : j A ≠ 0 := (_root_.map_ne_zero _).mpr (cmClassJResidue_ne_zero hd hD hsq A)
  have hh : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))
  exact horizontal_frobenius_elimination hx ht h₁ (hh.symm ▸ h₂)

include hd in
private theorem cmClassJResidue_frobenius_classNumber (A : Cl) :
    (j A) ^ (2 ^ cmClassNumber D) = j A := by
  have hp := cmSplitPrimeClass_pow_classNumber (D := D) p₂
  rcases cmClassJResidue_frobenius_power hd hD hsq A with hmul | hdiv
  · have hf := hmul (cmClassNumber D)
    rw [hp, mul_one] at hf
    simpa only [map_pow] using congrArg (algebraMap ComplexTwoResidue K) hf.symm
  · have hf := hdiv (cmClassNumber D)
    rw [hp, div_one] at hf
    simpa only [map_pow] using congrArg (algebraMap ComplexTwoResidue K) hf.symm

include hd in
private theorem cmClassJResidue_pow_four_ne (A : Cl) : (j A) ^ 4 ≠ j A := by
  intro he
  have he' : (cmClassJResidue hD hsq A) ^ 4 = cmClassJResidue hD hsq A :=
    (algebraMap ComplexTwoResidue K).injective (by simpa only [map_pow] using he)
  have hne := cmSplitPrimeClass_zero_sq_ne_one hD hsq 2 (by decide) (Or.inl rfl)
  rcases cmClassJResidue_frobenius_power hd hD hsq A with hmul | hdiv
  · have h := hmul 2
    change cmClassJResidue hD hsq (A * p₂ ^ 2) = (cmClassJResidue hD hsq A) ^ 4 at h
    rw [he'] at h
    exact hne (mul_left_cancel ((cmClassJResidue_injective hd hD hsq h).trans (mul_one A).symm))
  · have h := hdiv 2
    change cmClassJResidue hD hsq (A / p₂ ^ 2) = (cmClassJResidue hD hsq A) ^ 4 at h
    rw [he'] at h
    have hh := cmClassJResidue_injective hd hD hsq h
    rw [div_eq_mul_inv] at hh
    exact hne (inv_eq_one.mp (mul_left_cancel (hh.trans (mul_one A).symm)))

include hd in
private theorem cmHilbertClassPolynomialModTwo_eq_of_eval₂ (P : (ZMod 2)[X])
    (hP : P.Monic) (hdeg : P.natDegree ≤ cmClassNumber D)
    (hroots : ∀ A : Cl, P.eval₂ ι (j A) = 0) : cmHilbertClassPolynomialModTwo D hD hsq = P := by
  let H := cmHilbertClassPolynomialModTwo D hD hsq
  have hHm : H.Monic := monic_cmHilbertClassPolynomialModTwo D hD hsq
  have hprod : H.map ι = ∏ A : Cl, (X - C (j A)) := by
    rw [map_cmHilbertClassPolynomialModTwo_eq_prod hD hsq complexTwoAlgClosedResidueMap]
    rfl
  have hHd : H.natDegree = cmClassNumber D := by
    rw [← natDegree_map ι, hprod,
      natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rfl
  apply (eq_of_monic_of_dvd_of_natDegree_le hHm hP _ (hHd.symm ▸ hdeg)).symm
  apply (map_dvd_map' ι).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (hHm.map ι).ne_zero
  apply (Multiset.le_iff_subset (nodup_roots ((Polynomial.separable_map ι).mpr
    (separable_cmHilbertClassPolynomialModTwo hd hD hsq)))).mpr
  intro x hx
  rw [mem_roots (hHm.map ι).ne_zero, IsRoot.def] at hx
  change (H.map ι).eval x = 0 at hx
  rw [hprod, eval_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨A, _, hA⟩ := hx
  have hs : x = j A := by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hA
  rw [mem_roots (hP.map ι).ne_zero, IsRoot.def, eval_map, hs]
  exact hroots A

end Roots


local notation "X₂" => (X : (ZMod 2)[X])

private noncomputable def eliminationPolynomial (n : ℕ) : (ZMod 2)[X] :=
  let m := 2 ^ n - 1
  X₂ ^ (3 * m + 2) - X₂ ^ (4 * m) - 1

private noncomputable def frobeniusPolynomial (h : ℕ) : (ZMod 2)[X] := X₂ ^ (2 ^ h) - X₂

local macro "ring_mod_two" : tactic => `(tactic| (ring_nf <;> reduce_mod_char <;> ring))

private theorem eval₂_eq_zero_of_certificate {F Q P : (ZMod 2)[X]} {x : K}
    (hF : F.eval₂ ι x = 0) (hQ : Q.eval₂ ι x = 0)
    (hP : ∃ U W : (ZMod 2)[X], P = U * F + W * Q) : P.eval₂ ι x = 0 := by
  obtain ⟨U, W, rfl⟩ := hP
  rw [eval₂_add, eval₂_mul, eval₂_mul, hF, hQ, mul_zero, mul_zero, add_zero]

private noncomputable def sampleC23 : (ZMod 2)[X] := X₂ ^ 3 + X₂ + 1

private theorem certificate_23 : ∃ U W : (ZMod 2)[X],
    sampleC23 = U * eliminationPolynomial 1 + W * frobeniusPolynomial 3 := by
  refine ⟨X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1,
    X₂, ?_⟩
  norm_num [sampleC23, eliminationPolynomial, frobeniusPolynomial]
  ring_mod_two

private noncomputable def sampleC47 : (ZMod 2)[X] := X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1

private theorem certificate_47 : ∃ U W : (ZMod 2)[X],
    sampleC47 = U * eliminationPolynomial 2 + W * frobeniusPolynomial 5 := by
  refine ⟨X₂ ^ 24 + X₂ ^ 22 + X₂ ^ 12 + X₂ ^ 11 + 1,
    X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂, ?_⟩
  norm_num [sampleC47, eliminationPolynomial, frobeniusPolynomial]
  ring_mod_two

private noncomputable def sampleC71 : (ZMod 2)[X] := X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1

set_option maxHeartbeats 1000000 in
-- Normalize the explicit Bézout certificate with its many monomials.
private theorem certificate_71 : ∃ U W : (ZMod 2)[X],
    sampleC71 = U * eliminationPolynomial 3 + W * frobeniusPolynomial 7 := by
  refine ⟨X₂ ^ 119 + X₂ ^ 118 + X₂ ^ 115 + X₂ ^ 113 + X₂ ^ 111 + X₂ ^ 108 + X₂ ^ 107 + X₂ ^ 91 +
    X₂ ^ 90 + X₂ ^ 87 + X₂ ^ 86 + X₂ ^ 83 + X₂ ^ 82 + X₂ ^ 81 + X₂ ^ 80 + X₂ ^ 79 + X₂ ^ 78 +
    X₂ ^ 77 + X₂ ^ 76 + X₂ ^ 75 + X₂ ^ 74 + X₂ ^ 73 + X₂ ^ 72 + X₂ ^ 71 + X₂ ^ 70 + X₂ ^ 69 +
    X₂ ^ 68 + X₂ ^ 67 + X₂ ^ 66 + X₂ ^ 65 + X₂ ^ 64 + X₂ ^ 61 + X₂ ^ 60 + X₂ ^ 58 + X₂ ^ 56 +
    X₂ ^ 54 + X₂ ^ 52 + X₂ ^ 50 + X₂ ^ 48 + X₂ ^ 46 + X₂ ^ 44 + X₂ ^ 42 + X₂ ^ 40 + X₂ ^ 38 +
    X₂ ^ 36 + X₂ ^ 35 + X₂ ^ 32 + X₂ ^ 31 + X₂ ^ 28 + X₂ ^ 27 + X₂ ^ 24 + X₂ ^ 23 + X₂ ^ 20 +
    X₂ ^ 19 + X₂ ^ 16 + X₂ ^ 15 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 8 + X₂ ^ 6 + X₂ ^ 4 + X₂ + 1,
    X₂ ^ 19 + X₂ ^ 18 + X₂ ^ 15 + X₂ ^ 14 + X₂ ^ 11 + X₂ ^ 10 + X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 +
    X₂ ^ 2, ?_⟩
  norm_num [sampleC71, eliminationPolynomial, frobeniusPolynomial]
  ring_mod_two

private noncomputable def sampleC95 : (ZMod 2)[X] :=
  X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1

set_option maxHeartbeats 1000000 in
-- Normalize the explicit Bézout certificate with its many monomials.
private theorem certificate_95 : ∃ U W : (ZMod 2)[X],
    sampleC95 * (X₂ ^ 2 + X₂ + 1) = U * eliminationPolynomial 3 + W * frobeniusPolynomial 8 := by
  refine ⟨X₂ ^ 245 + X₂ ^ 244 + X₂ ^ 242 + X₂ ^ 241 + X₂ ^ 237 + X₂ ^ 236 + X₂ ^ 234 + X₂ ^ 229 +
    X₂ ^ 224 + X₂ ^ 219 + X₂ ^ 217 + X₂ ^ 216 + X₂ ^ 213 + X₂ ^ 212 + X₂ ^ 211 + X₂ ^ 209 +
    X₂ ^ 207 + X₂ ^ 204 + X₂ ^ 202 + X₂ ^ 201 + X₂ ^ 199 + X₂ ^ 197 + X₂ ^ 194 + X₂ ^ 192 +
    X₂ ^ 191 + X₂ ^ 188 + X₂ ^ 187 + X₂ ^ 186 + X₂ ^ 185 + X₂ ^ 184 + X₂ ^ 182 + X₂ ^ 180 +
    X₂ ^ 177 + X₂ ^ 176 + X₂ ^ 175 + X₂ ^ 174 + X₂ ^ 173 + X₂ ^ 172 + X₂ ^ 170 + X₂ ^ 168 +
    X₂ ^ 167 + X₂ ^ 166 + X₂ ^ 165 + X₂ ^ 164 + X₂ ^ 162 + X₂ ^ 161 + X₂ ^ 158 + X₂ ^ 154 +
    X₂ ^ 153 + X₂ ^ 152 + X₂ ^ 146 + X₂ ^ 145 + X₂ ^ 144 + X₂ ^ 142 + X₂ ^ 141 + X₂ ^ 138 +
    X₂ ^ 134 + X₂ ^ 130 + X₂ ^ 129 + X₂ ^ 126 + X₂ ^ 121 + X₂ ^ 118 + X₂ ^ 117 + X₂ ^ 114 +
    X₂ ^ 112 + X₂ ^ 110 + X₂ ^ 109 + X₂ ^ 107 + X₂ ^ 106 + X₂ ^ 105 + X₂ ^ 104 + X₂ ^ 100 +
    X₂ ^ 99 + X₂ ^ 98 + X₂ ^ 95 + X₂ ^ 94 + X₂ ^ 86 + X₂ ^ 84 + X₂ ^ 82 + X₂ ^ 78 + X₂ ^ 76 +
    X₂ ^ 73 + X₂ ^ 72 + X₂ ^ 70 + X₂ ^ 68 + X₂ ^ 66 + X₂ ^ 65 + X₂ ^ 63 + X₂ ^ 61 + X₂ ^ 60 +
    X₂ ^ 55 + X₂ ^ 54 + X₂ ^ 49 + X₂ ^ 48 + X₂ ^ 45 + X₂ ^ 43 + X₂ ^ 42 + X₂ ^ 35 + X₂ ^ 33 +
    X₂ ^ 32 + X₂ ^ 30 + X₂ ^ 28 + X₂ ^ 26 + X₂ ^ 25 + X₂ ^ 23 + X₂ ^ 18 + X₂ ^ 17 + X₂ ^ 15 +
    X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 10 + X₂ ^ 9 + X₂ ^ 8 + X₂ ^ 3 + X₂ ^ 2 + 1,
    X₂ ^ 17 + X₂ ^ 16 + X₂ ^ 14 + X₂ ^ 13 + X₂ ^ 12 + X₂ ^ 11 + X₂ ^ 6 + X₂ ^ 4 + X₂ ^ 3, ?_⟩
  norm_num [sampleC95, eliminationPolynomial, frobeniusPolynomial]
  ring_mod_two

section Examples

variable {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D)
local notation "Cl" => ClassGroup (𝓞 (CMField D))
local notation "j" => fun A : Cl ↦ algebraMap ComplexTwoResidue K (cmClassJResidue hD hsq A)
local notation "p₂" => cmSplitPrimeClass hD hsq 2 (by decide) 0
local notation "p₃" => cmSplitPrimeClass hD hsq 3 (by decide) 0

private theorem p₃_eq_inv_p₂_pow (k : ℕ) (h : cmShift D = 2 ^ k * 3) : p₃ = (p₂ ^ k)⁻¹ := by
  have he := cmSplitPrimeClass_pow_mul_pow_eq_one hD hsq (a := k) (b := 1)
    (by simpa only [pow_one] using h)
  apply mul_eq_one_iff_eq_inv.mp
  simpa only [pow_one, mul_comm] using he

private theorem p₃_eq_p₂_cube_of_classNumber_seven (hh : cmClassNumber D = 7)
    (h : cmShift D = 2 ^ 1 * 3 ^ 2) : p₃ = p₂ ^ 3 := by
  have hm := cmSplitPrimeClass_pow_mul_pow_eq_one hD hsq h
  have h₂ : p₂ ^ 7 = 1 := hh ▸ cmSplitPrimeClass_pow_classNumber (D := D) p₂
  have h₃ : p₃ ^ 7 = 1 := hh ▸ cmSplitPrimeClass_pow_classNumber (D := D) p₃
  have ht : p₃ ^ 2 = p₂⁻¹ := mul_eq_one_iff_eq_inv.mp (by simpa only [pow_one, mul_comm] using hm)
  have hu : (p₂ ^ 4)⁻¹ = p₂ ^ 3 := by
    apply (mul_eq_one_iff_eq_inv.mp (show p₂ ^ 3 * p₂ ^ 4 = 1 by
      rw [← pow_add]; exact h₂)).symm
  calc
    p₃ = (p₃ ^ 2) ^ 4 := by
      rw [← pow_mul, show (2 * 4 : ℕ) = 7 + 1 by decide, pow_add, h₃, one_mul, pow_one]
    _ = (p₂ ^ 4)⁻¹ := by rw [ht, inv_pow]
    _ = p₂ ^ 3 := hu

include hd in
private theorem eval₂_eq_zero_for_cm_of_certificate {P : (ZMod 2)[X]} {k h : ℕ}
    (hh : cmClassNumber D = h) (hp : p₃ = p₂ ^ k ∨ p₃ = (p₂ ^ k)⁻¹)
    (hc : ∃ U W : (ZMod 2)[X], P = U * eliminationPolynomial k + W * frobeniusPolynomial h)
    (A : Cl) : P.eval₂ ι (j A) = 0 := by
  apply eval₂_eq_zero_of_certificate _ _ hc
  · simpa only [eliminationPolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      using cmClassJResidue_elimination hd hD hsq A k hp
  · rw [frobeniusPolynomial, eval₂_sub, eval₂_pow, eval₂_X, sub_eq_zero, ← hh]
    exact cmClassJResidue_frobenius_classNumber hd hD hsq A

private theorem monic_of_coeff_natDegree_eq_one {P : (ZMod 2)[X]} {h : ℕ}
    (hd : P.natDegree = h) (hc : P.coeff h = 1) : P.Monic := by
  rwa [Monic, leadingCoeff, hd]

private theorem squarefree_95 : Squarefree 95 :=
  Nat.squarefree_mul_iff.mpr ⟨(by decide : Nat.Coprime 5 19),
    (show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 19 by norm_num).squarefree⟩

/-- The reduction of the actual classical Hilbert class polynomial for `D = 23`. -/
theorem cmHilbertClassPolynomialModTwo_23 :
    cmHilbertClassPolynomialModTwo 23 (by decide) (show Nat.Prime 23 by norm_num).squarefree =
      X₂ ^ 3 + X₂ + 1 := by
  change _ = sampleC23
  have hdeg : sampleC23.natDegree = 3 := by
    unfold sampleC23
    compute_degree
    norm_num
  apply cmHilbertClassPolynomialModTwo_eq_of_eval₂ (by decide) _ _ sampleC23
    (monic_of_coeff_natDegree_eq_one hdeg (by
      norm_num [sampleC23, coeff_X_pow, coeff_X, coeff_one]))
    (by rw [hdeg, cmClassNumber_23])
  exact eval₂_eq_zero_for_cm_of_certificate (by decide) _ _ cmClassNumber_23
    (Or.inr (p₃_eq_inv_p₂_pow _ _ 1 (by decide))) certificate_23

/-- The reduction of the actual classical Hilbert class polynomial for `D = 47`. -/
theorem cmHilbertClassPolynomialModTwo_47 :
    cmHilbertClassPolynomialModTwo 47 (by decide) (show Nat.Prime 47 by norm_num).squarefree =
      X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + 1 := by
  change _ = sampleC47
  have hdeg : sampleC47.natDegree = 5 := by
    unfold sampleC47
    compute_degree
    all_goals norm_num
  apply cmHilbertClassPolynomialModTwo_eq_of_eval₂ (by decide) _ _ sampleC47
    (monic_of_coeff_natDegree_eq_one hdeg (by
      norm_num [sampleC47, coeff_X_pow, coeff_X, coeff_one]))
    (by rw [hdeg, cmClassNumber_47])
  exact eval₂_eq_zero_for_cm_of_certificate (by decide) _ _ cmClassNumber_47
    (Or.inr (p₃_eq_inv_p₂_pow _ _ 2 (by decide))) certificate_47

/-- The reduction of the actual classical Hilbert class polynomial for `D = 71`. -/
theorem cmHilbertClassPolynomialModTwo_71 :
    cmHilbertClassPolynomialModTwo 71 (by decide) (show Nat.Prime 71 by norm_num).squarefree =
      X₂ ^ 7 + X₂ ^ 6 + X₂ ^ 3 + X₂ + 1 := by
  change _ = sampleC71
  have hdeg : sampleC71.natDegree = 7 := by
    unfold sampleC71
    compute_degree
    all_goals norm_num
  apply cmHilbertClassPolynomialModTwo_eq_of_eval₂ (by decide) _ _ sampleC71
    (monic_of_coeff_natDegree_eq_one hdeg (by
      norm_num [sampleC71, coeff_X_pow, coeff_X, coeff_one]))
    (by rw [hdeg, cmClassNumber_71])
  exact eval₂_eq_zero_for_cm_of_certificate (by decide) _ _ cmClassNumber_71
    (Or.inl (p₃_eq_p₂_cube_of_classNumber_seven _ _ cmClassNumber_71 (by decide))) certificate_71

/-- The reduction of the actual classical Hilbert class polynomial for `D = 95`. -/
theorem cmHilbertClassPolynomialModTwo_95 :
    cmHilbertClassPolynomialModTwo 95 (by decide) squarefree_95 =
      X₂ ^ 8 + X₂ ^ 5 + X₂ ^ 4 + X₂ ^ 3 + X₂ ^ 2 + X₂ + 1 := by
  change _ = sampleC95
  have hdeg : sampleC95.natDegree = 8 := by
    unfold sampleC95
    compute_degree
    all_goals norm_num
  apply cmHilbertClassPolynomialModTwo_eq_of_eval₂ (by decide) _ _ sampleC95
    (monic_of_coeff_natDegree_eq_one hdeg (by
      norm_num [sampleC95, coeff_X_pow, coeff_X, coeff_one]))
    (by rw [hdeg, cmClassNumber_95])
  intro A
  let x := algebraMap ComplexTwoResidue K (cmClassJResidue (by decide) squarefree_95 A)
  have hh := eval₂_eq_zero_for_cm_of_certificate (by decide) (by decide) squarefree_95
    cmClassNumber_95 (Or.inr (p₃_eq_inv_p₂_pow _ _ 3 (by decide))) certificate_95 A
  rw [eval₂_mul] at hh
  refine (mul_eq_zero.mp hh).resolve_right fun h ↦ ?_
  have h₀ : x ^ 2 + x + 1 = 0 := by
    simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h
  apply cmClassJResidue_pow_four_ne (D := 95) (by decide) (by decide) squarefree_95 A
  apply sub_eq_zero.mp
  rw [show x ^ 4 - x = (x ^ 2 + x + 1) * (x ^ 2 - x) by ring, h₀, zero_mul]

end Examples

end NewmanParity
