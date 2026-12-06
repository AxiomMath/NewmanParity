module

public import NewmanParity.LZCoefficientWindow
public import NewmanParity.LZJacobiNormalization
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The truncated polynomial for Zagier's index-six Jacobi expression

Here `q` is the ordinary power variable and `z`, `zi` correspond to the
Laurent variables `ζ`, `ζ⁻¹`. We compute the finite generator polynomial
modulo `q^5` at all indices in the positive discriminant window of
Lee–Zamorzaev §2. This calculation is a formal polynomial identity; it
does not identify analytic coefficients or singular-modulus traces.
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- The degree-four binomial truncation of `(1-x)⁻⁴`. -/
def jacobiFourthDenominator {R : Type*} [CommRing R] (x : R) : R :=
  1 + 4 * x + 10 * x ^ 2 + 20 * x ^ 3 + 35 * x ^ 4

/-- The factor of the product part of `φ̃₋₂,₁` for `x = q^m`. -/
def jacobiProductFactor4 {R : Type*} [CommRing R] (x z zi : R) : R :=
  (1 - x * z) ^ 2 * (1 - x * zi) ^ 2 * jacobiFourthDenominator x

/-- The product part of `φ̃₋₂,₁` through `q^4`. Factors starting at `q^5`
are omitted. -/
def jacobiProduct4 {R : Type*} [CommRing R] (q z zi : R) : R :=
  jacobiProductFactor4 q z zi * jacobiProductFactor4 (q ^ 2) z zi *
    jacobiProductFactor4 (q ^ 3) z zi * jacobiProductFactor4 (q ^ 4) z zi

/-- The positive-degree part of the scaled Weierstrass function through `q^4`:
`∑_{n,k≥1} k q^(n k) (ζ^k+ζ⁻ᵏ−2)`. -/
@[expose] def jacobiWeierstrassTail4 {R : Type*} [CommRing R] (q z zi : R) : R :=
  (q + q ^ 2 + q ^ 3 + q ^ 4) * (z + zi - 2) +
    (2 * q ^ 2 + 2 * q ^ 4) * (z ^ 2 + zi ^ 2 - 2) +
    3 * q ^ 3 * (z ^ 3 + zi ^ 3 - 2) + 4 * q ^ 4 * (z ^ 4 + zi ^ 4 - 2)

/-- The integral polynomial `3 φ^(6)` truncated in its generators through
`q^4`. This expression uses the divisor sums for `E₄`, `E₆`, and
`(5σ₃+7σ₅)/12`; it is not a modularity statement. -/
def zagierJacobiSixIntegral4 {R : Type*} [CommRing R] (q z zi : R) : R :=
  let p := jacobiProduct4 q z zi
  let a := (z + zi - 2) * p
  let v := p + a * jacobiWeierstrassTail4 q z zi
  let e := q + 9 * q ^ 2 + 28 * q ^ 3 + 73 * q ^ 4
  let f := q + 33 * q ^ 2 + 244 * q ^ 3 + 1057 * q ^ 4
  let h := q + 23 * q ^ 2 + 154 * q ^ 3 + 647 * q ^ 4
  zagierJacobiSixIntegral a v e f h

private theorem pow_ge_five_eq_zero {R : Type*} [CommRing R] {q : R} (hq : q ^ 5 = 0)
    {n : ℕ} (hn : 5 ≤ n) : q ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, hq, zero_mul]

private theorem add_pow_four_charTwo {R : Type*} [CommRing R] [CharP R 2] (x y : R) :
    (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide]
  exact add_pow_expChar_pow x y 2 2

private theorem jacobiProductFactor4_sq {R : Type*} [CommRing R] [CharP R 2] {x z zi : R}
    (hx : x ^ 5 = 0) : (jacobiProductFactor4 x z zi) ^ 2 = 1 + x ^ 4 * (z ^ 4 + zi ^ 4) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have he : jacobiFourthDenominator x = 1 + x ^ 4 := by
    unfold jacobiFourthDenominator
    linear_combination (2 * x + 5 * x ^ 2 + 10 * x ^ 3 + 17 * x ^ 4) * h2
  have h₁ : (1 - x * z) ^ 4 = 1 + x ^ 4 * z ^ 4 := by
    rw [sub_eq_add_neg, add_pow_four_charTwo, one_pow]
    ring
  have h₂ : (1 - x * zi) ^ 4 = 1 + x ^ 4 * zi ^ 4 := by
    rw [sub_eq_add_neg, add_pow_four_charTwo, one_pow]
    ring
  unfold jacobiProductFactor4
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  change (1 - x * z) ^ 4 * (1 - x * zi) ^ 4 * (jacobiFourthDenominator x) ^ 2 = _
  rw [h₁, h₂, he, add_pow_char _ _ 2, one_pow, ← pow_mul]
  rw [show x ^ (4 * 2) = 0 by exact pow_ge_five_eq_zero hx (by decide), add_zero, mul_one]
  linear_combination z ^ 4 * zi ^ 4 * x ^ 3 * hx

private theorem jacobiProduct4_sq {R : Type*} [CommRing R] [CharP R 2] {q z zi : R}
    (hq : q ^ 5 = 0) : (jacobiProduct4 q z zi) ^ 2 = 1 + q ^ 4 * (z ^ 4 + zi ^ 4) := by
  have h (m : ℕ) (hm : 2 ≤ m) : (jacobiProductFactor4 (q ^ m) z zi) ^ 2 = 1 := by
    rw [jacobiProductFactor4_sq (by rw [← pow_mul]; exact pow_ge_five_eq_zero hq (by omega)),
      ← pow_mul, pow_ge_five_eq_zero hq (by omega), zero_mul, add_zero]
  unfold jacobiProduct4
  rw [mul_pow, mul_pow, mul_pow, jacobiProductFactor4_sq hq, h 2 le_rfl, h 3 (by decide),
    h 4 (by decide), mul_one, mul_one, mul_one]

/-- Binary reduction of the truncated integral polynomial modulo `q^5`.
The separated factors permit a small, kernel-checked coefficient calculation. -/
theorem zagierJacobiSixIntegral4_charTwo {R : Type*} [CommRing R] [CharP R 2] {q z zi : R}
    (hq : q ^ 5 = 0) :
    zagierJacobiSixIntegral4 q z zi =
      (1 + q ^ 4 * (z ^ 4 + zi ^ 4)) *
        (z + zi + (z ^ 2 + zi ^ 2) *
          ((q + q ^ 2 + q ^ 3 + q ^ 4) * (z + zi) + q ^ 3 * (z ^ 3 + zi ^ 3))) *
        (1 + q * (z ^ 4 + zi ^ 4) + q ^ 4 * (z ^ 8 + zi ^ 8)) := by
  let α := z + zi
  let S := jacobiWeierstrassTail4 q z zi
  let p := jacobiProduct4 q z zi
  let a := (z + zi - 2) * p
  let v := p + a * S
  let e := q + 9 * q ^ 2 + 28 * q ^ 3 + 73 * q ^ 4
  let f := q + 33 * q ^ 2 + 244 * q ^ 3 + 1057 * q ^ 4
  let h := q + 23 * q ^ 2 + 154 * q ^ 3 + 647 * q ^ 4
  let T := (q + q ^ 2 + q ^ 3 + q ^ 4) * α + q ^ 3 * (z ^ 3 + zi ^ 3)
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have ha : a = α * p := by simp [a, α, h2]
  have hS : S = T := by
    dsimp [S, T, α, jacobiWeierstrassTail4]
    linear_combination (-(q + q ^ 2 + q ^ 3 + q ^ 4) +
      (q ^ 2 + q ^ 4) * (z ^ 2 + zi ^ 2 - 2) +
      q ^ 3 * (z ^ 3 + zi ^ 3 - 3) + 2 * q ^ 4 * (z ^ 4 + zi ^ 4 - 2)) * h2
  have hα2 : α ^ 2 = z ^ 2 + zi ^ 2 := add_pow_char _ _ 2
  have hα4 : α ^ 4 = z ^ 4 + zi ^ 4 := add_pow_four_charTwo _ _
  have hα8 : α ^ 8 = z ^ 8 + zi ^ 8 := by
    calc
      α ^ 8 = (α ^ 4) ^ 2 := by ring
      _ = _ := by rw [hα4, add_pow_char _ _ 2, ← pow_mul, ← pow_mul]
  have hp2 : p ^ 2 = 1 + q ^ 4 * α ^ 4 := by rw [hα4]; exact jacobiProduct4_sq hq
  have hp4 : p ^ 4 = 1 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp2, add_pow_char _ _ 2, one_pow,
      mul_pow, ← pow_mul, show q ^ (4 * 2) = 0 by exact pow_ge_five_eq_zero hq (by decide),
      zero_mul, add_zero]
  have ha4 : a ^ 4 = α ^ 4 := by rw [ha, mul_pow, hp4, mul_one]
  have hq4 : (q + q ^ 2 + q ^ 3 + q ^ 4) ^ 4 = q ^ 4 := by
    repeat rw [add_pow_four_charTwo]
    repeat rw [← pow_mul]
    rw [pow_ge_five_eq_zero hq (by decide : 5 ≤ 2 * 4),
      pow_ge_five_eq_zero hq (by decide : 5 ≤ 3 * 4),
      pow_ge_five_eq_zero hq (by decide : 5 ≤ 4 * 4)]
    simp
  have hT4 : S ^ 4 = q ^ 4 * α ^ 4 := by
    rw [hS]
    change (((q + q ^ 2 + q ^ 3 + q ^ 4) * α) + q ^ 3 * (z ^ 3 + zi ^ 3)) ^ 4 = _
    rw [add_pow_four_charTwo, mul_pow, mul_pow, hq4, ← pow_mul,
      pow_ge_five_eq_zero hq (by decide : 5 ≤ 3 * 4), zero_mul, add_zero]
  have hv4 : v ^ 4 = 1 + q ^ 4 * α ^ 8 := by
    change (p + a * S) ^ 4 = _
    rw [add_pow_four_charTwo, hp4, mul_pow, ha4, hT4]
    ring
  have he : e = q + q ^ 2 + q ^ 4 := by
    dsimp [e]
    linear_combination (4 * q ^ 2 + 14 * q ^ 3 + 36 * q ^ 4) * h2
  have hh : h = q + q ^ 2 + q ^ 4 := by
    dsimp [h]
    linear_combination (11 * q ^ 2 + 77 * q ^ 3 + 323 * q ^ 4) * h2
  have heh : e ^ 2 + h = q := by
    rw [he, hh, add_pow_char _ _ 2, add_pow_char _ _ 2, ← pow_mul, ← pow_mul,
      pow_ge_five_eq_zero hq (by decide : 5 ≤ 4 * 2), add_zero]
    linear_combination (q ^ 2 + q ^ 4) * h2
  change zagierJacobiSixIntegral a v e f h = _
  rw [zagierJacobiSixIntegral_charTwo, heh]
  calc
    _ = (a * v) * (v ^ 4 + q * a ^ 4) := by ring
    _ = _ := by
      rw [hv4, ha4, show v = p + a * S from rfl, ha, hS]
      rw [show (α * p) * (p + α * p * T) = p ^ 2 * (α + α ^ 2 * T) by ring, hp2,
        hα2, hα4, hα8]
      simp only [T, α]
      ring

/-- The `q^0` through `q^4` Eisenstein coefficients satisfy the denominator
relation used to write `3 φ^(6)` integrally. -/
theorem twelve_mul_zagierJacobiDivisor4 {R : Type*} [CommRing R] (q : R) :
    12 * (q + 23 * q ^ 2 + 154 * q ^ 3 + 647 * q ^ 4) =
      5 * (q + 9 * q ^ 2 + 28 * q ^ 3 + 73 * q ^ 4) +
        7 * (q + 33 * q ^ 2 + 244 * q ^ 3 + 1057 * q ^ 4) := by ring

/-- The exact identity clearing the powers of two from the denominator
of the truncated generator polynomial from Zagier §8. -/
theorem three_mul_zagierJacobiSixNumerator4 {R : Type*} [CommRing R] (q z zi : R) :
    let p := jacobiProduct4 q z zi
    let a := (z + zi - 2) * p
    let v := p + a * jacobiWeierstrassTail4 q z zi
    3 * zagierJacobiSixNumerator a (a + 12 * v)
      (1 + 240 * (q + 9 * q ^ 2 + 28 * q ^ 3 + 73 * q ^ 4))
      (1 - 504 * (q + 33 * q ^ 2 + 244 * q ^ 3 + 1057 * q ^ 4)) =
      12 ^ 5 * zagierJacobiSixIntegral4 q z zi := by
  exact three_mul_zagierJacobiSixNumerator _ _ _ _ _ (twelve_mul_zagierJacobiDivisor4 q)

/-- Ring homomorphisms commute with the truncated integral Laurent expression. -/
theorem map_zagierJacobiSixIntegral4 {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (q z zi : R) :
    g (zagierJacobiSixIntegral4 q z zi) = zagierJacobiSixIntegral4 (g q) (g z) (g zi) := by
  simp only [zagierJacobiSixIntegral4, jacobiProduct4, jacobiProductFactor4,
    jacobiFourthDenominator, jacobiWeierstrassTail4, map_zagierJacobiSixIntegral,
    map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- The algebra of polynomials in `q` and Laurent polynomials in `ζ`. -/
abbrev JacobiPolynomial (R : Type*) [Semiring R] := AddMonoidAlgebra R (ℕ × ℤ)

/-- The monomial `q^n ζ^r`. -/
@[expose] noncomputable def jacobiMonomial {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    JacobiPolynomial R :=
  AddMonoidAlgebra.single (n, r) 1

private theorem jacobiMonomial_mul {R : Type*} [Semiring R] (n m : ℕ) (r s : ℤ) :
    (jacobiMonomial n r : JacobiPolynomial R) * jacobiMonomial m s =
      jacobiMonomial (n + m) (r + s) := by
  simp only [jacobiMonomial, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk]

private theorem jacobiMonomial_pow {R : Type*} [Semiring R] (n k : ℕ) (r : ℤ) :
    (jacobiMonomial n r : JacobiPolynomial R) ^ k = jacobiMonomial (k * n) (k * r) := by
  simp [jacobiMonomial, AddMonoidAlgebra.single_pow, Prod.smul_mk]

private theorem jacobiMonomial_zero_eq_one {R : Type*} [Semiring R] :
    (jacobiMonomial 0 0 : JacobiPolynomial R) = 1 :=
  AddMonoidAlgebra.one_def.symm

private theorem jacobiMonomial_coeff {R : Type*} [Semiring R] (m n : ℕ) (r s : ℤ) :
    (jacobiMonomial m r : JacobiPolynomial R).coeff (n, s) =
      if m = n ∧ r = s then 1 else 0 := by
  simp [jacobiMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem jacobiCoeff_eq_of_sub_mem_span {R : Type*} [CommRing R]
    {x y : JacobiPolynomial R} (hxy : x - y ∈ Ideal.span {jacobiMonomial 5 0})
    {n : ℕ} (hn : n < 5) (r : ℤ) : x.coeff (n, r) = y.coeff (n, r) := by
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp hxy
  have h : (jacobiMonomial 5 0 * f).coeff (n, r) = 0 := by
    apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
    intro d hd
    have hd' := congrArg Prod.fst hd
    change 5 + d.1 = n at hd'
    omega
  rwa [← hf, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_eq_zero] at h

private theorem zagierJacobiSixIntegral4_coeff_eq_factored {n : ℕ} (hn : n < 5) (r : ℤ) :
    let q : JacobiPolynomial (ZMod 2) := jacobiMonomial 1 0
    let z : JacobiPolynomial (ZMod 2) := jacobiMonomial 0 1
    let zi : JacobiPolynomial (ZMod 2) := jacobiMonomial 0 (-1)
    (zagierJacobiSixIntegral4 q z zi).coeff (n, r) =
      ((1 + q ^ 4 * (z ^ 4 + zi ^ 4)) *
        (z + zi + (z ^ 2 + zi ^ 2) *
          ((q + q ^ 2 + q ^ 3 + q ^ 4) * (z + zi) + q ^ 3 * (z ^ 3 + zi ^ 3))) *
        (1 + q * (z ^ 4 + zi ^ 4) + q ^ 4 * (z ^ 8 + zi ^ 8))).coeff (n, r) := by
  dsimp only
  let A := JacobiPolynomial (ZMod 2)
  let I : Ideal A := Ideal.span {jacobiMonomial 5 0}
  let π := Ideal.Quotient.mk I
  have hI : I ≠ ⊤ := by
    intro ht
    have hm : (1 - 0 : A) ∈ I := by simp [ht]
    have h := jacobiCoeff_eq_of_sub_mem_span hm (n := 0) (by decide) 0
    rw [← jacobiMonomial_zero_eq_one, jacobiMonomial_coeff] at h
    simp at h
  let nonzero : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  let charTwo : CharP (A ⧸ I) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr <| by
      let ι : ZMod 2 →+* A := AddMonoidAlgebra.singleZeroRingHom
      rw [← map_natCast (π.comp ι), CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  have hq : (π (jacobiMonomial 1 0)) ^ 5 = 0 := by
    rw [← map_pow, jacobiMonomial_pow, show (5 : ℕ) * 1 = 5 by decide,
      show ((5 : ℕ) : ℤ) * 0 = 0 by decide]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply jacobiCoeff_eq_of_sub_mem_span ?_ hn
  apply Ideal.Quotient.eq.mp
  simpa only [map_zagierJacobiSixIntegral4, map_add, map_mul, map_pow, map_one] using
      (zagierJacobiSixIntegral4_charTwo (z := π (jacobiMonomial 0 1))
        (zi := π (jacobiMonomial 0 (-1))) hq)

/-- The representatives with `0 ≤ r ≤ 6` for admissible discriminants in the Sturm window.
Each triple is `(d,n,r)` with `24n-r²=d` and `0≤r≤6`. -/
def lzJacobiWindowPositions : Finset (ℕ × ℕ × ℤ) :=
  {(8, 1, 4), (12, 2, 6), (15, 1, 3), (20, 1, 2), (23, 1, 1), (23, 2, 5), (24, 1, 0),
    (32, 2, 4), (36, 3, 6), (39, 2, 3), (44, 2, 2), (47, 2, 1), (47, 3, 5), (48, 2, 0),
    (56, 3, 4), (60, 4, 6), (63, 3, 3)}

/-- The binary coefficient certificate for the truncated integral Laurent
polynomial. At the listed positions, the only odd coefficient
occurs at discriminant `23`. The factor `3` clears the remaining odd
denominator without changing parity. -/
theorem zagierJacobiSixIntegral4_coeff_window (d n : ℕ) (r : ℤ)
    (h : (d, n, r) ∈ lzJacobiWindowPositions) :
    (zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial (ZMod 2))
      (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, r) =
      if d = 23 then 1 else 0 := by
  have hn : n < 5 := by
    simp only [lzJacobiWindowPositions, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at h
    rcases h with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> omega
  rw [zagierJacobiSixIntegral4_coeff_eq_factored hn]
  simp only [← jacobiMonomial_zero_eq_one, jacobiMonomial_pow, add_mul, mul_add,
    jacobiMonomial_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, jacobiMonomial_coeff]
  have h' : (d, n, r) ∈ lzJacobiWindowPositions := h
  clear h
  unfold lzJacobiWindowPositions at h'
  fin_cases h' <;> decide

/-- The modular coefficient index `24n-r²` does determine one of the entries
in the finite certificate when `r` is chosen between zero and six. -/
theorem zagierJacobiSixIntegral4_coeff_of_discriminant {d n r : ℕ}
    (hd : 0 < d) (hd65 : d ≤ 65) (hr : r ≤ 6) (hdisc : 24 * n = d + r ^ 2) :
    (zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial (ZMod 2))
      (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, (r : ℤ)) =
      if d = 23 then 1 else 0 := by
  have hr2 : r ^ 2 ≤ 36 := Nat.pow_le_pow_left hr 2
  have hn : n < 5 := by omega
  have h : ∀ n : Fin 5, ∀ r : Fin 7,
      let d := 24 * n.val - r.val ^ 2
      0 < d → d ≤ 65 → (d, n.val, (r.val : ℤ)) ∈ lzJacobiWindowPositions := by
    decide +kernel
  have hd' : 24 * n - r ^ 2 = d := by omega
  apply zagierJacobiSixIntegral4_coeff_window
  have hh := h ⟨n, hn⟩ ⟨r, by omega⟩
  dsimp only at hh
  rw [hd'] at hh
  exact hh hd hd65

/-- Every admissible positive discriminant in the Sturm window has the
representative needed for the finite Jacobi calculation. -/
theorem lzJacobiWindow_exists_representative {d : ℕ} (hd : 0 < d) (hd65 : d ≤ 65)
    (hadm : lzAdmissibleDiscriminant d) :
    ∃ n r : ℕ, n < 5 ∧ r ≤ 6 ∧ 24 * n = d + r ^ 2 := by
  have hm := (lz_supported_discriminants_window d hd hd65).mp hadm
  have h : ∀ d : Fin 66,
      d.val ∈ ({8, 12, 15, 20, 23, 24, 32, 36, 39, 44, 47, 48, 56, 60, 63} : Finset ℕ) →
      ∃ n : Fin 5, ∃ r : Fin 7, 24 * n.val = d.val + r.val ^ 2 := by
    decide +kernel
  obtain ⟨n, r, hnr⟩ := h ⟨d, by omega⟩ hm
  exact ⟨n.val, r.val, n.isLt, by omega, hnr⟩

/-- The integer coefficient of the truncated integral polynomial for
`3 φ^(6)` is odd exactly for `d=23` in the admissible positive window. -/
theorem zagierJacobiSixIntegral4_int_coeff_modTwo {d n r : ℕ}
    (hd : 0 < d) (hd65 : d ≤ 65) (hr : r ≤ 6) (hdisc : 24 * n = d + r ^ 2) :
    (zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial ℤ)
      (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))).coeff (n, (r : ℤ)) ≡
      (if d = 23 then 1 else 0) [ZMOD 2] := by
  let g : ℤ →+* ZMod 2 := Int.castRingHom _
  let G := AddMonoidAlgebra.mapRingHom (ℕ × ℤ) g
  have hG (m : ℕ) (j : ℤ) : G (jacobiMonomial m j) = jacobiMonomial m j := by
    simp only [G, jacobiMonomial, AddMonoidAlgebra.mapRingHom_single, map_one]
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  let P := zagierJacobiSixIntegral4 (jacobiMonomial 1 0 : JacobiPolynomial ℤ)
    (jacobiMonomial 0 1) (jacobiMonomial 0 (-1))
  change g (P.coeff (n, (r : ℤ))) = _
  have hP : (G P).coeff (n, (r : ℤ)) = g (P.coeff (n, (r : ℤ))) :=
    AddMonoidAlgebra.coeff_mapRingHom g P _
  rw [← hP, show G P = zagierJacobiSixIntegral4 (G (jacobiMonomial 1 0))
    (G (jacobiMonomial 0 1)) (G (jacobiMonomial 0 (-1))) from map_zagierJacobiSixIntegral4 G _ _ _,
    hG, hG, hG, zagierJacobiSixIntegral4_coeff_of_discriminant hd hd65 hr hdisc]
  split <;> simp

/-- The displayed binomial polynomial inverts `(1-x)^4` in a fifth jet. -/
theorem jacobiFourthDenominator_mul {R : Type*} [CommRing R] {x : R} (h : x ^ 5 = 0) :
    (1 - x) ^ 4 * jacobiFourthDenominator x = 1 := by
  calc
    _ = 1 + x ^ 5 * (-56 + 140 * x - 120 * x ^ 2 + 35 * x ^ 3) := by
      unfold jacobiFourthDenominator
      ring
    _ = _ := by simp [h]

/-- The finite Jacobi Euler ratio, multiplied by its denominator in a jet. -/
theorem jacobiProduct4_mul_unweighted {R : Type*} [CommRing R] {q z zi : R}
    (hq : q ^ 5 = 0) :
    jacobiProduct4 q z zi * (∏ m ∈ Finset.range 4, (1 - q ^ (m + 1))) ^ 4 =
      (∏ m ∈ Finset.range 4, (1 - z * q ^ (m + 1))) ^ 2 *
      (∏ m ∈ Finset.range 4, (1 - zi * q ^ (m + 1))) ^ 2 := by
  let t (m : ℕ) := q ^ (m + 1)
  have hP : jacobiProduct4 q z zi = ∏ m ∈ Finset.range 4, jacobiProductFactor4 (t m) z zi := by
    norm_num only [t, jacobiProduct4, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      pow_one]
  change jacobiProduct4 q z zi * (∏ m ∈ Finset.range 4, (1 - t m)) ^ 4 =
    (∏ m ∈ Finset.range 4, (1 - z * t m)) ^ 2 *
      (∏ m ∈ Finset.range 4, (1 - zi * t m)) ^ 2
  rw [hP, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  have ht : t m ^ 5 = 0 := by
    dsimp only [t]
    rw [← pow_mul]
    exact pow_ge_five_eq_zero hq (by omega)
  calc
    _ = (1 - t m * z) ^ 2 * (1 - t m * zi) ^ 2 *
        ((1 - t m) ^ 4 * jacobiFourthDenominator (t m)) := by
      unfold jacobiProductFactor4
      ac_rfl
    _ = _ := by rw [jacobiFourthDenominator_mul ht, mul_one, mul_comm (t m) z, mul_comm (t m) zi]

end NewmanParity
