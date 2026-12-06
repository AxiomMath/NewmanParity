module

public import NewmanParity.HeckePrimePowers
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# Products of Hecke recurrences at distinct primes

The complementary-divisor selectors for the prime-power coefficient formula
combine multiplicatively. We retain an ordered list of distinct primes for the
operator itself; the coefficient formula at a square-free index is independent
of that ordering.
-/

public section

open Finset

namespace NewmanParity

/-- The integer with the prescribed exponents at the listed primes. -/
@[expose] def heckePrimePowerIndex (e : ℕ → ℕ) (ps : List ℕ) : ℕ := (ps.map fun p ↦ p ^ e p).prod

/-- The composition of the prime-power characteristic-two Hecke recurrences. -/
@[expose] def heckeBetaProduct (e : ℕ → ℕ) : List ℕ → (ℤ → ZMod 2) → (ℤ → ZMod 2)
  | [], b => b
  | p :: ps, b => heckeBetaPrime p (e p) (heckeBetaProduct e ps b)

private theorem coprime_heckePrimePowerIndex (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    {ps : List ℕ} (hp' : p ∉ ps) (hps : ∀ q ∈ ps, Nat.Prime q) :
    p.Coprime (heckePrimePowerIndex e ps) := by
  induction ps with
  | nil => simp [heckePrimePowerIndex]
  | cons q qs ih =>
      have hpq : p ≠ q := fun h ↦ hp' (List.mem_cons.mpr (Or.inl h))
      have hq : q.Prime := hps q List.mem_cons_self
      change p.Coprime (q ^ e q * heckePrimePowerIndex e qs)
      refine Nat.coprime_mul_iff_right.mpr ⟨((Nat.coprime_primes hp hq).mpr hpq).pow_right _, ?_⟩
      exact ih (fun h ↦ hp' (List.mem_cons_of_mem _ h)) (fun q h ↦ hps q (List.mem_cons_of_mem _ h))

private theorem sum_divisors_product {a b : ℕ} (hc : a.Coprime b) (f : ℕ → ZMod 2) :
    ∑ u ∈ (a * b).divisors, f u = ∑ v ∈ a.divisors, ∑ w ∈ b.divisors, f (v * w) := by
  rw [hc.divisors_mul, sum_map]
  change (∑ t ∈ (a.divisors ×ˢ b.divisors).attach, f (t.val.1 * t.val.2)) = _
  rw [sum_attach (a.divisors ×ˢ b.divisors) (fun t ↦ f (t.1 * t.2)), sum_product]

private theorem heckeBetaProduct_apply_aux (e : ℕ → ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : ∀ p ∈ ps, ¬p ^ 2 ∣ d) (b : ℤ → ZMod 2) :
    heckeBetaProduct e ps b d = ∑ u ∈ (heckePrimePowerIndex e ps).divisors,
      if (heckePrimePowerIndex e ps / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  induction ps generalizing d with
  | nil => simp [heckeBetaProduct, heckePrimePowerIndex, Nat.divisors_one]
  | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      obtain ⟨hp', hps'⟩ := List.nodup_cons.mp hnd
      have hprime : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
      let N := heckePrimePowerIndex e ps
      have hcop : (p ^ e p).Coprime N := (coprime_heckePrimePowerIndex e hp hp' hprime).pow_left _
      change heckeBetaPrime p (e p) (heckeBetaProduct e ps b) d = ∑ u ∈ (p ^ e p * N).divisors,
        if (p ^ e p * N / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0
      rw [heckeBetaPrime_apply_divisors hp (hd p List.mem_cons_self), sum_divisors_product hcop]
      refine sum_congr rfl fun u hu ↦ ?_
      have hup : u ∣ p ^ e p := (Nat.mem_divisors.mp hu).1
      have htail (q : ℕ) (hq : q ∈ ps) : ¬q ^ 2 ∣ d * u ^ 2 := by
        have hpq : q ≠ p := fun h ↦ hp' (h ▸ hq)
        have hc := ((Nat.coprime_pow_primes 2 (e p) (hprime q hq) hp hpq).coprime_dvd_right
          hup).pow_right 2
        exact fun h ↦ hd q (List.mem_cons_of_mem _ hq) (hc.dvd_of_dvd_mul_right h)
      rw [show (d : ℤ) * (u : ℤ) ^ 2 = ((d * u ^ 2 : ℕ) : ℤ) by push_cast; rfl,
        ih hps' hprime htail]
      by_cases hcu : (p ^ e p / u).Coprime d
      · simp only [ite_eq_left hcu]
        refine sum_congr rfl fun v hv ↦ ?_
        have hvN : v ∣ N := (Nat.mem_divisors.mp hv).1
        have hvco : (N / v).Coprime (u ^ 2) :=
          (hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hvN) |>.coprime_dvd_right hup).pow_right 2
        have hleft : (N / v).Coprime (d * u ^ 2) ↔ (N / v).Coprime d := by
          rw [Nat.coprime_mul_iff_right]
          exact and_iff_left hvco
        have hright : (p ^ e p * N / (u * v)).Coprime d ↔ (N / v).Coprime d := by
          rw [← Nat.div_mul_div_comm hup hvN, Nat.coprime_mul_iff_left]
          exact and_iff_right hcu
        have hexp : ((d * u ^ 2 : ℕ) : ℤ) * (v : ℤ) ^ 2 = (d : ℤ) * ((u * v : ℕ) : ℤ) ^ 2 := by
          push_cast
          ring
        change (if (N / v).Coprime (d * u ^ 2) then b _ else 0) =
          (if (p ^ e p * N / (u * v)).Coprime d then b _ else 0)
        simp only [hleft, hright, hexp]
      · simp only [ite_eq_right hcu]
        symm
        refine sum_eq_zero fun v hv ↦ ?_
        have hvN : v ∣ N := (Nat.mem_divisors.mp hv).1
        simp only [← Nat.div_mul_div_comm hup hvN, Nat.coprime_mul_iff_left, hcu, false_and,
          ite_false]

/-- Applying the product of the Hecke recurrences at a square-free index amounts to
summing over the divisors of the operator index whose complementary divisors are
coprime to the coefficient index. -/
theorem heckeBetaProduct_apply (e : ℕ → ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : Squarefree d) (b : ℤ → ZMod 2) :
    heckeBetaProduct e ps b d = ∑ u ∈ (heckePrimePowerIndex e ps).divisors,
      if (heckePrimePowerIndex e ps / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  apply heckeBetaProduct_apply_aux e ps hnd hps _ b
  intro p hp
  simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp hd) p (hps p hp)


/-- The product of the prime-power recurrences for the factorization of `m`,
composed in increasing prime order. -/
@[expose] def heckeBeta (m : ℕ) (b : ℤ → ZMod 2) : ℤ → ZMod 2 :=
  heckeBetaProduct m.factorization (m.primeFactors.sort (· ≤ ·)) b

/-- The sorted list of the prime divisors, with the usual multiplicities, has product `m`. -/
theorem heckePrimePowerIndex_sort {m : ℕ} (hm : m ≠ 0) :
    heckePrimePowerIndex m.factorization (m.primeFactors.sort (· ≤ ·)) = m := by
  unfold heckePrimePowerIndex
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

/-- The complementary-divisor formula for the product of the Hecke recurrences
at any nonzero index `m`, evaluated at a square-free coefficient index. -/
theorem heckeBeta_apply {m d : ℕ} (hm : m ≠ 0) (hd : Squarefree d) (b : ℤ → ZMod 2) :
    heckeBeta m b d = ∑ u ∈ m.divisors,
      if (m / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  have hp : ∀ p ∈ m.primeFactors.sort (· ≤ ·), Nat.Prime p :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
  rw [heckeBeta, heckeBetaProduct_apply _ _ (m.primeFactors.sort_nodup _) hp hd,
    heckePrimePowerIndex_sort hm]

end NewmanParity
