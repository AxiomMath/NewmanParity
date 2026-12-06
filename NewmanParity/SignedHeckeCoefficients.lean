module

public import NewmanParity.HeckeProducts

/-!
# Signed prime-power Hecke operators on coefficient functions

The integral `T(p²)` coefficient formula extends to any coefficient ring.
The prime-power recursion subtracts `p` times the preceding term before
reduction modulo two. In characteristic two at an odd prime this gives
exactly the coefficient operators `heckeBetaPrime` and `heckeBeta`.
-/

public section

namespace NewmanParity

/-- Weight-`3/2` Hecke coefficient action with integral multipliers. -/
@[expose] def signedHeckeCoeff {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (b : ℤ → R) (d : ℤ) : R :=
  b (d * (p : ℤ) ^ 2) + (legendreSym p (-d) : R) * b d +
    (p : R) * coeffAtQuotient b d ((p : ℤ) ^ 2)

/-- The signed prime-power recursion, kept over the original coefficient ring. -/
@[expose] def signedHeckePrimePower {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] :
    ℕ → (ℤ → R) → (ℤ → R)
  | 0, b => b
  | 1, b => signedHeckeCoeff p b
  | k + 2, b => signedHeckeCoeff p (signedHeckePrimePower p (k + 1) b) -
    (p : R) • signedHeckePrimePower p k b

/-- Ordered product over prime powers, allowing the exponents to be supplied separately. -/
@[expose] def signedHeckeProduct {R : Type*} [Ring R] (e : ℕ → ℕ) :
    (ps : List ℕ) → (∀ p ∈ ps, p.Prime) → (ℤ → R) → (ℤ → R)
  | [], _, b => b
  | p :: ps, hp, b =>
    letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
    signedHeckePrimePower p (e p) (signedHeckeProduct e ps
      (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) b)

theorem map_signedHeckeCoeff {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (b : ℤ → R) (d : ℤ) :
    f (signedHeckeCoeff p b d) = signedHeckeCoeff p (fun x ↦ f (b x)) d := by
  unfold signedHeckeCoeff coeffAtQuotient
  simp only [map_add, map_mul, map_intCast, map_natCast]
  split_ifs <;> simp

theorem map_signedHeckePrimePower {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (k : ℕ) (b : ℤ → R) (d : ℤ) :
    f (signedHeckePrimePower p k b d) = signedHeckePrimePower p k (fun x ↦ f (b x)) d := by
  induction k using Nat.strong_induction_on generalizing d with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact map_signedHeckeCoeff f p b d
      · simp only [signedHeckePrimePower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          map_sub, map_mul, map_natCast, map_signedHeckeCoeff]
        rw [show (fun x ↦ f (signedHeckePrimePower p (k + 1) b x)) =
            signedHeckePrimePower p (k + 1) (fun x ↦ f (b x)) from funext (by
              intro x
              exact ih (k + 1) (by omega) x), ih k (by omega)]

theorem map_signedHeckeProduct {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (e : ℕ → ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (b : ℤ → R) (d : ℤ) :
    f (signedHeckeProduct e ps hp b d) = signedHeckeProduct e ps hp (fun x ↦ f (b x)) d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      simp only [signedHeckeProduct, map_signedHeckePrimePower]
      exact congrArg (fun a ↦ signedHeckePrimePower p (e p) a d) (funext (by
        intro x
        exact ih _ x))

private theorem signedHeckeCoeff_zmod_two (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (b : ℤ → ZMod 2) (d : ℤ) : signedHeckeCoeff p b d = heckeModTwoCoeff p b d := by
  unfold signedHeckeCoeff heckeModTwoCoeff
  simp only [cast_legendreSym_zmod_two, dvd_neg, hp.natCast_zmod_two, one_mul]
  split_ifs <;> simp

private theorem heckeModTwoCoeff_add' (p : ℕ) (a b : ℤ → ZMod 2) :
    heckeModTwoCoeff p (a + b) = heckeModTwoCoeff p a + heckeModTwoCoeff p b := by
  funext j
  simp only [heckeModTwoCoeff, coeffAtQuotient, Pi.add_apply]
  split_ifs <;> abel

private theorem heckeModTwoCoeff_betaPrime_comm (p k : ℕ) (b : ℤ → ZMod 2) :
    heckeModTwoCoeff p (heckeBetaPrime p k b) = heckeBetaPrime p k (heckeModTwoCoeff p b) := by
  induction k using Nat.strong_induction_on generalizing b with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · rfl
      · change heckeModTwoCoeff p (heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) +
          heckeBetaPrime p k b) = _
        rw [heckeModTwoCoeff_add', ih (k + 1) (by omega), ih k (by omega)]
        rfl

/-- Reduction at an odd prime agrees with the characteristic-two recursion. -/
theorem signedHeckePrimePower_zmod_two (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (k : ℕ) (b : ℤ → ZMod 2) : signedHeckePrimePower p k b = heckeBetaPrime p k b := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact funext (signedHeckeCoeff_zmod_two p hp b)
      · rw [signedHeckePrimePower, ih (k + 1) (by omega), ih k (by omega)]
        rw [show signedHeckeCoeff p (heckeBetaPrime p (k + 1) b) =
            heckeModTwoCoeff p (heckeBetaPrime p (k + 1) b) from
          funext (signedHeckeCoeff_zmod_two p hp _), heckeModTwoCoeff_betaPrime_comm]
        funext d
        change _ - (p : ZMod 2) * _ = _
        rw [hp.natCast_zmod_two, one_mul, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
        rfl

/-- Reduction of a product does not require that its prime factors be distinct. -/
theorem signedHeckeProduct_zmod_two (e : ℕ → ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (ho : ∀ p ∈ ps, Odd p) (b : ℤ → ZMod 2) :
    signedHeckeProduct e ps hp b = heckeBetaProduct e ps b := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      rw [signedHeckeProduct, heckeBetaProduct, signedHeckePrimePower_zmod_two p
        (ho p List.mem_cons_self), ih]
      exact fun q hq ↦ ho q (List.mem_cons_of_mem _ hq)

/-- A Faber-index recurrence with no diagonal term contracts along a `p`-power
chain starting at an index prime to `p`. The opposite coefficient index
still carries the weight-`3/2` Hecke action. -/
theorem signedHeckePrimePower_eq_of_faberRecurrence {R : Type*} [Ring R] (p : ℕ)
    [Fact p.Prime] (F : ℕ → ℤ → R)
    (hrec : ∀ m, signedHeckeCoeff p (F m) = F (m * p) +
      if p ∣ m then (p : R) • F (m / p) else 0)
    (m : ℕ) (hm : ¬p ∣ m) (k : ℕ) :
    signedHeckePrimePower p k (F m) = F (m * p ^ k) := by
  have hp : p.Prime := Fact.out
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | _ | k
      · simp [signedHeckePrimePower]
      · simp [signedHeckePrimePower, hrec, hm]
      · have he : m * p ^ (k + 1) = m * p ^ k * p := by rw [pow_succ, mul_assoc]
        have hdiv : p ∣ m * p ^ (k + 1) := he ▸ dvd_mul_left p _
        have hq : (m * p ^ (k + 1)) / p = m * p ^ k := by
          rw [he, Nat.mul_div_cancel _ hp.pos]
        rw [signedHeckePrimePower, ih (k + 1) (by omega), ih k (by omega), hrec,
          ite_eq_left hdiv, hq, add_sub_cancel_right, pow_succ p (k + 1), mul_assoc]

private theorem not_dvd_heckePrimePowerIndex (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    (ps : List ℕ) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    ¬ p ∣ heckePrimePowerIndex e ps := by
  induction ps with
  | nil => simpa [heckePrimePowerIndex] using hp.not_dvd_one
  | cons q qs ih =>
      change ¬ p ∣ q ^ e q * heckePrimePowerIndex e qs
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have he := hp.dvd_of_dvd_pow h
        have hq := hps q List.mem_cons_self
        exact hnot (List.mem_cons.mpr (.inl ((Nat.dvd_prime hq).mp he |>.resolve_left hp.ne_one)))
      · exact ih (fun r hr ↦ hps r (List.mem_cons_of_mem _ hr))
          (fun hq ↦ hnot (List.mem_cons_of_mem _ hq)) h

/-- A product at distinct primes contracts against the first row of a Faber
recurrence to give the row with the factorized product index. -/
theorem signedHeckeProduct_eq_of_faberRecurrence {R : Type*} [Ring R]
    (F : ℕ → ℤ → R) (e : ℕ → ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (hn : ps.Nodup)
    (hrec : ∀ p (h : p ∈ ps), letI : Fact p.Prime := ⟨hp p h⟩
      ∀ m, signedHeckeCoeff p (F m) = F (m * p) +
        if p ∣ m then (p : R) • F (m / p) else 0) :
    signedHeckeProduct e ps hp (F 1) = F (heckePrimePowerIndex e ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨hp', hnd⟩ := List.nodup_cons.mp hn
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      rw [signedHeckeProduct, ih _ hnd (fun q hq ↦ hrec q (List.mem_cons_of_mem _ hq)),
        signedHeckePrimePower_eq_of_faberRecurrence p F (hrec p List.mem_cons_self) _
          (not_dvd_heckePrimePowerIndex e Fact.out ps
            (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) hp')]
      simp [heckePrimePowerIndex, mul_comm]

end NewmanParity
