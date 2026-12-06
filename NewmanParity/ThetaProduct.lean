module

public import NewmanParity.Jacobi

/-!
# A binary theta product in characteristic two

A reflection on positive odd representations by `x² + 3y²` pairs off all
terms except those with `x = y` or `x = 3y`. The two families of fixed points
give the two powers of the triangular theta series.
-/

public section

namespace NewmanParity

private def oddPositivePair (p : ℤ × ℤ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1

private def thetaNorm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + 3 * p.2 ^ 2

private def thetaReflect (p : ℤ × ℤ) : ℤ × ℤ :=
  let (x, y) := p
  if (x - y) % 4 = 0 then (|(3 * y - x) / 2|, (x + y) / 2)
  else ((x + 3 * y) / 2, |(x - y) / 2|)

private theorem thetaReflect_properties (p : ℤ × ℤ) (hp : oddPositivePair p) :
    oddPositivePair (thetaReflect p) ∧ thetaNorm (thetaReflect p) = thetaNorm p ∧
      thetaReflect (thetaReflect p) = p ∧
      (thetaReflect p = p ↔ p.1 = p.2 ∨ p.1 = 3 * p.2) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy, hxo, hyo⟩ := hp
  change 0 < x at hx
  change 0 < y at hy
  change x % 2 = 1 at hxo
  change y % 2 = 1 at hyo
  by_cases h : (x - y) % 4 = 0
  · let a := (3 * y - x) / 2
    let b := (x + y) / 2
    have ha : 2 * a = 3 * y - x := by dsimp [a]; omega
    have hb : 2 * b = x + y := by dsimp [b]; omega
    have hao : a % 2 = 1 := by omega
    have hbo : b % 2 = 1 := by omega
    have hnorm : a ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2 := by
      have ha2 := congrArg (fun z : ℤ ↦ z ^ 2) ha
      have hb2 := congrArg (fun z : ℤ ↦ z ^ 2) hb
      nlinarith only [ha2, hb2]
    have hswap : thetaReflect (x, y) = (|a|, b) := by simp [thetaReflect, h, a, b]
    rw [hswap]
    by_cases ha0 : 0 ≤ a
    · rw [abs_of_nonneg ha0]
      refine ⟨⟨by omega, by omega, hao, hbo⟩, hnorm, ?_, ?_⟩
      · have hc : (a - b) % 4 = 0 := by omega
        have hax : (3 * b - a) / 2 = x := by omega
        have hby : (a + b) / 2 = y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hx]
      · rw [Prod.mk.injEq]
        omega
    · have ha' : a < 0 := by omega
      rw [abs_of_neg ha']
      refine ⟨⟨by omega, by omega, by omega, hbo⟩, ?_, ?_, ?_⟩
      · change (-a) ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2
        simpa only [neg_sq] using hnorm
      · have hc : (-a - b) % 4 ≠ 0 := by omega
        have hax : (-a + 3 * b) / 2 = x := by omega
        have hby : (-a - b) / 2 = -y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hy]
      · rw [Prod.mk.injEq]
        omega
  · let a := (x + 3 * y) / 2
    let b := (x - y) / 2
    have ha : 2 * a = x + 3 * y := by dsimp [a]; omega
    have hb : 2 * b = x - y := by dsimp [b]; omega
    have hao : a % 2 = 1 := by omega
    have hbo : b % 2 = 1 := by omega
    have hnorm : a ^ 2 + 3 * b ^ 2 = x ^ 2 + 3 * y ^ 2 := by
      have ha2 := congrArg (fun z : ℤ ↦ z ^ 2) ha
      have hb2 := congrArg (fun z : ℤ ↦ z ^ 2) hb
      nlinarith only [ha2, hb2]
    have hswap : thetaReflect (x, y) = (a, |b|) := by simp [thetaReflect, h, a, b]
    rw [hswap]
    by_cases hb0 : 0 ≤ b
    · rw [abs_of_nonneg hb0]
      refine ⟨⟨by omega, by omega, hao, hbo⟩, hnorm, ?_, ?_⟩
      · have hc : (a - b) % 4 ≠ 0 := by omega
        have hax : (a + 3 * b) / 2 = x := by omega
        have hby : (a - b) / 2 = y := by omega
        simp [thetaReflect, hc, hax, hby, abs_of_pos hy]
      · rw [Prod.mk.injEq]
        omega
    · have hb' : b < 0 := by omega
      rw [abs_of_neg hb']
      refine ⟨⟨by omega, by omega, hao, by omega⟩, ?_, ?_, ?_⟩
      · change a ^ 2 + 3 * (-b) ^ 2 = x ^ 2 + 3 * y ^ 2
        simpa only [neg_sq] using hnorm
      · have hc : (a - -b) % 4 = 0 := by omega
        have hax : (3 * (-b) - a) / 2 = -x := by omega
        have hby : (a + -b) / 2 = y := by omega
        simp only [thetaReflect, ite_eq_left hc, hax, hby, abs_neg, abs_of_pos hx]
      · rw [Prod.mk.injEq]
        omega

private noncomputable def thetaReps (n : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((Finset.Icc 1 ((8 * n : ℤ) + 4)).product (Finset.Icc 1 ((8 * n : ℤ) + 4))).filter
    fun p ↦ oddPositivePair p ∧ thetaNorm p = (8 * n : ℤ) + 4

private theorem mem_thetaReps (n : ℕ) (p : ℤ × ℤ) :
    p ∈ thetaReps n ↔ oddPositivePair p ∧ thetaNorm p = (8 * n : ℤ) + 4 := by
  classical
  rw [thetaReps, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨⟨hx, hy, _, _⟩, hn⟩ := h
  unfold thetaNorm at hn
  change p ∈ Finset.Icc 1 ((8 * n : ℤ) + 4) ×ˢ Finset.Icc 1 ((8 * n : ℤ) + 4)
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx' : 1 ≤ p.1 := by omega
  have hy' : 1 ≤ p.2 := by omega
  exact ⟨⟨hx', by nlinarith [mul_nonneg (sub_nonneg.mpr hx') hx.le, sq_nonneg p.2]⟩,
    ⟨hy', by nlinarith [mul_nonneg (sub_nonneg.mpr hy') hy.le, sq_nonneg p.1]⟩⟩

private def oddRoot (i : ℕ) : ℤ := 2 * (i : ℤ) + 1

private theorem oddRoot_pos (i : ℕ) : 0 < oddRoot i := by unfold oddRoot; omega
private theorem oddRoot_mod_two (i : ℕ) : oddRoot i % 2 = 1 := by unfold oddRoot; omega
private theorem oddRoot_injective : Function.Injective oddRoot := by
  intro i j h
  unfold oddRoot at h
  omega

private theorem exists_oddRoot (x : ℤ) (hx : 0 < x) (ho : x % 2 = 1) :
    ∃ i, oddRoot i = x := by
  refine ⟨((x - 1) / 2).toNat, ?_⟩
  rw [oddRoot, Int.toNat_of_nonneg (by omega)]
  omega

private theorem oddRoot_sq (i : ℕ) : oddRoot i ^ 2 = 8 * (triangularIndex i : ℤ) + 1 := by
  unfold oddRoot
  exact_mod_cast odd_sq_triangular i

private theorem thetaNorm_oddRoot (i j : ℕ) :
    thetaNorm (oddRoot i, oddRoot j) = 8 * (triangularIndex i + 3 * triangularIndex j : ℤ) + 4 := by
  change oddRoot i ^ 2 + 3 * oddRoot j ^ 2 = _
  rw [oddRoot_sq, oddRoot_sq]
  ring

private theorem oddPositivePair_oddRoot (i j : ℕ) : oddPositivePair (oddRoot i, oddRoot j) :=
  ⟨oddRoot_pos i, oddRoot_pos j, oddRoot_mod_two i, oddRoot_mod_two j⟩

open scoped Classical in
private theorem coeff_expand_triangularTheta (a : ℕ) (ha : a ≠ 0) (n : ℕ) :
    (triangularTheta.expand a ha).coeff n =
      if ∃ i, a * triangularIndex i = n then 1 else 0 := by
  classical
  rw [PowerSeries.coeff_expand]
  by_cases h : a ∣ n
  · rw [ite_eq_left h, coeff_triangularTheta]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
    congr 1
    exact propext ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi]⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hi⟩⟩
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨i, rfl⟩
    exact h (dvd_mul_right _ _)

private theorem coeff_triangularTheta_mul_expand_three (n : ℕ) :
    (triangularTheta * triangularTheta.expand 3 (by decide)).coeff n =
      ((thetaReps n).card : ZMod 2) := by
  classical
  let p : ℕ × ℕ → Prop := fun a ↦ ∃ i j, triangularIndex i = a.1 ∧ 3 * triangularIndex j = a.2
  rw [PowerSeries.coeff_mul]
  have hsum : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
      triangularTheta.coeff a.1 * (triangularTheta.expand 3 (by decide)).coeff a.2 =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, if p a then (1 : ZMod 2) else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [coeff_triangularTheta, coeff_expand_triangularTheta]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ h₃ <;> simp_all [p]
  rw [hsum, Finset.sum_boole]
  congr 1
  have hmem (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : p a :=
    (Finset.mem_filter.mp h).2
  let i (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : ℕ :=
    (hmem a h).choose
  let j (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) : ℕ :=
    (hmem a h).choose_spec.choose
  have hij (a : ℕ × ℕ) (h : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p) :
      triangularIndex (i a h) = a.1 ∧ 3 * triangularIndex (j a h) = a.2 :=
    (hmem a h).choose_spec.choose_spec
  refine Finset.card_bij (fun a h ↦ (oddRoot (i a h), oddRoot (j a h))) ?_ ?_ ?_
  · intro a h
    rw [mem_thetaReps]
    refine ⟨oddPositivePair_oddRoot _ _, ?_⟩
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp h).1
    obtain ⟨hi, hj⟩ := hij a h
    rw [thetaNorm_oddRoot]
    exact_mod_cast congrArg (fun v : ℕ ↦ 8 * v + 4) (by omega :
      triangularIndex (i a h) + 3 * triangularIndex (j a h) = n)
  · intro a ha b hb he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have he₁ := oddRoot_injective h₁
    have he₂ := oddRoot_injective h₂
    obtain ⟨ha₁, ha₂⟩ := hij a ha
    obtain ⟨hb₁, hb₂⟩ := hij b hb
    apply Prod.ext <;> grind
  · intro b hb
    obtain ⟨⟨hx, hy, hxo, hyo⟩, hnorm⟩ := (mem_thetaReps _ _).mp hb
    obtain ⟨k, hk⟩ := exists_oddRoot _ hx hxo
    obtain ⟨l, hl⟩ := exists_oddRoot _ hy hyo
    have he : (oddRoot k, oddRoot l) = b := Prod.ext hk hl
    rw [← he, thetaNorm_oddRoot] at hnorm
    let a := (triangularIndex k, 3 * triangularIndex l)
    have ha : a ∈ (Finset.HasAntidiagonal.antidiagonal n).filter p := by
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨by dsimp [a]; omega, ⟨k, l, rfl, rfl⟩⟩
    refine ⟨a, ha, ?_⟩
    obtain ⟨h₁, h₂⟩ := hij a ha
    change triangularIndex (i a ha) = triangularIndex k at h₁
    change 3 * triangularIndex (j a ha) = 3 * triangularIndex l at h₂
    have he₁ := strictMono_triangularIndex.injective h₁
    have he₂ := strictMono_triangularIndex.injective (by omega :
      triangularIndex (j a ha) = triangularIndex l)
    rw [he₁, he₂, he]

private theorem cast_card_thetaReps_nonfixed (n : ℕ) :
    (((thetaReps n).filter (fun p ↦ thetaReflect p ≠ p)).card : ZMod 2) = 0 := by
  classical
  let s := (thetaReps n).filter (fun p ↦ thetaReflect p ≠ p)
  change (s.card : ZMod 2) = 0
  have hcard : (∑ _p ∈ s, (1 : ZMod 2)) = s.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hcard]
  refine Finset.sum_involution (fun p _ ↦ thetaReflect p) (fun _ _ ↦ by decide) ?_ ?_ ?_
  · intro p hp _
    exact (Finset.mem_filter.mp hp).2
  · intro p hp
    obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨ho, hn⟩ := (mem_thetaReps _ _).mp hm
    obtain ⟨ho', hnorm, hinv, _⟩ := thetaReflect_properties p ho
    refine Finset.mem_filter.mpr ⟨(mem_thetaReps _ _).mpr ⟨ho', hnorm.trans hn⟩, ?_⟩
    intro he
    exact hne (he.symm.trans hinv)
  · intro p hp
    exact (thetaReflect_properties p ((mem_thetaReps _ _).mp (Finset.mem_filter.mp hp).1).1).2.2.1

open scoped Classical in
private theorem cast_card_thetaReps_proportional (n c d : ℕ) (k : ℤ) (hk : 0 < k)
    (hko : k % 2 = 1) (hc : c ≠ 0)
    (hformula : ∀ i : ℕ, thetaNorm (k * oddRoot i, oddRoot i) =
      (8 : ℤ) * (c * triangularIndex i + d : ℕ) + 4) :
    (((thetaReps n).filter (fun p ↦ p.1 = k * p.2)).card : ZMod 2) =
      (if ∃ i, c * triangularIndex i + d = n then 1 else 0) := by
  classical
  let s := (thetaReps n).filter (fun p ↦ p.1 = k * p.2)
  have hmem (p : ℤ × ℤ) : p ∈ s ↔ ∃ i, c * triangularIndex i + d = n ∧
      p = (k * oddRoot i, oddRoot i) := by
    constructor
    · intro h
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp h
      obtain ⟨⟨_, hy, _, hyo⟩, hn⟩ := (mem_thetaReps _ _).mp hm
      obtain ⟨i, hi⟩ := exists_oddRoot _ hy hyo
      have hp : p = (k * oddRoot i, oddRoot i) := Prod.ext (by rw [he, hi]) hi.symm
      rw [hp, hformula] at hn
      exact ⟨i, by omega, hp⟩
    · rintro ⟨i, hi, rfl⟩
      refine Finset.mem_filter.mpr ⟨(mem_thetaReps _ _).mpr ⟨⟨mul_pos hk (oddRoot_pos i),
        oddRoot_pos i, ?_, oddRoot_mod_two i⟩, ?_⟩, rfl⟩
      · change (k * oddRoot i) % 2 = 1
        rw [Int.mul_emod, hko, oddRoot_mod_two]
        decide
      · rw [hformula, hi]
  by_cases h : ∃ i, c * triangularIndex i + d = n
  · rw [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    have hs : s.card = 1 := Finset.card_eq_one_iff_existsUnique.mpr
      ⟨(k * oddRoot i, oddRoot i), (hmem _).mpr ⟨i, hi, rfl⟩, by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := (hmem p).mp hp
        have he : triangularIndex j = triangularIndex i := Nat.eq_of_mul_eq_mul_left
          (Nat.pos_of_ne_zero hc) (Nat.add_right_cancel (hj.trans hi.symm))
        rw [strictMono_triangularIndex.injective he]⟩
    change (s.card : ZMod 2) = 1
    rw [hs, Nat.cast_one]
  · rw [ite_eq_right h]
    have hs : s.card = 0 := Finset.card_eq_zero.mpr <|
      Finset.not_nonempty_iff_eq_empty.mp fun ⟨p, hp⟩ ↦ by
        obtain ⟨i, hi, _⟩ := (hmem p).mp hp
        exact h ⟨i, hi⟩
    change (s.card : ZMod 2) = 0
    rw [hs, Nat.cast_zero]

open scoped Classical in
private theorem cast_card_thetaReps (n : ℕ) :
    ((thetaReps n).card : ZMod 2) =
      (if ∃ i, 4 * triangularIndex i = n then 1 else 0) +
      (if ∃ i, 12 * triangularIndex i + 1 = n then 1 else 0) := by
  classical
  have hsplit := congrArg (fun a : ℕ ↦ (a : ZMod 2))
    (Finset.card_filter_add_card_filter_not (s := thetaReps n) (fun p ↦ thetaReflect p = p))
  push_cast at hsplit
  rw [cast_card_thetaReps_nonfixed, add_zero] at hsplit
  rw [← hsplit]
  have hfilter : (thetaReps n).filter (fun p ↦ thetaReflect p = p) =
      (thetaReps n).filter (fun p ↦ p.1 = p.2 ∨ p.1 = 3 * p.2) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun h ↦
      (thetaReflect_properties p ((mem_thetaReps n p).mp h).1).2.2.2
  rw [hfilter, Finset.filter_or, Finset.card_union_of_disjoint, Nat.cast_add]
  · have h₁ := cast_card_thetaReps_proportional n 4 0 1 (by decide) (by decide) (by decide) (by
      intro i
      change (1 * oddRoot i) ^ 2 + 3 * oddRoot i ^ 2 = _
      simp only [one_mul, add_zero, Nat.cast_mul, Nat.cast_ofNat]
      rw [oddRoot_sq]
      ring)
    have h₃ := cast_card_thetaReps_proportional n 12 1 3 (by decide) (by decide) (by decide) (by
      intro i
      change (3 * oddRoot i) ^ 2 + 3 * oddRoot i ^ 2 = _
      push_cast
      rw [mul_pow, oddRoot_sq]
      ring)
    simpa only [one_mul, add_zero, h₃] using congrArg (· + _) h₁
  · rw [Finset.disjoint_filter]
    intro p hp hp' hp''
    have hy := ((mem_thetaReps n p).mp hp).1.2.1
    omega

private theorem pow_four_eq_expand (f : PowerSeries (ZMod 2)) :
    f ^ 4 = f.expand 4 (by decide) := by
  have hf : iterateFrobenius (ZMod 2) 2 2 = RingHom.id _ := by
    ext a
    exact (by decide : ∀ x : ZMod 2, x ^ 4 = x) a
  have h := PowerSeries.map_iterateFrobenius_expand 2 (by decide) f 2
  rw [hf, congrFun PowerSeries.map_id] at h
  exact h.symm

/-- Jacobi's triangular theta series at `q` and `q³` satisfy a binary product
identity in characteristic two. -/
theorem triangularTheta_mul_expand_three :
    triangularTheta * triangularTheta.expand 3 (by decide) = triangularTheta ^ 4 +
      PowerSeries.X * (triangularTheta.expand 3 (by decide)) ^ 4 := by
  classical
  ext n
  rw [coeff_triangularTheta_mul_expand_three, cast_card_thetaReps, map_add, pow_four_eq_expand,
    pow_four_eq_expand, coeff_expand_triangularTheta]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    have hiff : (∃ i, 12 * triangularIndex i + 1 = n.succ) ↔
        ∃ i, 12 * triangularIndex i = n := by simp
    rw [if_congr hiff rfl rfl, ← pow_one (PowerSeries.X : PowerSeries (ZMod 2)),
      PowerSeries.coeff_X_pow_mul, ← PowerSeries.expand_mul, coeff_expand_triangularTheta]

end NewmanParity
