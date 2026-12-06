module

public import NewmanParity.CMRationalBalls
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Find

/-!
# Executable rational approximations to complex numbers

A sequence of rational disks encloses a point, with radii tending to zero. Its
exact interpretation (`Approximates`) is a proposition and is not computed.
-/

public section

open Filter
open scoped Topology

namespace NewmanParity

/-- A computable sequence of rational disks which enclose a point, with radii tending to zero. -/
structure CMRationalApprox where
  ball : ℕ → CMRationalBall
  encloses : ∃ z : ℂ, ∀ n, (ball n).Contains z
  radius_tendsto : Tendsto (fun n ↦ ((ball n).radius : ℝ)) atTop (𝓝 0)

namespace CMRationalApprox

variable {z w : ℂ} {A B : CMRationalApprox}

/-- Every disk in the sequence encloses the exact value. -/
@[expose] def Approximates (A : CMRationalApprox) (z : ℂ) : Prop :=
  ∀ n, (A.ball n).Contains z

theorem radius_nonneg (A : CMRationalApprox) (n : ℕ) : (0 : ℝ) ≤ ((A.ball n).radius : ℝ) := by
  obtain ⟨_, h⟩ := A.encloses
  exact (h n).radius_nonneg

/-- The embedded disk centers converge to the enclosed complex number. -/
theorem center_tendsto (hA : A.Approximates z) :
    Tendsto (fun n ↦ CMRationalComplex.embed (A.ball n).center) atTop (𝓝 z) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds A.radius_tendsto
  · intro n
    exact dist_nonneg
  · intro n
    change dist (CMRationalComplex.embed (A.ball n).center) z ≤ _
    rw [dist_comm, dist_eq_norm]
    exact hA n

private theorem size_tendsto (hA : A.Approximates z) :
    Tendsto (fun n ↦ ((A.ball n).center.size : ℝ)) atTop (𝓝 (|z.re| + |z.im|)) := by
  simp only [CMRationalComplex.cast_size_eq]
  have h := center_tendsto hA
  exact ((Complex.continuous_re.tendsto _).comp h).abs.add
    ((Complex.continuous_im.tendsto _).comp h).abs

/-- A constant exact rational disk, at every precision. -/
@[expose] def exact (q : CMRationalComplex) : CMRationalApprox where
  ball _ := CMRationalBall.exact q
  encloses := ⟨_, fun _ ↦ CMRationalBall.exact_contains q⟩
  radius_tendsto := by simp [CMRationalBall.exact]

theorem exact_approximates (q : CMRationalComplex) : (exact q).Approximates
    (CMRationalComplex.embed q) := fun _ ↦ CMRationalBall.exact_contains q

/-- Regard a rational number as an exact complex number. -/
@[expose] def ofRat (q : ℚ) : CMRationalApprox := exact ⟨q, 0⟩

theorem ofRat_approximates (q : ℚ) : (ofRat q).Approximates (q : ℂ) :=
  fun _ ↦ CMRationalBall.ofRat_contains q

/-- Pointwise addition of the disk sequences. -/
@[expose] def add (A B : CMRationalApprox) : CMRationalApprox where
  ball n := (A.ball n).add (B.ball n)
  encloses := by
    obtain ⟨z, hz⟩ := A.encloses
    obtain ⟨w, hw⟩ := B.encloses
    exact ⟨z + w, fun n ↦ (hz n).add (hw n)⟩
  radius_tendsto := by
    simpa only [CMRationalBall.add, Rat.cast_add, zero_add] using
      A.radius_tendsto.add B.radius_tendsto

theorem Approximates.add (hA : A.Approximates z) (hB : B.Approximates w) :
    (A.add B).Approximates (z + w) := fun n ↦ (hA n).add (hB n)

/-- Pointwise subtraction of the disk sequences. -/
@[expose] def sub (A B : CMRationalApprox) : CMRationalApprox where
  ball n := (A.ball n).sub (B.ball n)
  encloses := by
    obtain ⟨z, hz⟩ := A.encloses
    obtain ⟨w, hw⟩ := B.encloses
    exact ⟨z - w, fun n ↦ (hz n).sub (hw n)⟩
  radius_tendsto := (A.add B).radius_tendsto

theorem Approximates.sub (hA : A.Approximates z) (hB : B.Approximates w) :
    (A.sub B).Approximates (z - w) := fun n ↦ (hA n).sub (hB n)

/-- Pointwise multiplication of disk sequences with convergent centers. -/
@[expose] def mul (A B : CMRationalApprox) : CMRationalApprox where
  ball n := (A.ball n).mul (B.ball n)
  encloses := by
    obtain ⟨z, hz⟩ := A.encloses
    obtain ⟨w, hw⟩ := B.encloses
    exact ⟨z * w, fun n ↦ (hz n).mul (hw n)⟩
  radius_tendsto := by
    obtain ⟨z, hz⟩ := A.encloses
    obtain ⟨w, hw⟩ := B.encloses
    simpa only [CMRationalBall.mul, Rat.cast_add, Rat.cast_mul, zero_mul, mul_zero, zero_add] using
      (A.radius_tendsto.mul ((size_tendsto hw).add B.radius_tendsto)).add
        ((size_tendsto hz).mul B.radius_tendsto)

theorem Approximates.mul (hA : A.Approximates z) (hB : B.Approximates w) :
    (A.mul B).Approximates (z * w) := fun n ↦ (hA n).mul (hB n)

/-- Fixed natural powers preserve computable approximation. -/
@[expose] def pow (A : CMRationalApprox) (k : ℕ) : CMRationalApprox where
  ball n := (A.ball n).pow k
  encloses := by
    obtain ⟨z, hz⟩ := A.encloses
    exact ⟨z ^ k, fun n ↦ (hz n).pow k⟩
  radius_tendsto := by
    obtain ⟨z, hz⟩ := A.encloses
    induction k with
    | zero => simpa only [CMRationalBall.pow, CMRationalBall.ofRat, CMRationalBall.exact,
        Rat.cast_zero] using tendsto_const_nhds (x := (0 : ℝ))
    | succ k ih =>
      let C : CMRationalApprox := ⟨fun n ↦ (A.ball n).pow k,
        ⟨z ^ k, fun n ↦ (hz n).pow k⟩, ih⟩
      exact (C.mul A).radius_tendsto

theorem Approximates.pow (hA : A.Approximates z) (k : ℕ) :
    (A.pow k).Approximates (z ^ k) := fun n ↦ (hA n).pow k

/-- Find an index whose radius is smaller than a prescribed positive rational. -/
@[expose] def sampleIndex (A : CMRationalApprox) (r : ℚ) (hr : 0 < r) : ℕ :=
  Nat.find (show ∃ n, (A.ball n).radius < r from by
    have hh : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨n, hn⟩ := (A.radius_tendsto.eventually (eventually_lt_nhds hh)).exists
    exact ⟨n, by exact_mod_cast hn⟩)

/-- The rational stopping test is satisfied at `sampleIndex`. -/
theorem sampleIndex_spec (A : CMRationalApprox) (r : ℚ) (hr : 0 < r) :
    (A.ball (A.sampleIndex r hr)).radius < r := by
  unfold sampleIndex
  exact Nat.find_spec (p := fun k ↦ (A.ball k).radius < r) _

private theorem lower_tendsto (hA : A.Approximates z) :
    Tendsto (fun n ↦ ((A.ball n).lower : ℝ)) atTop (𝓝 ((|z.re| + |z.im|) / 2)) := by
  simpa only [CMRationalBall.lower, Rat.cast_div, Rat.cast_ofNat] using
    (size_tendsto hA).div_const 2

private theorem lower_limit_pos (hz : z ≠ 0) : 0 < (|z.re| + |z.im|) / 2 := by
  by_contra! h
  have hre : |z.re| = 0 := by linarith [abs_nonneg z.re, abs_nonneg z.im]
  have him : |z.im| = 0 := by linarith [abs_nonneg z.re, abs_nonneg z.im]
  exact hz (Complex.ext (by simpa using hre) (by simpa using him))

private theorem inv_radius_tendsto (hA : A.Approximates z) (hz : z ≠ 0) :
    Tendsto (fun n ↦ ((A.ball n).inv.radius : ℝ)) atTop (𝓝 0) := by
  simpa only [CMRationalBall.inv, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, sub_zero, zero_div,
    Pi.div_def] using A.radius_tendsto.div ((lower_tendsto hA).mul
      ((lower_tendsto hA).sub A.radius_tendsto))
      (mul_ne_zero (lower_limit_pos hz).ne' (by simpa using (lower_limit_pos hz).ne'))

private theorem eventually_inv_guard (hA : A.Approximates z) (hz : z ≠ 0) :
    ∀ᶠ n in atTop, (A.ball n).radius < (A.ball n).lower := by
  let r := (|z.re| + |z.im|) / 2 / 2
  have hr : 0 < r := half_pos (lower_limit_pos hz)
  have hr' : r < (|z.re| + |z.im|) / 2 := half_lt_self (lower_limit_pos hz)
  filter_upwards [A.radius_tendsto.eventually_lt_const hr,
    (lower_tendsto hA).eventually_const_lt hr'] with n h₁ h₂
  exact_mod_cast h₁.trans h₂

/-- The existence of a nonzero exact value justifies reciprocal search. -/
abbrev EnclosesNonzero (A : CMRationalApprox) : Prop := ∃ z : ℂ, z ≠ 0 ∧ A.Approximates z

/-- Search on rational radii to obtain a safe and sufficiently accurate inverse disk. -/
@[expose] def invIndex (A : CMRationalApprox) (ha : A.EnclosesNonzero) (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, (A.ball k).radius < (A.ball k).lower ∧
    (A.ball k).inv.radius < (1 / 2 : ℚ) ^ n from by
    obtain ⟨z, hz, h⟩ := ha
    have hh : (0 : ℝ) < (↑((1 / 2 : ℚ)^n) : ℝ) := by positivity
    obtain ⟨k, hk, hk'⟩ := ((eventually_inv_guard h hz).and
      ((inv_radius_tendsto h hz).eventually_lt_const hh)).exists
    exact ⟨k, hk, Rat.cast_lt.mp hk'⟩)

/-- At the stopping index, both the nonzero test and the requested accuracy are certified. -/
theorem invIndex_spec (A : CMRationalApprox) (ha : A.EnclosesNonzero) (n : ℕ) :
    let B := A.ball (A.invIndex ha n)
    B.radius < B.lower ∧ B.inv.radius < (1 / 2 : ℚ)^n := by
  dsimp only [invIndex]
  exact Nat.find_spec (p := fun k ↦ (A.ball k).radius < (A.ball k).lower ∧
    (A.ball k).inv.radius < (1 / 2 : ℚ)^n) _

/-- The dyadic error scale tends to zero. -/
theorem dyadic_tendsto : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Certified inversion; nonvanishing proves the rational search terminates. -/
@[expose] def inv (A : CMRationalApprox) (ha : A.EnclosesNonzero) : CMRationalApprox where
  ball n := (A.ball (A.invIndex ha n)).inv
  encloses := by
    obtain ⟨z, hz, h⟩ := id ha
    exact ⟨z⁻¹, fun n ↦ (h (A.invIndex ha n)).inv (A.invIndex_spec ha n).1⟩
  radius_tendsto := by
    obtain ⟨z, hz, h⟩ := id ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds dyadic_tendsto ?_ ?_
    · intro n
      exact ((h (A.invIndex ha n)).inv (A.invIndex_spec ha n).1).radius_nonneg
    · intro n
      have hh := (Rat.cast_le (K := ℝ)).2 (A.invIndex_spec ha n).2.le
      push_cast at hh
      exact hh

theorem Approximates.inv (hA : A.Approximates z) (ha : A.EnclosesNonzero) :
    (A.inv ha).Approximates z⁻¹ := fun n ↦ (hA (A.invIndex ha n)).inv (A.invIndex_spec ha n).1

/-- Certified division uses the exact nonvanishing of the divisor. -/
@[expose] def div (A B : CMRationalApprox) (hb : B.EnclosesNonzero) : CMRationalApprox :=
  A.mul (B.inv hb)

theorem Approximates.div (hA : A.Approximates z) (hB : B.Approximates w)
    (hb : B.EnclosesNonzero) : (A.div B hb).Approximates (z / w) := by
  rw [div_eq_mul_inv]
  exact hA.mul (hB.inv hb)

/-- Enclose a limit by widening independently refined finite approximants by their tail bounds. -/
@[expose] def ofTruncation (A : ℕ → CMRationalApprox) (R : ℕ → ℚ)
    (h : ∃ z : ℂ, ∀ n, ∃ f : ℂ, (A n).Approximates f ∧ ‖z - f‖ ≤ (R n : ℝ))
    (hlim : Tendsto (fun n ↦ (R n : ℝ)) atTop (𝓝 0)) : CMRationalApprox where
  ball n := ((A n).ball ((A n).sampleIndex ((1 / 2 : ℚ)^n) (by positivity))).widen (R n)
  encloses := by
    obtain ⟨z, hz⟩ := h
    refine ⟨z, fun n ↦ ?_⟩
    obtain ⟨f, hf, hr⟩ := hz n
    exact (hf _).widen hr
  radius_tendsto := by
    have hu : Tendsto (fun n ↦ (1 / 2 : ℝ)^n + (R n : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using dyadic_tendsto.add hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      obtain ⟨z, hz⟩ := h
      obtain ⟨f, hf, hr⟩ := hz n
      exact ((hf ((A n).sampleIndex ((1 / 2 : ℚ)^n) (by positivity))).widen hr).radius_nonneg
    · intro n
      simp only [CMRationalBall.widen, Rat.cast_add, add_le_add_iff_right]
      have hh := ((A n).sampleIndex_spec ((1 / 2 : ℚ)^n) (by positivity)).le
      have hcast := (Rat.cast_le (K := ℝ)).2 hh
      push_cast at hcast
      exact hcast

theorem ofTruncation_approximates {f : ℕ → ℂ} {A : ℕ → CMRationalApprox} {R : ℕ → ℚ}
    (hA : ∀ n, (A n).Approximates (f n)) (hR : ∀ n, ‖z - f n‖ ≤ (R n : ℝ))
    (h) (hlim) : (ofTruncation A R h hlim).Approximates z := fun n ↦ (hA n _).widen (hR n)

end CMRationalApprox
end NewmanParity
