module

public import NewmanParity.LZJacobiWindow
public import NewmanParity.LevelOneIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Analytic Euler and Eisenstein jets

The fifth Taylor jet of the Euler factors and the two normalized level-one
Eisenstein series will be used to compute the Fourier coefficients from the
actual theta ratios in the width-one coordinate.
-/

public section

open Filter Topology
open scoped BigOperators

namespace NewmanParity

/-- The fifth jet of a formal power series: two series have the same jet if
and only if their coefficients of degree less than five agree. -/
@[expose] noncomputable def jacobiJet5 (R : Type*) [CommRing R] : PowerSeries R →+*
    PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R) ^ 5} :=
  Ideal.Quotient.mk _

/-- The fifth jet is equivalent to equality through degree four. -/
theorem jacobiJet5_eq_iff {R : Type*} [CommRing R] (f g : PowerSeries R) :
    jacobiJet5 R f = jacobiJet5 R g ↔ ∀ n < 5, f.coeff n = g.coeff n := by
  rw [jacobiJet5, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

@[simp] theorem jacobiJet5_X_pow_five (R : Type*) [CommRing R] :
    (jacobiJet5 R (PowerSeries.X : PowerSeries R)) ^ 5 = 0 := by
  rw [← map_pow, jacobiJet5, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The generalized Euler product at parameter `ζ`, before any eta or
half-integral monomial prefactor. -/
@[expose] noncomputable def jacobiEulerAnalytic (ζ q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - ζ * q ^ (n + 1))

private theorem jacobiEulerAnalytic_hasProd (ζ : ℂ) :
    HasProdLocallyUniformlyOn (fun n q ↦ 1 - ζ * q ^ (n + 1)) (jacobiEulerAnalytic ζ)
      (Metric.ball (0 : ℂ) 1) := by
  unfold jacobiEulerAnalytic
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact Metric.isOpen_ball
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with hN | hN
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
  · obtain ⟨q₀, hq₀, _, hmax⟩ := hcK.exists_sSup_image_eq_and_ge hN
      (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
    have hnorm : ‖q₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK hq₀
    have hsum := (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg _) hnorm)
    refine (hsum.mul_left ‖ζ‖).hasProdUniformlyOn_nat_one_add hcK
      (.of_forall fun n q hq ↦ ?_) (fun _ ↦ by fun_prop)
    simpa only [norm_neg, norm_mul, norm_pow] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax q hq) (n + 1))
        (norm_nonneg ζ)

/-- The generalized Euler product is holomorphic near `q = 0`. -/
theorem analyticAt_jacobiEulerAnalytic (ζ : ℂ) : AnalyticAt ℂ (jacobiEulerAnalytic ζ) 0 := by
  apply (jacobiEulerAnalytic_hasProd ζ).differentiableOn
    (.of_forall fun _ ↦ by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop)) Metric.isOpen_ball |>.analyticAt
  exact Metric.isOpen_ball.mem_nhds (by simp)

private theorem jacobiEulerAnalytic_zero (ζ : ℂ) : jacobiEulerAnalytic ζ 0 = 1 := by
  simp [jacobiEulerAnalytic]

private theorem polynomialTaylor_tendsto {ι : Type*} {l : Filter ι}
    {p : ι → Polynomial ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U)
    (h : TendstoLocallyUniformlyOn (fun i q ↦ (p i).eval q) f l U) (n : ℕ) :
    Tendsto (fun i ↦ (p i).coeff n) l (𝓝 ((complexTaylor f).coeff n)) := by
  have hpoly (p : Polynomial ℂ) (n : ℕ) :
      iteratedDeriv n (fun x ↦ p.eval x) =
        fun x ↦ ((Polynomial.derivative : Polynomial ℂ → Polynomial ℂ)^[n] p).eval x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ']
      funext x
      exact (Polynomial.hasDerivAt _ _).deriv
  have h' : TendstoLocallyUniformlyOn
      (fun i ↦ iteratedDeriv n (fun x ↦ (p i).eval x)) (iteratedDeriv n f) l U := by
    induction n with
    | zero => exact h
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun i ↦ by
        rw [hpoly]
        exact (Polynomial.differentiable _).differentiableOn) hU
  have he (i : ι) : (p i).coeff n =
      iteratedDeriv n (fun x ↦ (p i).eval x) 0 / n.factorial := by
    rw [← Polynomial.coeff_coe, ← complexTaylor_eval, coeff_complexTaylor]
  simp only [coeff_complexTaylor, he]
  exact (h'.tendsto_at h0).div_const _

/-- Through degree four the analytic Euler product is the product of its
first four factors. -/
theorem jacobiEulerAnalytic_jet5 (ζ : ℂ) :
    jacobiJet5 ℂ (complexTaylor (jacobiEulerAnalytic ζ)) =
      jacobiJet5 ℂ (∏ n ∈ Finset.range 4, (1 - PowerSeries.C ζ * PowerSeries.X ^ (n + 1))) := by
  let p (s : Finset ℕ) : Polynomial ℂ :=
    ∏ k ∈ s, (1 - Polynomial.C ζ * Polynomial.X ^ (k + 1))
  have heval (s : Finset ℕ) (q : ℂ) : (p s).eval q = ∏ n ∈ s, (1 - ζ * q ^ (n + 1)) := by
    change (Polynomial.evalRingHom q) (p s) = _
    simp [p, map_prod]
  have hlim : TendstoLocallyUniformlyOn (fun s q ↦ (p s).eval q) (jacobiEulerAnalytic ζ)
      atTop (Metric.ball (0 : ℂ) 1) := by
    simpa only [heval] using hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      (jacobiEulerAnalytic_hasProd ζ)
  let F (s : Finset ℕ) : PowerSeries ℂ :=
    ∏ k ∈ s, (1 - PowerSeries.C ζ * PowerSeries.X ^ (k + 1))
  have hF (s : Finset ℕ) : (p s : PowerSeries ℂ) = F s := by
    change Polynomial.coeToPowerSeries.ringHom (p s) = F s
    simp [p, F, map_prod]
  apply (jacobiJet5_eq_iff _ _).mpr
  intro n hn
  change (complexTaylor (jacobiEulerAnalytic ζ)).coeff n = (F (Finset.range 4)).coeff n
  have hconv : Tendsto (fun s ↦ (F s).coeff n) atTop
      (𝓝 ((complexTaylor (jacobiEulerAnalytic ζ)).coeff n)) := by
    simpa only [← hF, Polynomial.coeff_coe] using
      polynomialTaylor_tendsto Metric.isOpen_ball (by simp) hlim n
  apply tendsto_nhds_unique hconv
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (Finset.range 4)] with s hs
  refine (jacobiJet5_eq_iff _ _).mp ?_ n hn |>.symm
  dsimp only [F]
  rw [map_prod, map_prod, ← Finset.prod_sdiff hs]
  have htail : ∀ k ∈ s \ Finset.range 4,
      jacobiJet5 ℂ (1 - PowerSeries.C ζ * PowerSeries.X ^ (k + 1)) = 1 := by
    intro k hk
    have hk5 : 5 ≤ k + 1 := by
      have := (Finset.mem_sdiff.mp hk).2
      rw [Finset.mem_range] at this
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk5
    rw [map_sub, map_one, map_mul, map_pow, hm, pow_add, jacobiJet5_X_pow_five, zero_mul,
      mul_zero, sub_zero]
  rw [Finset.prod_eq_one htail, one_mul]

section Eisenstein

open UpperHalfPlane EisensteinSeries
open scoped ArithmeticFunction.sigma

/-- The width-one modular expansion is the Taylor series of its cusp function. -/
theorem complexTaylor_cuspFunction (f : ℍ → ℂ) :
    complexTaylor (cuspFunction 1 f) = qExpansion 1 f := by
  ext n
  rw [qExpansion_coeff, coeff_complexTaylor, div_eq_mul_inv, mul_comm]

private theorem coeff_const_mul_X_pow (c : ℂ) (n k : ℕ) :
    (PowerSeries.C c * PowerSeries.X ^ k).coeff n = if n = k then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split <;> simp

/-- The fifth jet of the normalized Eisenstein series of weight four. -/
theorem jacobiE4_jet5 :
    jacobiJet5 ℂ (complexTaylor (cuspFunction 1 ModularForm.E₄)) =
      1 + 240 * (let x := jacobiJet5 ℂ PowerSeries.X; x + 9*x^2 + 28*x^3 + 73*x^4) := by
  let X : PowerSeries ℂ := PowerSeries.X
  have h : 1 + 240 * (let x := jacobiJet5 ℂ X; x + 9*x^2 + 28*x^3 + 73*x^4) =
      jacobiJet5 ℂ (1 + PowerSeries.C 240 * (X + PowerSeries.C 9 * X^2 +
        PowerSeries.C 28 * X^3 + PowerSeries.C 73 * X^4)) := by
    simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
  rw [h, complexTaylor_cuspFunction]
  apply (jacobiJet5_eq_iff _ _).mpr
  intro n hn
  have h' : (1 + PowerSeries.C (R := ℂ) 240 * (X + PowerSeries.C 9 * X^2 +
        PowerSeries.C 28 * X^3 + PowerSeries.C 73 * X^4)) =
      1 + PowerSeries.C 240 * X^1 + PowerSeries.C 2160 * X^2 +
        PowerSeries.C 6720 * X^3 + PowerSeries.C 17520 * X^4 := by
    simp only [map_ofNat]; ring
  rw [h']
  have hc := E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ n
  change (qExpansion 1 ModularForm.E₄).coeff n = _ at hc
  rw [hc]
  simp only [map_add,
    PowerSeries.coeff_one, X, coeff_const_mul_X_pow]
  interval_cases n <;> norm_num [ArithmeticFunction.sigma_apply,
    show (1 : ℕ).divisors = {1} by decide,
    show (2 : ℕ).divisors = {1, 2} by decide,
    show (3 : ℕ).divisors = {1, 3} by decide,
    show (4 : ℕ).divisors = {1, 2, 4} by decide, Finset.sum_insert,
    show bernoulli 4 = -1 / 30 by decide +kernel]

/-- The fifth jet of the normalized Eisenstein series of weight six. -/
theorem jacobiE6_jet5 :
    jacobiJet5 ℂ (complexTaylor (cuspFunction 1 ModularForm.E₆)) =
      1 - 504 * (let x := jacobiJet5 ℂ PowerSeries.X; x + 33*x^2 + 244*x^3 + 1057*x^4) := by
  let X : PowerSeries ℂ := PowerSeries.X
  have h : 1 - 504 * (let x := jacobiJet5 ℂ X; x + 33*x^2 + 244*x^3 + 1057*x^4) =
      jacobiJet5 ℂ (1 - PowerSeries.C 504 * (X + PowerSeries.C 33 * X^2 +
        PowerSeries.C 244 * X^3 + PowerSeries.C 1057 * X^4)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [h, complexTaylor_cuspFunction]
  apply (jacobiJet5_eq_iff _ _).mpr
  intro n hn
  have h' : (1 - PowerSeries.C (R := ℂ) 504 * (X + PowerSeries.C 33 * X^2 +
        PowerSeries.C 244 * X^3 + PowerSeries.C 1057 * X^4)) =
      1 - PowerSeries.C 504 * X^1 - PowerSeries.C 16632 * X^2 -
        PowerSeries.C 122976 * X^3 - PowerSeries.C 532728 * X^4 := by
    simp only [map_ofNat]; ring
  rw [h']
  have hc := E_qExpansion_coeff (k := 6) (by decide) ⟨3, rfl⟩ n
  change (qExpansion 1 ModularForm.E₆).coeff n = _ at hc
  rw [hc]
  simp only [map_sub,
    PowerSeries.coeff_one, X, coeff_const_mul_X_pow]
  interval_cases n <;> norm_num [ArithmeticFunction.sigma_apply,
    show (1 : ℕ).divisors = {1} by decide,
    show (2 : ℕ).divisors = {1, 2} by decide,
    show (3 : ℕ).divisors = {1, 3} by decide,
    show (4 : ℕ).divisors = {1, 2, 4} by decide, Finset.sum_insert,
    show bernoulli 6 = 1 / 42 by decide +kernel]

end Eisenstein

section Taylor

open UpperHalfPlane CongruenceSubgroup

/-- The ring of complex functions analytic at the origin. -/
@[expose] def analyticAtZeroSubring : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' hf hg := hf.add hg
  mul_mem' hf hg := hf.mul hg
  neg_mem' hf := hf.neg

/-- A constant function in the ring of functions analytic at the origin. -/
@[expose] noncomputable def analyticConst (c : ℂ) : analyticAtZeroSubring :=
  ⟨fun _ ↦ c, analyticAt_const⟩

/-- Taylor expansion on the ring of functions analytic at the origin. -/
@[expose] noncomputable def complexTaylorRing : analyticAtZeroSubring →+* PowerSeries ℂ where
  toFun f := complexTaylor f.val
  map_zero' := by
    change complexTaylor (fun _ ↦ 0) = _
    simpa using complexTaylor_eval (0 : Polynomial ℂ)
  map_one' := by
    change complexTaylor (fun _ ↦ 1) = _
    simpa using complexTaylor_eval (1 : Polynomial ℂ)
  map_add' f g := complexTaylor_add f.property g.property
  map_mul' f g := complexTaylor_mul f.property g.property

/-- The Taylor expansion of a constant function is the constant power series. -/
theorem complexTaylorRing_const (c : ℂ) :
    complexTaylorRing (analyticConst c) = PowerSeries.C c := by
  change complexTaylor (fun _ ↦ c) = _
  simpa using complexTaylor_eval (Polynomial.C c)

end Taylor

end NewmanParity
