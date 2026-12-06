module

public import NewmanParity.ThetaTransformation

/-!
# Half-integral weight forms with the theta multiplier

We use the classical definition as functions with the same transformation law as an odd power
of `θ₀`. The weight `r/2` is indexed by its doubled weight `r`. Boundedness at cusps is
independent of the choice of square root of `cz+d`: it can be tested on the fourth power using
the integral weight `2r`. This gives an adapter to Mathlib's integral-weight modular forms.
-/

public section

open UpperHalfPlane ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold

namespace NewmanParity

/-- The weight `r/2` slash action with theta multiplier, used on `Γ₀(4)`. -/
@[expose] noncomputable def halfWeightSlash (r : ℕ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (classicalTheta z / classicalTheta (γ • z)) ^ r * f (γ • z)

/-- Scalar invariance on `Γ₀(N)` with the transformation factor of `θ₀^r`. -/
@[expose] def HalfWeightSlashInvariant (N r : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → halfWeightSlash r γ f = f

/-- Boundedness of a weight `r/2` function at every rational cusp, using the fourth power of its
absolute value after the weight `r/2` normalization. -/
@[expose] def HalfWeightHolomorphicAtCusps (r : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), IsBoundedAtImInfty ((fun z : ℍ ↦ f z ^ 4) ∣[((2 * r : ℕ) : ℤ)] γ)

/-- A bilateral Fourier expansion in `q = exp(2π i z)` on the upper half-plane. -/
@[expose] def HasFourierExpansion (f : ℍ → ℂ) (a : ℤ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℤ ↦ a n * Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z)

/-- The plus condition of Kim for weight `k+1/2` and scalar level `4N`. -/
@[expose] def HasKohnenPlusSupport (N k : ℕ) (a : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, a n ≠ 0 → IsSquare (((-1 : ZMod (4 * N)) ^ k) * (n : ZMod (4 * N)))

/-- The theta normalizing factors telescope under composition of slash operators. -/
theorem halfWeightSlash_mul_matrix (r : ℕ) (γ δ : SL(2, ℤ)) (f : ℍ → ℂ) :
    halfWeightSlash r (γ * δ) f = halfWeightSlash r δ (halfWeightSlash r γ f) := by
  funext z
  simp only [halfWeightSlash, mul_smul, ← mul_assoc, ← mul_pow]
  congr 2
  field_simp [classicalTheta_ne_zero]

/-- On `Γ₀(4)` the fourth power of a theta slash is an ordinary integral-weight slash. -/
theorem halfWeightSlash_pow_four (r : ℕ) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (f : ℍ → ℂ) (z : ℍ) :
    halfWeightSlash r γ f z ^ 4 =
      ((fun w : ℍ ↦ f w ^ 4) ∣[((2 * r : ℕ) : ℤ)] γ) z := by
  rw [halfWeightSlash, mul_pow, ← pow_mul, Nat.mul_comm r 4, pow_mul, div_pow,
    classicalTheta_fourth_transform γ hγ, div_mul_eq_div_div_swap,
    div_self (pow_ne_zero _ (classicalTheta_ne_zero z)), one_div, inv_pow, ← pow_mul,
    SL_slash_apply, zpow_neg, zpow_natCast, mul_comm]

/-- If `M` is divisible by `N`, an invariant form of level `N` is invariant at level `M`. -/
theorem HalfWeightSlashInvariant.mono_level {N M r : ℕ} {f : ℍ → ℂ}
    (hf : HalfWeightSlashInvariant N r f) (hNM : N ∣ M) : HalfWeightSlashInvariant M r f := by
  intro γ hγ
  apply hf γ
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (by exact_mod_cast hNM) hγ

/-- Addition preserves the transformation law for the same half-integral weight. -/
theorem HalfWeightSlashInvariant.add {N r : ℕ} {f g : ℍ → ℂ}
    (hf : HalfWeightSlashInvariant N r f) (hg : HalfWeightSlashInvariant N r g) :
    HalfWeightSlashInvariant N r (f + g) := by
  intro γ hγ
  funext z
  simp only [halfWeightSlash, Pi.add_apply, mul_add] at ⊢
  rw [← halfWeightSlash, ← halfWeightSlash, hf γ hγ, hg γ hγ]

/-- Subtraction preserves the transformation law for the same half-integral weight. -/
theorem HalfWeightSlashInvariant.sub {N r : ℕ} {f g : ℍ → ℂ}
    (hf : HalfWeightSlashInvariant N r f) (hg : HalfWeightSlashInvariant N r g) :
    HalfWeightSlashInvariant N r (f - g) := by
  intro γ hγ
  funext z
  simp only [halfWeightSlash, Pi.sub_apply, mul_sub] at ⊢
  rw [← halfWeightSlash, ← halfWeightSlash, hf γ hγ, hg γ hγ]

/-- A power of the theta function has its own theta multiplier. -/
theorem classicalTheta_pow_halfWeightSlashInvariant (N r : ℕ) :
    HalfWeightSlashInvariant N r (fun z : ℍ ↦ classicalTheta z ^ r) := by
  intro γ _
  funext z
  rw [halfWeightSlash, ← mul_pow, div_mul_cancel₀ _ (classicalTheta_ne_zero _)]

/-- The fourth power of a holomorphic half-integral-weight form, bundled as a Mathlib modular
form. No statements about traces or Fourier coefficients are required for this conversion. -/
@[expose] noncomputable def halfWeightFourthModularForm {N r : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hN : 4 ∣ N) (hhol : MDiff f) (hslash : HalfWeightSlashInvariant N r f)
    (hcusps : HalfWeightHolomorphicAtCusps r f) :
    ModularForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) (2 * r : ℕ) where
  toFun z := f z ^ 4
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
    change (fun z : ℍ ↦ f z ^ 4) ∣[((2 * r : ℕ) : ℤ)] (γ : GL (Fin 2) ℝ) = _
    rw [← ModularForm.SL_slash]
    have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
      exact dvd_trans (by exact_mod_cast hN) hγ
    funext z
    rw [← halfWeightSlash_pow_four r γ hγ4 f z, hslash γ hγ]
  holo' := hhol.pow 4
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hcusps γ

/-- The Mathlib adapter leaves the pointwise fourth power unchanged. -/
@[simp] theorem halfWeightFourthModularForm_apply {N r : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hN : 4 ∣ N) (hhol : MDiff f) (hslash : HalfWeightSlashInvariant N r f)
    (hcusps : HalfWeightHolomorphicAtCusps r f) (z : ℍ) :
    halfWeightFourthModularForm hN hhol hslash hcusps z = f z ^ 4 := rfl

/-- Branch-independent absolute values at a rational cusp can be computed using the principal
complex logarithm to choose a pointwise branch of the weight factor. This auxiliary slash is
not asserted to be an action of `SL(2,ℤ)`. -/
@[expose] noncomputable def halfWeightCuspNormalize (r : ℕ) (γ : SL(2, ℤ))
    (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  f (γ • z) * denom γ z ^ (-(r : ℂ) / 2)

/-- The fourth power is independent of the cusp branch and is the weight-`2r` slash. -/
theorem halfWeightCuspNormalize_pow_four (r : ℕ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) (z : ℍ) :
    halfWeightCuspNormalize r γ f z ^ 4 =
      ((fun w : ℍ ↦ f w ^ 4) ∣[((2 * r : ℕ) : ℤ)] γ) z := by
  rw [halfWeightCuspNormalize, mul_pow, ← Complex.cpow_mul_nat, SL_slash_apply]
  rw [show -(r : ℂ) / 2 * (4 : ℕ) = ((-((2 * r : ℕ) : ℤ)) : ℂ) by push_cast; ring]
  congr 1
  simpa only [Int.cast_neg] using Complex.cpow_intCast (denom γ z) (-((2 * r : ℕ) : ℤ))

private theorem isBoundedAtImInfty_pow_four_iff (f : ℍ → ℂ) :
    IsBoundedAtImInfty (fun z ↦ f z ^ 4) ↔ IsBoundedAtImInfty f := by
  simp only [isBoundedAtImInfty_iff, norm_pow]
  constructor
  · rintro ⟨M, A, h⟩
    refine ⟨max 1 M, A, fun z hz ↦ ?_⟩
    by_cases hz₁ : ‖f z‖ ≤ 1
    · exact hz₁.trans (le_max_left _ _)
    · have hp : ‖f z‖ ≤ ‖f z‖ ^ 4 := by
        simpa only [pow_one] using pow_le_pow_right₀ (le_of_not_ge hz₁) (by decide : 1 ≤ 4)
      exact hp.trans ((h z hz).trans (le_max_right _ _))
  · rintro ⟨M, A, h⟩
    refine ⟨(max 0 M) ^ 4, A, fun z hz ↦ ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((h z hz).trans (le_max_right _ _)) _

/-- The fourth-power test is equivalent to boundedness of the normalized half-weight function. -/
theorem halfWeightHolomorphicAtCusps_iff (r : ℕ) (f : ℍ → ℂ) :
    HalfWeightHolomorphicAtCusps r f ↔
      ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (halfWeightCuspNormalize r γ f) := by
  unfold HalfWeightHolomorphicAtCusps
  refine forall_congr' fun γ ↦ ?_
  rw [← funext (halfWeightCuspNormalize_pow_four r γ f), isBoundedAtImInfty_pow_four_iff]

/-- Subtraction of two functions regular at all cusps of the same weight preserves regularity. -/
theorem HalfWeightHolomorphicAtCusps.sub {r : ℕ} {f g : ℍ → ℂ}
    (hf : HalfWeightHolomorphicAtCusps r f) (hg : HalfWeightHolomorphicAtCusps r g) :
    HalfWeightHolomorphicAtCusps r (f - g) := by
  rw [halfWeightHolomorphicAtCusps_iff] at hf hg ⊢
  intro γ
  have h_eq : halfWeightCuspNormalize r γ (f - g) =
      halfWeightCuspNormalize r γ f - halfWeightCuspNormalize r γ g := by
    funext z
    simp only [halfWeightCuspNormalize, Pi.sub_apply, sub_mul]
  rw [h_eq]
  exact (hf γ).sub (hg γ)

/-- Multiplication by an integral-weight slash-invariant function of weight `2s` raises the
half-integral weight by `2s` without changing the theta character. -/
theorem HalfWeightSlashInvariant.mul_integralEven {N r s : ℕ} {f g : ℍ → ℂ}
    (hN : 4 ∣ N) (hf : HalfWeightSlashInvariant N r f)
    (hg : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → g ∣[((2 * s : ℕ) : ℤ)] γ = g) :
    HalfWeightSlashInvariant N (r + 4 * s) (f * g) := by
  intro γ hγ
  have hγ4 : γ ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact dvd_trans (by exact_mod_cast hN) hγ
  funext z
  have h₀ : (classicalTheta z / classicalTheta (γ • z)) ^ 4 =
      (denom γ z ^ (2 : ℕ))⁻¹ := by
    rw [div_pow, classicalTheta_fourth_transform γ hγ4, div_mul_eq_div_div_swap,
      div_self (pow_ne_zero _ (classicalTheta_ne_zero z)), one_div]
  have h₁ := congrFun (hf γ hγ) z
  have h₂ := congrFun (hg γ hγ) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at h₂
  calc
    halfWeightSlash (r + 4 * s) γ (f * g) z =
        halfWeightSlash r γ f z * (g (γ • z) * (denom γ z ^ (2 * s : ℕ))⁻¹) := by
      rw [halfWeightSlash, halfWeightSlash, pow_add, pow_mul _ 4 s, h₀, inv_pow, ← pow_mul,
        Pi.mul_apply]
      ring
    _ = (f * g) z := by rw [h₁, h₂]; rfl

end NewmanParity
