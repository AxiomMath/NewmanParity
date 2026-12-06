import NewmanParity.CMEndomorphismCharacteristic

/-!
# Maximality of the specialized CM action

In the commutative geometric endomorphism ring, apply the integral
characteristic equation to φ and to ω+φ. Subtraction shows that a nonzero
quadratic-order element (its ω-coordinate is two) multiplies φ into the
image order. The corresponding quotient in the quadratic number field
is still integral, so it belongs to the full ring of integers. Cancellation
in the geometric endomorphism ring proves that φ was already in the image.
-/

open IsLocalRing WeierstrassCurve Polynomial
open scoped PeriodPair

namespace NewmanParity

section Ordinary

variable {k : Type*} [Field k] [IsAlgClosed k] [CharP k 2] [DecidableEq k]

private theorem ordinary_cmOrder_surjective {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) (a : k) (ha : a ≠ 0)
    [(twoReductionModel a).IsElliptic]
    (ρ : CMOrder D →+* rationalEndSubring k (twoReductionModel a))
    (hρ : Function.Injective ρ) : Function.Surjective ρ := by
  let S := rationalEndSubring k (twoReductionModel a)
  let : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := twoReductionModel_rationalEndSubring_mul_comm a ha }
  intro φ
  let θ : S := ρ QuadraticAlgebra.omega
  have hω : (QuadraticAlgebra.omega : CMOrder D) * QuadraticAlgebra.omega -
      QuadraticAlgebra.omega + (cmShift D : CMOrder D) = 0 := by
    ext <;> simp
  have hθ : θ * θ - θ + (cmShift D : S) = 0 := by
    simpa only [θ, map_sub, map_add, map_mul, map_natCast, map_zero] using congrArg ρ hω
  obtain ⟨t, n, hφ⟩ := twoReductionModel_rationalEndSubring_charpoly a ha φ
  obtain ⟨s, m, hθφ⟩ := twoReductionModel_rationalEndSubring_charpoly a ha (θ + φ)
  let b : CMOrder D := 2 * QuadraticAlgebra.omega - ((s - t : ℤ) : CMOrder D)
  let c : CMOrder D := ((s - 1 : ℤ) : CMOrder D) * QuadraticAlgebra.omega +
    (↑((cmShift D : ℤ) + n - m) : CMOrder D)
  have hb : b ≠ 0 := by
    intro h
    have h' := congrArg QuadraticAlgebra.im h
    norm_num [b, show (2 : CMOrder D).re = 2 from rfl,
      show (2 : CMOrder D).im = 0 from rfl] at h'
  have hbc : ρ b * φ = ρ c := by
    simp only [b, c, map_sub, map_add, map_mul, map_intCast, map_ofNat]
    change (2 * θ - ((s - t : ℤ) : S)) * φ =
      ((s - 1 : ℤ) : S) * θ + (↑((cmShift D : ℤ) + n - m) : S)
    push_cast
    linear_combination hθφ - hθ - hφ
  have hScaled : c * c - (t : CMOrder D) * c * b + (n : CMOrder D) * b * b = 0 := by
    apply hρ
    simp only [map_sub, map_add, map_mul, map_intCast, map_zero]
    rw [← hbc]
    linear_combination (ρ b)^2 * hφ
  let I := NumberField.RingOfIntegers (CMField D)
  let e := cmOrderEquivRingOfIntegers D hD hsq
  let f : CMOrder D →+* CMField D := (algebraMap I (CMField D)).comp e.toRingHom
  have hfb : f b ≠ 0 := by
    intro h
    apply hb (e.injective (Subtype.ext ?_))
    exact h.trans (congrArg (fun q : I ↦ (q : CMField D)) (map_zero e)).symm
  let x : CMField D := f c / f b
  have hxb : x * f b = f c := div_mul_cancel₀ _ hfb
  have hpoly : x * x - (t : CMField D) * x + (n : CMField D) = 0 := by
    have hscaled : f c * f c - (t : CMField D) * f c * f b +
        (n : CMField D) * f b * f b = 0 := by
      simpa only [map_add, map_sub, map_mul, map_intCast, map_zero] using congrArg f hScaled
    have hprod : (f b)^2 * (x * x - (t : CMField D) * x + (n : CMField D)) = 0 := by
      rw [← hxb] at hscaled
      linear_combination hscaled
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ hfb)
  have hx : IsIntegral ℤ x := by
    refine ⟨X^2 - C t * X + C n, by monicity!, ?_⟩
    have hcast (i : ℤ) : algebraMap ℤ (CMField D) i = (i : CMField D) := by
      simpa only [Int.cast_id] using (map_intCast (algebraMap ℤ (CMField D)) i)
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, pow_two,
      hcast] using hpoly
  let y : I := ⟨x, hx⟩
  let z : CMOrder D := e.symm y
  have hz : f z = x := by
    change ((e (e.symm y) : I) : CMField D) = x
    exact congrArg (fun q : I ↦ (q : CMField D)) (e.apply_symm_apply y)
  have hcz : b * z = c := by
    apply e.injective
    apply Subtype.ext
    change f (b * z) = f c
    rw [map_mul, hz, mul_comm, hxb]
  have h0 : ρ b * (ρ z - φ) = 0 := by rw [mul_sub, ← map_mul, hcz, hbc, sub_self]
  refine ⟨z, sub_eq_zero.mp ?_⟩
  refine ((rationalEndSubring_mul_eq_zero _ _ _).mp h0).resolve_left ?_
  exact fun h ↦ hb (hρ (h.trans (map_zero ρ).symm))

private theorem ordinary_cmOrder_surjective_of_model {D : ℕ}
    (hD : D % 24 = 23) (hsq : Squarefree D) (a : k) (ha : a ≠ 0)
    (R : WeierstrassCurve k) [R.IsElliptic] (hR : R = twoReductionModel a)
    (ρ : CMOrder D →+* rationalEndSubring k R) (hρ : Function.Injective ρ) :
    Function.Surjective ρ := by
  subst R
  exact ordinary_cmOrder_surjective hD hsq a ha ρ hρ

end Ordinary

open scoped Classical in
/-- On the ordinary residue model at the chosen place above two, the full CM
order is the entire geometric rational endomorphism ring. Under this
isomorphism multiplication by the analytic generator reduces to the actual
endomorphism corresponding to the same generator. -/
theorem PositiveCMForm.exists_cmOrder_equiv_rationalEndSubring {D : ℕ} (Q : PositiveCMForm D)
    (hd : 0 < D) (hD : D % 24 = 23) (hsq : Squarefree D) :
    let L := PeriodPair.ofTau (Q.point hd)
    let A := complexTwoValuationSubring
    ∃ a : integralClosure ℤ ℂ,
      let W := twoReductionModel (complexIntegralToValuationSubring A a)
      let V := W.map A.subtype
      let R := W.map (residue A)
      ∃ (hΔ : R.Δ ≠ 0) (_ : R.IsElliptic),
        R.j = cmClassJResidue hD hsq (Q.idealClass hd hD hsq) ∧
        residue A W.a₁ ≠ 0 ∧
        ∃ (γ : VariableChange ℂ) (hγ : γ • L.weierstrassCurve = V)
          (e : L.weierstrassCurve.toAffine.Point ≃+ V.toAffine.Point)
          (ρ : CMOrder D ≃+* rationalEndSubring ComplexTwoResidue R),
          (∀ P, e P = (Affine.Point.equivOfVariableChangeEq hγ).symm P) ∧
          ∀ w : ℂ, (ρ QuadraticAlgebra.omega).val (reduceHom hΔ (e (cmUniformization L w))) =
            reduceHom hΔ
              (e (cmUniformization L (cmComplexEmbedding D QuadraticAlgebra.omega * w))) := by
  let A := complexTwoValuationSubring
  obtain ⟨a, hΔ, hRi, hR, γ, hγ, e, ρ, he, hρ, hω⟩ :=
    Q.exists_injective_cmOrder_to_rationalEndSubring hd hD hsq
  let W := twoReductionModel (complexIntegralToValuationSubring A a)
  let R := W.map (residue A)
  let b := residue A (complexIntegralToValuationSubring A a)
  have hmodel : R = twoReductionModel b := by ext <;> simp [R, W, b, twoReductionModel]
  let : R.IsElliptic := hRi
  let : IsAlgClosed ComplexTwoResidue := complexTwoResidue_isAlgClosed
  have hb : b ≠ 0 := by
    intro hz
    have hc : R.c₄ = 0 := by rw [hmodel, hz, twoReductionModel_c₄]; ring
    have hj : R.j = 0 := by rw [WeierstrassCurve.j_eq, hc]; simp
    exact cmClassJResidue_ne_zero hd hD hsq (Q.idealClass hd hD hsq) (hR.symm.trans hj)
  have hsurj := ordinary_cmOrder_surjective_of_model hD hsq b hb R hmodel ρ hρ
  exact ⟨a, hΔ, hRi, hR, hb, γ, hγ, e, RingEquiv.ofBijective ρ ⟨hρ, hsurj⟩, he, hω⟩

end NewmanParity
