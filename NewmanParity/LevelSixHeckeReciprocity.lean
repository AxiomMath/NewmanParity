module

public import NewmanParity.LevelSixHeckeFormContent
public import NewmanParity.LevelSixDeterminantHecke
import NewmanParity.LevelSixStabilizers
import all NewmanParity.LevelSixDiagonalInvariance
import all NewmanParity.LevelSixHeckeForms
import all NewmanParity.LevelSixHeckeFormContent

/-!
# Reversing actual prime correspondences on CM forms

After rebasing both endpoints by ordinary level-six changes of coordinates,
the integral adjugate reverses the correspondence. An actual reverse
matrix recovers the source form after dividing its coefficients by `p²`.
-/

public section

open Matrix UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

private abbrev Γ := CongruenceSubgroup.Gamma0 6
private abbrev gmat (g : Γ) : Matrix (Fin 2) (Fin 2) ℤ := g.val

/-- The ordinary orbit relation is induced by genuine determinant-one substitutions. -/
theorem levelSixOrientedCMOrbit_mk_eq_iff {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q R : LevelSixOrientedCMForm d β) :
    (Quotient.mk _ Q : LevelSixOrientedCMOrbit hd β) = Quotient.mk _ R ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, Q.val = R.val.gammaTransform hd g := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbitRel_iff hd β Q R).mp (Quotient.exact h)
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff g.val).mp g.property
    refine ⟨γ, LevelSixCMForm.point_injective hd ?_⟩
    rw [LevelSixCMForm.point_gammaTransform, ← levelSixGammaPerm_apply, hγ, hg]
  · rintro ⟨γ, hγ⟩
    apply Quotient.sound
    apply (levelSixOrientedCMOrbitRel_iff hd β Q R).mpr
    refine ⟨⟨levelSixGammaPerm γ, (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩, ?_⟩
    rw [levelSixGammaPerm_apply, hγ, LevelSixCMForm.point_gammaTransform]

private theorem gamma_same_image_matrix {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g h : Γ) (he : Q.gammaTransform hd g = Q.gammaTransform hd h) :
    gmat g = gmat h ∨ gmat g = -gmat h := by
  let u := h⁻¹ * g
  have hr := congrArg (LevelSixCMForm.point hd) he
  rw [LevelSixCMForm.point_gammaTransform, LevelSixCMForm.point_gammaTransform,
    ← levelSixGammaPerm_apply, ← levelSixGammaPerm_apply] at hr
  have hu : levelSixGammaPerm u (Q.point hd) = Q.point hd := by
    rw [show u = h⁻¹ * g from rfl, map_mul, Equiv.Perm.mul_apply, hr, map_inv]
    exact Equiv.symm_apply_apply _ _
  have hmul : gmat h * gmat u = gmat g := by
    change gmat h * gmat (h⁻¹ * g) = gmat g
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]
  rcases levelSixGammaVal_eq_one_or_neg_of_fix u _ hu with hU | hU
  · left
    exact hmul.symm.trans (by rw [show gmat u = (1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg (fun A : SL(2, ℤ) ↦ (A : Matrix (Fin 2) (Fin 2) ℤ)) hU, Matrix.mul_one])
  · right
    exact hmul.symm.trans (by rw [show gmat u = -(1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg (fun A : SL(2, ℤ) ↦ (A : Matrix (Fin 2) (Fin 2) ℤ)) hU, Matrix.mul_neg,
      Matrix.mul_one])

private theorem reverse_matrix_identity {p : ℕ} (g k : Γ) (M N : LevelSixDeterminantMatrix p)
    (h : N.matrix = gmat k * (M.matrix.adjugate * gmat g)) :
    M.matrix = gmat g * (N.matrix.adjugate * gmat k) := by
  rw [h, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp only [Fintype.card_fin, show (2 : ℕ) - 2 = 0 by decide, pow_zero, one_smul]
  calc
    M.matrix = (gmat g * (gmat g).adjugate) * M.matrix * ((gmat k).adjugate * gmat k) := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul, g.val.det_coe, k.val.det_coe]
      simp only [one_smul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem levelSixOrientedCMReverseCoeff {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (Q : LevelSixCMForm d) (R : LevelSixCMForm (d * p ^ 2)) (M N : LevelSixDeterminantMatrix p)
    (g k : Γ) (hN : N.matrix = gmat k * (M.matrix.adjugate * gmat g))
    (hR : Q.detTransform hd hp M = R.gammaTransform (Nat.mul_pos hd (pow_pos hp 2)) g) :
    R.toPositiveCMForm.coefficients.substitute N.matrix.adjugate =
      (Q.gammaTransform hd k).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) := by
  have he : R.toPositiveCMForm.coefficients.substitute (gmat g).adjugate =
      (Q.detTransform hd hp M).toPositiveCMForm.coefficients := by
    rw [hR, LevelSixCMForm.coefficients_gammaTransform]
  rw [hN, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp only [Fintype.card_fin, show (2 : ℕ) - 2 = 0 by decide, pow_zero, one_smul]
  rw [← CMFormCoefficients.substitute_mul, ← CMFormCoefficients.substitute_mul, he,
    LevelSixCMForm.detTransform_substitute_matrix, CMFormCoefficients.substitute_scale,
    LevelSixCMForm.coefficients_gammaTransform]

private theorem levelSixOrientedCMForwardOfReverse {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (Q : LevelSixCMForm d) (R : LevelSixCMForm (d * p ^ 2)) (M N : LevelSixDeterminantMatrix p)
    (g k : Γ) (hM : M.matrix = gmat g * (N.matrix.adjugate * gmat k))
    (hQ : R.toPositiveCMForm.coefficients.substitute N.matrix.adjugate =
      (Q.gammaTransform hd k).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2)) :
    Q.detTransform hd hp M = R.gammaTransform (Nat.mul_pos hd (pow_pos hp 2)) g := by
  apply LevelSixCMForm.coefficients_injective
  dsimp only
  have hs : ∀ Q : CMFormCoefficients ℤ,
      (Q.substitute M.matrix).substitute M.matrix.adjugate = Q.scale ((p : ℤ) ^ 2) := by
    intro Q
    rw [CMFormCoefficients.substitute_mul, Matrix.mul_adjugate, M.determinant,
      CMFormCoefficients.substitute_smul_one]
  have hInj : Function.Injective (fun Q : CMFormCoefficients ℤ ↦ Q.substitute M.matrix) := by
    intro A B h
    apply CMFormCoefficients.scale_injective (s := (p : ℤ) ^ 2)
      (pow_ne_zero _ (by exact_mod_cast hp.ne'))
    change A.scale ((p : ℤ) ^ 2) = B.scale ((p : ℤ) ^ 2)
    change A.substitute M.matrix = B.substitute M.matrix at h
    rw [← hs A, ← hs B, h]
  apply hInj
  change (Q.detTransform hd hp M).toPositiveCMForm.coefficients.substitute M.matrix =
    (R.gammaTransform _ g).toPositiveCMForm.coefficients.substitute M.matrix
  rw [LevelSixCMForm.detTransform_substitute_matrix,
    LevelSixCMForm.coefficients_gammaTransform, CMFormCoefficients.substitute_mul]
  have haux : (gmat g).adjugate * M.matrix = N.matrix.adjugate * gmat k := by
    rw [hM, ← Matrix.mul_assoc, Matrix.adjugate_mul, g.val.det_coe, one_smul, Matrix.one_mul]
  rw [haux, ← CMFormCoefficients.substitute_mul, hQ, CMFormCoefficients.substitute_scale,
    LevelSixCMForm.coefficients_gammaTransform, CMFormCoefficients.substitute_mul,
    Matrix.adjugate_mul, k.val.det_coe, CMFormCoefficients.substitute_smul_one, one_pow]
  have hOne (Q : CMFormCoefficients ℤ) : Q.scale 1 = Q := by ext <;> simp [CMFormCoefficients.scale]
  rw [hOne]

private def gammaMinusOne : Γ :=
  ⟨-1, CongruenceSubgroup.Gamma0_mem.mpr (by decide)⟩

private theorem rebaseCoset_exists {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6) (g : Γ)
    (M : LevelSixDeterminantMatrix p) :
    ∃ (t : Option (ZMod p)) (k : Γ), (levelSixHeckePrimeRepresentative p t).matrix =
      gmat k * (M.matrix.adjugate * gmat g) := by
  let B := gammaRightMultiply g M.adj
  let e := levelSixHeckePrimeCosetEquiv hp hc
  obtain ⟨t, ht⟩ := e.surjective (Quotient.mk'' B)
  change levelSixHeckePrimeCosetEquiv hp hc t = _ at ht
  rw [levelSixHeckePrimeCosetEquiv_apply] at ht
  have h := Quotient.exact ht
  change ∃ k : Γ, k • B = levelSixHeckePrimeRepresentative p t at h
  obtain ⟨k, hk⟩ := h
  refine ⟨t, k, ?_⟩
  rw [← hk, B.smul_matrix]
  rfl

private theorem rebaseCoset_unique {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (M : LevelSixDeterminantMatrix p) {g g' : Γ} (hgg : gmat g = gmat g' ∨ gmat g = -gmat g')
    {t t' : Option (ZMod p)} (k k' : Γ)
    (ht : (levelSixHeckePrimeRepresentative p t).matrix = gmat k * (M.matrix.adjugate * gmat g))
    (ht' : (levelSixHeckePrimeRepresentative p t').matrix = gmat k' * (M.matrix.adjugate * gmat g')) :
    t = t' := by
  let A := gammaRightMultiply g M.adj
  let A' := gammaRightMultiply g' M.adj
  let e := levelSixHeckePrimeCosetEquiv hp hc
  have hA : e t = Quotient.mk'' A := by
    change levelSixHeckePrimeCosetEquiv hp hc t = _
    rw [levelSixHeckePrimeCosetEquiv_apply]
    exact Quotient.sound ⟨k, LevelSixDeterminantMatrix.ext ht.symm⟩
  have hA' : e t' = Quotient.mk'' A' := by
    change levelSixHeckePrimeCosetEquiv hp hc t' = _
    rw [levelSixHeckePrimeCosetEquiv_apply]
    exact Quotient.sound ⟨k', LevelSixDeterminantMatrix.ext ht'.symm⟩
  apply e.injective
  rw [hA, hA']
  rcases hgg with h | h
  · congr 1
    apply LevelSixDeterminantMatrix.ext
    change M.matrix.adjugate * gmat g = M.matrix.adjugate * gmat g'
    rw [h]
  · apply Quotient.sound
    refine ⟨gammaMinusOne, LevelSixDeterminantMatrix.ext ?_⟩
    rw [A'.smul_matrix]
    change (-1 : Matrix (Fin 2) (Fin 2) ℤ) * (M.matrix.adjugate * gmat g') =
      M.matrix.adjugate * gmat g
    rw [h, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]

private theorem zmod_twelve_sq_eq_one_of_coprime {n : ℕ} (hc : n.Coprime 6) :
    (n : ZMod 12) ^ 2 = 1 := by
  have h₀ := (Nat.mod_modEq n 12).of_dvd (show 6 ∣ 12 by decide)
  have h₁ : (n % 12).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, h₀.gcd_eq]
    exact hc
  have h₂ : ∀ a : ZMod 12, a.val.Coprime 6 → a ^ 2 = 1 := by decide
  exact h₂ (n : ZMod 12) (by simpa only [ZMod.val_natCast] using h₁)

private def castForm {d e : ℕ} (h : d = e) (Q : LevelSixCMForm d) : LevelSixCMForm e := h ▸ Q

private theorem castForm_coefficients {d e : ℕ} (h : d = e) (Q : LevelSixCMForm d) :
    (castForm h Q).toPositiveCMForm.coefficients = Q.toPositiveCMForm.coefficients := by
  subst e
  rfl

private def primeReverseForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) : LevelSixCMForm d := by
  let A := R.detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  let B := castForm (show (d * p ^ 2) * p ^ 2 = d * (p ^ 2) ^ 2 by ring) A
  refine B.factorContent (pow_pos hp.pos 2) (hc.pow_left 2) ?_
  rw [castForm_coefficients, LevelSixCMForm.detTransform_coefficients, Nat.cast_pow]
  exact ht

private theorem primeReverseForm_coefficients {d p : ℕ}
    (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) :
    R.toPositiveCMForm.coefficients.substitute (levelSixHeckePrimeRepresentative p t).matrix.adjugate =
      (primeReverseForm hd hp hc R t ht).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) := by
  unfold primeReverseForm
  rw [← Nat.cast_pow, ← LevelSixCMForm.coefficients_scaleContent (s := p ^ 2) (pow_pos hp.pos 2),
    LevelSixCMForm.scaleContent_factorContent, castForm_coefficients,
    LevelSixCMForm.detTransform_coefficients]

private theorem primeReverseForm_orientation {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) {β : ZMod 12} (R : LevelSixCMForm (d * p ^ 2))
    (hR : R.orientation = (p : ZMod 12) * β) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) :
    (primeReverseForm hd hp hc R t ht).orientation = β := by
  let S := R.detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  have hS := R.orientation_detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  change S.orientation = _ at hS
  rw [hR, ← mul_assoc, ← pow_two, zmod_twelve_sq_eq_one_of_coprime hc, one_mul] at hS
  have hCoeff := primeReverseForm_coefficients hd hp hc R t ht
  rw [← R.detTransform_coefficients (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)] at hCoeff
  have hb := congrArg (fun C : CMFormCoefficients ℤ ↦ (C.b : ZMod 12)) hCoeff
  change S.orientation = (((p : ℤ) ^ 2 * (primeReverseForm hd hp hc R t ht).b : ℤ) : ZMod 12) at hb
  push_cast at hb
  rw [zmod_twelve_sq_eq_one_of_coprime hc, one_mul] at hb
  exact hb.symm.trans hS

/-- The finite reverse fibre above a specified oriented CM orbit, computed
at its chosen representative. Every index is an actual integral reverse matrix. -/
@[expose] def LevelSixHeckePrimeReverseFiber {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    {β : ZMod 12} (y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2))
      ((p : ZMod 12) * β)) :=
  {t : Option (ZMod p) // (Quotient.out y).val.toPositiveCMForm.coefficients.primeReverseAdmissible t}

private abbrev Source {d p : ℕ} (hd : 0 < d) (β : ZMod 12) :=
  LevelSixOrientedCMOrbit hd β × Option (ZMod p)

private abbrev Target {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (β : ZMod 12) :=
  (y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) ×
    LevelSixHeckePrimeReverseFiber hd hp (β := β) y

private def forwardOrientedForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) (t : Option (ZMod p)) :
    LevelSixOrientedCMForm (d * p ^ 2) ((p : ZMod 12) * β) :=
  ⟨Q.val.detTransform hd hp.pos (levelSixHeckePrimeRepresentative p t),
    (Q.val.orientation_detTransform hd hp.pos _).trans (congrArg (_ * ·) Q.property)⟩

private def Reversal {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    (x : Source (p := p) hd β) (y : Target hd hp β) : Prop :=
  ∃ g k : Γ,
    (forwardOrientedForm hd hp (Quotient.out x.1) x.2).val =
      (Quotient.out y.1).val.gammaTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) g ∧
    (levelSixHeckePrimeRepresentative p y.2.val).matrix =
      gmat k * ((levelSixHeckePrimeRepresentative p x.2).matrix.adjugate * gmat g)

private theorem source_mk_target {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    {x : Source (p := p) hd β} {y : Target hd hp β} (h : Reversal hd hp x y) :
    (Quotient.mk _ (forwardOrientedForm hd hp (Quotient.out x.1) x.2) :
      LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) = y.1 := by
  obtain ⟨g, _, hg, _⟩ := h
  rw [← Quotient.out_eq y.1]
  exact (levelSixOrientedCMOrbit_mk_eq_iff _ _ _).mpr ⟨g, hg⟩

private theorem reversal_right_exists {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (x : Source (p := p) hd β) : ∃ y : Target hd hp β, Reversal hd hp x y := by
  let Q := Quotient.out x.1
  let M := levelSixHeckePrimeRepresentative p x.2
  let R := forwardOrientedForm hd hp Q x.2
  let hd' := Nat.mul_pos hd (pow_pos hp.pos 2)
  let y : LevelSixOrientedCMOrbit hd' ((p : ZMod 12) * β) := Quotient.mk _ R
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd' R (Quotient.out y)).mp
    (Quotient.out_eq y).symm
  obtain ⟨t, k, ht⟩ := rebaseCoset_exists hp hc g M
  have h := levelSixOrientedCMReverseCoeff hd hp.pos Q.val (Quotient.out y).val M
    (levelSixHeckePrimeRepresentative p t) g k ht hg
  have hAd : (Quotient.out y).val.toPositiveCMForm.coefficients.primeReverseAdmissible t := by
    unfold CMFormCoefficients.primeReverseAdmissible
    rw [h]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  exact ⟨⟨y, ⟨t, hAd⟩⟩, g, k, hg, ht⟩

private theorem reversal_right_unique {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x : Source (p := p) hd β} {y y' : Target hd hp β}
    (h : Reversal hd hp x y) (h' : Reversal hd hp x y') : y = y' := by
  obtain ⟨y, j⟩ := y
  obtain ⟨y', j'⟩ := y'
  have he : y = y' := (source_mk_target hd hp h).symm.trans (source_mk_target hd hp h')
  subst y'
  obtain ⟨g, k, hg, hk⟩ := h
  obtain ⟨g', k', hg', hk'⟩ := h'
  have hgg := gamma_same_image_matrix _ (Quotient.out y).val g g' (hg.symm.trans hg')
  have hjj := rebaseCoset_unique hp hc (levelSixHeckePrimeRepresentative p x.2) hgg k k' hk hk'
  have hJJ : j = j' := Subtype.ext hjj
  subst j'
  rfl

private noncomputable def reverseOrientedForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (y : Target hd hp β) : LevelSixOrientedCMForm d β :=
  ⟨primeReverseForm hd hp hc (Quotient.out y.1).val y.2.val y.2.property,
    primeReverseForm_orientation hd hp hc (Quotient.out y.1).val (Quotient.out y.1).property
      y.2.val y.2.property⟩

private theorem reversal_reverse_eq {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x : Source (p := p) hd β} {y : Target hd hp β} (h : Reversal hd hp x y) :
    ∃ g k : Γ,
      (reverseOrientedForm hd hp hc y).val = (Quotient.out x.1).val.gammaTransform hd k ∧
      (levelSixHeckePrimeRepresentative p x.2).matrix =
        gmat g * ((levelSixHeckePrimeRepresentative p y.2.val).matrix.adjugate * gmat k) := by
  obtain ⟨g, k, hg, hk⟩ := h
  refine ⟨g, k, ?_, reverse_matrix_identity g k _ _ hk⟩
  apply LevelSixCMForm.coefficients_injective
  apply CMFormCoefficients.scale_injective (s := (p : ℤ) ^ 2)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  change (primeReverseForm hd hp hc (Quotient.out y.1).val y.2.val
    y.2.property).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) = _
  rw [← primeReverseForm_coefficients]
  exact levelSixOrientedCMReverseCoeff hd hp.pos (Quotient.out x.1).val (Quotient.out y.1).val
    (levelSixHeckePrimeRepresentative p x.2) (levelSixHeckePrimeRepresentative p y.2.val) g k hk hg

private theorem reversal_left_exists {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (y : Target hd hp β) : ∃ x : Source (p := p) hd β, Reversal hd hp x y := by
  let Q := reverseOrientedForm hd hp hc y
  let R := Quotient.out y.1
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  let N := levelSixHeckePrimeRepresentative p y.2.val
  obtain ⟨k, hk⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd Q (Quotient.out x)).mp
    (Quotient.out_eq x).symm
  obtain ⟨t, g, ht⟩ := rebaseCoset_exists hp hc k N
  refine ⟨(x, t), g, k, ?_, reverse_matrix_identity k g N _ ht⟩
  apply levelSixOrientedCMForwardOfReverse hd hp.pos (Quotient.out x).val R.val _ N g k ht
  rw [← hk]
  exact primeReverseForm_coefficients hd hp hc R.val y.2.val y.2.property

private theorem reversal_left_unique {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x x' : Source (p := p) hd β} {y : Target hd hp β}
    (h : Reversal hd hp x y) (h' : Reversal hd hp x' y) : x = x' := by
  obtain ⟨x, i⟩ := x
  obtain ⟨x', i'⟩ := x'
  obtain ⟨g, k, hg, hk⟩ := reversal_reverse_eq hd hp hc h
  obtain ⟨g', k', hg', hk'⟩ := reversal_reverse_eq hd hp hc h'
  have he : x = x' := by
    have hmk : ∀ (w : LevelSixOrientedCMOrbit hd β) (γ : Γ),
        (reverseOrientedForm hd hp hc y).val = (Quotient.out w).val.gammaTransform hd γ →
        (Quotient.mk _ (reverseOrientedForm hd hp hc y) : LevelSixOrientedCMOrbit hd β) = w := by
      intro w γ hγ
      exact ((levelSixOrientedCMOrbit_mk_eq_iff hd _ _).mpr ⟨γ, hγ⟩).trans (Quotient.out_eq w)
    exact (hmk x k hg).symm.trans (hmk x' k' hg')
  subst x'
  have hkk := gamma_same_image_matrix hd (Quotient.out x).val k k' (hg.symm.trans hg')
  exact Prod.ext rfl (rebaseCoset_unique hp hc (levelSixHeckePrimeRepresentative p y.2.val)
    hkk g g' hk hk')

/-- The actual prime Hecke edges, over the source orbits, are in bijection
with the admissible integral reverse matrices over the target orbits. -/
noncomputable def levelSixHeckePrimeReversal {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) :
    (LevelSixOrientedCMOrbit hd β × Option (ZMod p)) ≃
      ((y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) ×
        LevelSixHeckePrimeReverseFiber hd hp (β := β) y) :=
  { toFun := fun x ↦ (reversal_right_exists hd hp hc x).choose
    invFun := fun y ↦ (reversal_left_exists hd hp hc y).choose
    left_inv := fun x ↦ reversal_left_unique hd hp hc
      (reversal_left_exists hd hp hc ((reversal_right_exists hd hp hc x).choose)).choose_spec
      (reversal_right_exists hd hp hc x).choose_spec
    right_inv := fun y ↦ reversal_right_unique hd hp hc
      (reversal_right_exists hd hp hc ((reversal_left_exists hd hp hc y).choose)).choose_spec
      (reversal_left_exists hd hp hc y).choose_spec }

/-- The target of the actual reversed edge has the same Hauptmodul value
as the determinant image of the source point. -/
theorem levelSixHeckePrimeReversal_target {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) (x : LevelSixOrientedCMOrbit hd β × Option (ZMod p)) :
    let y := (levelSixHeckePrimeReversal hd hp hc β x).1
    levelSixAnalyticJ ((Quotient.out y).val.point (Nat.mul_pos hd (pow_pos hp.pos 2))) =
      levelSixAnalyticJ ((levelSixHeckePrimeRepresentative p x.2).realMatrix hp.pos •
        (Quotient.out x.1).val.point hd) := by
  dsimp only
  let y := (reversal_right_exists hd hp hc x).choose
  change levelSixAnalyticJ ((Quotient.out y.1).val.point _) = _
  obtain ⟨g, k, hg, _⟩ := (reversal_right_exists hd hp hc x).choose_spec
  have h := congrArg (LevelSixCMForm.point (Nat.mul_pos hd (pow_pos hp.pos 2))) hg
  change ((Quotient.out x.1).val.detTransform hd hp.pos
    (levelSixHeckePrimeRepresentative p x.2)).point _ = _ at h
  rw [LevelSixCMForm.point_detTransform, LevelSixCMForm.point_gammaTransform,
    ← levelSixGammaPerm_apply] at h
  rw [h, levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)]

end NewmanParity
