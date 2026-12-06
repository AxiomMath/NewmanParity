import NewmanParity.CMReducedForms

/-!
# Canonical representatives on the boundary of the modular domain

Use the half-open condition `-a < b ≤ a` on the vertical sides, and keep
`b ≥ 0` when `a = c` on the circular side. The elliptic corners would have
`D = 3a²`, which is excluded by the congruence on the discriminant.
-/

open NumberField UpperHalfPlane
open scoped MatrixGroups

namespace NewmanParity

/-- The half-open reduced form with the nonnegative middle coefficient on the circle. -/
def PositiveCMForm.IsCanonicalReduced {D : ℕ} (Q : PositiveCMForm D) : Prop :=
  Q.IsReduced ∧ (Q.a = Q.c → 0 ≤ Q.b)

private theorem form_normSq_point {D : ℕ} (hd : 0 < D) (Q : PositiveCMForm D) :
    Complex.normSq (Q.point hd : ℂ) = (Q.c : ℝ) / Q.a := by
  have ha : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hdisc : (Q.b : ℝ) ^ 2 - 4 * Q.a * Q.c = -(D : ℝ) := by exact_mod_cast Q.disc
  change (Q.point hd).re * (Q.point hd).re + (Q.point hd).im * (Q.point hd).im = _
  rw [Q.point_re, Q.point_im, ← sq, ← sq, div_pow, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  linarith

private theorem form_point_mem_fd {D : ℕ} {Q : PositiveCMForm D} (hd : 0 < D)
    (hQ : Q.IsReduced) : Q.point hd ∈ ModularGroup.fd := by
  obtain ⟨hlo, hhi, hc⟩ := hQ
  have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hba : (Q.b : ℝ) ≤ Q.a := by exact_mod_cast hhi
  have hba' : -(Q.a : ℝ) < Q.b := by exact_mod_cast hlo
  constructor
  · rw [form_normSq_point hd Q, le_div_iff₀ ha, one_mul]
    exact_mod_cast hc
  · rw [Q.point_re, abs_le]
    constructor
    · apply (le_div_iff₀ (by positivity : 0 < 2 * (Q.a : ℝ))).mpr
      linarith
    · apply (div_le_iff₀ (by positivity : 0 < 2 * (Q.a : ℝ))).mpr
      linarith

private theorem form_point_re_lt_half {D : ℕ} {Q : PositiveCMForm D} (hd : 0 < D)
    (hQ : Q.IsReduced) : (Q.point hd).re < 1/2 := by
  have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hba : -(Q.a : ℝ) < Q.b := by exact_mod_cast hQ.1
  rw [Q.point_re, div_lt_iff₀ (by positivity : 0 < 2 * (Q.a : ℝ))]
  linarith

private theorem slTransform_S_coeff {D : ℕ} (hd : 0 < D) (Q : PositiveCMForm D) :
    (Q.slTransform hd ModularGroup.S).a = Q.c ∧
      (Q.slTransform hd ModularGroup.S).b = -Q.b ∧ (Q.slTransform hd ModularGroup.S).c = Q.a := by
  norm_num [PositiveCMForm.slTransform, ModularGroup.S]

private theorem form_a_eq_c_of_norm_eq_one {D : ℕ} (hd : 0 < D) (Q : PositiveCMForm D)
    (h : ‖(Q.point hd : ℂ)‖ = 1) : Q.a = Q.c := by
  have ha : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hc := form_normSq_point hd Q
  rw [Complex.normSq_eq_norm_sq, h, one_pow, eq_div_iff ha, one_mul] at hc
  exact_mod_cast hc

private theorem form_point_ne_rho {D : ℕ} (hd : 0 < D) (hD : D % 24 = 23)
    (Q : PositiveCMForm D) : Q.point hd ≠ ρ := by
  intro h
  have hr := congrArg UpperHalfPlane.re h
  have hρ : ρ.re = -1/2 := by norm_num [← UpperHalfPlane.coe_re, UpperHalfPlane.ρ]
  have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  rw [hρ, Q.point_re, div_eq_iff (show (2 : ℝ) * Q.a ≠ 0 by positivity)] at hr
  have hb : Q.b = Q.a := by exact_mod_cast (show (Q.b : ℝ) = Q.a by linarith)
  have hc := form_a_eq_c_of_norm_eq_one hd Q (by rw [h, norm_ρ])
  have hDisc : (D : ℤ) = 3 * Q.a ^ 2 := by
    calc
      _ = 4 * Q.a * Q.c - Q.b ^ 2 := by linarith only [Q.disc]
      _ = _ := by rw [← hc, hb]; ring
  omega

private theorem form_point_ne_one_vadd_rho {D : ℕ} (hd : 0 < D) {Q : PositiveCMForm D}
    (hQ : Q.IsReduced) : Q.point hd ≠ (1 : ℝ) +ᵥ ρ := by
  intro h
  have hρ : ((1 : ℝ) +ᵥ ρ).re = 1/2 := by
    norm_num [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_vadd, UpperHalfPlane.ρ]
  exact (ne_of_lt (form_point_re_lt_half hd hQ)) ((congrArg UpperHalfPlane.re h).trans hρ)

/-- Every class has a representative with the canonical choice on both boundaries. -/
theorem surjective_canonicalReducedPositiveCMForm_idealClass (D : ℕ) (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) :
    Function.Surjective (fun Q : {Q : PositiveCMForm D // Q.IsCanonicalReduced} ↦
      Q.val.idealClass hd hD hsq) := by
  intro A
  obtain ⟨⟨Q, hQ⟩, hA⟩ := surjective_reducedPositiveCMForm_idealClass D hd hD hsq A
  by_cases hb : Q.a = Q.c ∧ Q.b < 0
  · let R := Q.slTransform hd ModularGroup.S
    obtain ⟨ha, hb', hc⟩ := slTransform_S_coeff hd Q
    change R.a = Q.c at ha
    change R.b = -Q.b at hb'
    change R.c = Q.a at hc
    refine ⟨⟨R, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [ha, hb']
      linarith [Q.a_pos, hb.1, hb.2]
    · rw [ha, hb', ← hb.1]
      linarith [hQ.1]
    · rw [ha, hc, hb.1]
    · intro _
      rw [hb']
      linarith [hb.2]
    · exact (((Q.idealClass_eq_iff R hd hD hsq).mpr
        ⟨ModularGroup.S, (Q.point_slTransform hd ModularGroup.S).symm⟩).symm).trans hA
  · exact ⟨⟨Q, hQ, fun he ↦ le_of_not_gt (fun h ↦ hb ⟨he, h⟩)⟩, hA⟩

/-- Canonical reduced forms are unique, including the nonelliptic circular side. -/
theorem PositiveCMForm.eq_of_isCanonicalReduced_of_idealClass_eq {D : ℕ} (hd : 0 < D)
    (hD : D % 24 = 23) (hsq : Squarefree D) {Q R : PositiveCMForm D}
    (hQ : Q.IsCanonicalReduced) (hR : R.IsCanonicalReduced)
    (he : Q.idealClass hd hD hsq = R.idealClass hd hD hsq) : Q = R := by
  obtain ⟨g, hg⟩ := (Q.idealClass_eq_iff R hd hD hsq).mp he
  have hQfd := form_point_mem_fd hd hQ.1
  have hRfd : g • Q.point hd ∈ ModularGroup.fd := hg ▸ form_point_mem_fd hd hR.1
  rcases ModularGroup.cases_of_mem_fd_smul_mem_fd hQfd hRfd with
    (hg1 | hg1) | ⟨(hgT | hgT), hT⟩ | ⟨_, hT⟩ | ⟨(hgS | hgS), hS⟩ |
      ⟨_, hρ⟩ | ⟨_, hρ⟩ | ⟨_, hρ⟩ | ⟨_, hρ⟩ | ⟨_, hρ⟩ | ⟨_, hρ⟩
  · exact PositiveCMForm.point_injective hd (by simpa [hg1] using hg)
  · exact PositiveCMForm.point_injective hd (by simpa [hg1] using hg)
  · have hr := congrArg UpperHalfPlane.re hg
    rw [hgT, ModularGroup.re_T_smul, hT] at hr
    linarith [form_point_re_lt_half hd hR.1]
  · have hg' : ModularGroup.T • Q.point hd = R.point hd := by simpa [hgT] using hg
    have hr := congrArg UpperHalfPlane.re hg'
    rw [ModularGroup.re_T_smul, hT] at hr
    linarith [form_point_re_lt_half hd hR.1]
  · exact ((form_point_re_lt_half hd hQ.1).ne hT).elim
  all_goals try solve | exact (form_point_ne_one_vadd_rho hd hQ.1 hρ).elim
                      | exact (form_point_ne_rho hd hD Q hρ).elim
  all_goals
    have hg' : ModularGroup.S • Q.point hd = R.point hd := by simpa [hgS] using hg
    have hQR : Q.slTransform hd ModularGroup.S = R :=
      PositiveCMForm.point_injective hd ((Q.point_slTransform hd ModularGroup.S).trans hg')
    obtain ⟨ha, hb, hc⟩ := slTransform_S_coeff hd Q
    rw [hQR] at ha hb hc
    have hQc := form_a_eq_c_of_norm_eq_one hd Q hS
    have hRc : R.a = R.c := ha.trans (hQc.symm.trans hc.symm)
    have hQb := hQ.2 hQc
    have hRb := hR.2 hRc
    exact PositiveCMForm.ext (hQc.trans ha.symm) (by omega) (hQc.symm.trans hc.symm)

end NewmanParity
