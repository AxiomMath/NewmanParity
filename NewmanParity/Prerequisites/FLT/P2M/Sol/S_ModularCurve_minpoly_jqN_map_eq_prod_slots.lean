-- Modified for NewmanParity's Lean 4.37.0-rc2 port of the FLT prerequisites.
import P2M.Sol.ModularCurveMinpolySlotsPreliminaries
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
set_option synthInstance.maxHeartbeats 200000

namespace P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots
attribute [-simp] ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL

set_option autoImplicit false

noncomputable section

p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve ModularCurve.PhiGen"
open scoped IntermediateField

namespace ModularCurve
p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq"
namespace W1
p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin"

section RValCore

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem map_qExpand_minpoly_eq {M' : ℕ} [NeZero M'] (k : ℕ) [NeZero k] {N : ℕ}
    [NeZero N] (hN : N = k * M') (ζ' : Kˣ)
    (hid : (minpoly ℚ⟮jq⟯ (jqN M')).map
        (((coeffEmb K).comp (qExpand ℚ M')).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))
      = ∏ a ∈ M'.divisors, ∏ b ∈ (Finset.range (M' / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M' / a) = 1),
          (Polynomial.X - Polynomial.C (sv K ζ' a b))) :
    (minpoly ℚ⟮jq⟯ (jqN M')).map
        (((coeffEmb K).comp (qExpand ℚ N)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))
      = ∏ a ∈ M'.divisors, ∏ b ∈ (Finset.range (M' / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M' / a) = 1),
          (Polynomial.X - Polynomial.C (qExpand K k (sv K ζ' a b))) := by
  subst hN
  have hcomp : (qExpand K k).comp (((coeffEmb K).comp (qExpand ℚ M')).comp
      (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))
      = ((coeffEmb K).comp (qExpand ℚ (k * M'))).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) := by
    refine RingHom.ext fun z => ?_
    simp only [RingHom.comp_apply]
    rw [coeffEmb_qExpand, qExpand_qExpand, ← coeffEmb_qExpand]
  have h1 : (minpoly ℚ⟮jq⟯ (jqN M')).map (((coeffEmb K).comp (qExpand ℚ (k * M'))).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))) = ((minpoly ℚ⟮jq⟯ (jqN M')).map (((coeffEmb K).comp (qExpand ℚ M')).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).map (qExpand K k) := by
    rw [Polynomial.map_map, hcomp]
  rw [h1, hid, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private theorem isIntegral_of_finite_adjoin_simple (F : Type*) [Field F] {E : Type*}
    [Field E] [Algebra F E] (x : E) (h : FiniteDimensional F F⟮x⟯) : IsIntegral F x := by
  letI : FiniteDimensional F F⟮x⟯ := h
  exact (IntermediateField.AdjoinSimple.isIntegral_gen F x).mp
    (IsIntegral.of_finite F (IntermediateField.AdjoinSimple.gen F x))

set_option maxHeartbeats 7200000 in

theorem rval_aux : ∀ (M : ℕ) [NeZero M] {K : Type*} [Field K] [Algebra ℚ K]
    (ζ : Kˣ), IsPrimitiveRoot ((ζ : Kˣ) : K) M →
    (∀ d : ℕ, d ∣ M → ∀ [NeZero d],
      Module.finrank ℚ⟮jq⟯
          (IntermediateField.adjoin ℚ⟮jq⟯ ({jqN d} : Set (LaurentSeries ℚ))) = dedekindPsi d
        ∧ modularFunctionField d = modularFunctionFieldFull d) →
    (minpoly ℚ⟮jq⟯ (jqN M)).map
        (((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))
      = ∏ a ∈ M.divisors, ∏ b ∈ (Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1),
          (Polynomial.X - Polynomial.C (sv K ζ a b)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M IH =>
  intro _ K _ _ ζ hζ hall
  classical
  have hM0 : M ≠ 0 := NeZero.ne M

  have hslot_root : ∀ a b : ℕ, a ∈ M.divisors →
      b ∈ (Finset.range (M / a)).filter (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1) →
      ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).IsRoot (sv K ζ a b) := by
    intro a b ha hb
    obtain ⟨haM, -⟩ := Nat.mem_divisors.mp ha
    obtain ⟨hbr, hbc⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_range] at hbr
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hM0 (Nat.eq_zero_of_zero_dvd haM)
    haveI : NeZero a := ⟨ha0⟩
    have had : a * (M / a) = M := Nat.mul_div_cancel' haM
    by_cases hd1 : M / a = 1
    ·
      have haM' : a = M := by rw [hd1, mul_one] at had; exact had
      have hb0 : b = 0 := by omega
      subst hb0
      rw [show sv K ζ a 0 = sv K ζ M 0 from by rw [haM'], sv_top,
        show coeffEmb K (qExpand ℚ M (jqN M))
          = ((coeffEmb K).comp (qExpand ℚ M)) (jqN M) from rfl]
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) (jqN M)
          (minpoly ℚ⟮jq⟯ (jqN M)) = 0 := by
        rw [← Polynomial.aeval_def]
        exact minpoly.aeval _ _
      rw [h0, map_zero]
    ·
      have hd0 : M / a ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at had
        exact hM0 had.symm
      have hpp : (M / a).minFac.Prime := Nat.minFac_prime hd1
      haveI : Fact (M / a).minFac.Prime := ⟨hpp⟩
      haveI : NeZero (M / a).minFac := ⟨hpp.ne_zero⟩
      obtain ⟨d'', hdd⟩ : (M / a).minFac ∣ M / a := Nat.minFac_dvd _
      set p := (M / a).minFac with hp_def
      have hd''0 : d'' ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hdd
        exact hd0 hdd
      haveI : NeZero d'' := ⟨hd''0⟩
      have hM'0 : a * d'' ≠ 0 := Nat.mul_ne_zero ha0 hd''0
      haveI : NeZero (a * d'') := ⟨hM'0⟩
      have hMM' : M = a * d'' * p := by rw [← had, hdd]; ring
      have hM'M : a * d'' ∣ M := ⟨p, hMM'⟩
      have hM'lt : a * d'' < M := by
        calc a * d'' = a * d'' * 1 := by ring
          _ < a * d'' * p :=
              (Nat.mul_lt_mul_left (Nat.pos_of_ne_zero hM'0)).mpr hpp.one_lt
          _ = M := hMM'.symm
      have hpM : p ∣ M := by
        have hpd : p ∣ M / a := ⟨d'', hdd⟩
        exact hpd.trans (Nat.div_dvd_of_dvd haM)

      have hb''lt : b % d'' < d'' := Nat.mod_lt b (Nat.pos_of_ne_zero hd''0)
      have hbsplit : b % d'' + b / d'' * d'' = b := Nat.mod_add_div' b d''
      have hc₀p : b / d'' < p := by
        have h1 : b < d'' * p := by rw [Nat.mul_comm d'' p, ← hdd]; exact hbr
        exact Nat.div_lt_of_lt_mul h1
      have hprim' : Nat.gcd (Nat.gcd a (b % d'')) d'' = 1 := by
        have h1 : Nat.gcd (Nat.gcd a (b % d'')) d'' ∣ Nat.gcd (Nat.gcd a b) (M / a) := by
          refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
          · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left a (b % d''))
          · have hgb'' : Nat.gcd (Nat.gcd a (b % d'')) d'' ∣ b % d'' :=
              (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right a (b % d''))
            have hgd'' : Nat.gcd (Nat.gcd a (b % d'')) d'' ∣ d'' := Nat.gcd_dvd_right _ _
            have h2 : Nat.gcd (Nat.gcd a (b % d'')) d'' ∣ b % d'' + b / d'' * d'' :=
              Nat.dvd_add hgb'' (hgd''.mul_left _)
            rwa [hbsplit] at h2
          · rw [hdd]
            exact (Nat.gcd_dvd_right _ _).mul_left p
        rw [hbc] at h1
        exact Nat.dvd_one.mp h1

      have hζ' : IsPrimitiveRoot ((ζ ^ p : Kˣ) : K) (a * d'') := by
        have h1 := isPrimitiveRoot_pow_div hζ hM'M
        have h2 : M / (a * d'') = p := by
          rw [hMM']
          exact Nat.mul_div_cancel_left p (Nat.pos_of_ne_zero hM'0)
        rwa [h2] at h1

      have hIH := IH (a * d'') hM'lt (ζ ^ p) hζ' (fun e he _ => hall e (he.trans hM'M))
      have hIHM := map_qExpand_minpoly_eq p (show M = p * (a * d'') from by rw [hMM']; ring)
        (ζ ^ p) hIH
      have hroot' : ((minpoly ℚ⟮jq⟯ (jqN (a * d''))).map (((coeffEmb K).comp
          (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).IsRoot
          (qExpand K p (sv K (ζ ^ p) a (b % d''))) := by
        rw [hIHM, Polynomial.IsRoot, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨⟨d'', rfl⟩, hM'0⟩) ?_
        rw [Polynomial.eval_prod]
        have hM'a : a * d'' / a = d'' := Nat.mul_div_cancel_left d'' (Nat.pos_of_ne_zero ha0)
        refine Finset.prod_eq_zero (i := b % d'') ?_ ?_
        · rw [hM'a]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb''lt, hprim'⟩
        · rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

      letI : Algebra ℚ⟮jq⟯ (LaurentSeries K) :=
        (((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))).toAlgebra
      have halg : algebraMap ℚ⟮jq⟯ (LaurentSeries K)
          = ((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) :=
        RingHom.algebraMap_toAlgebra _
      obtain ⟨htM', hgM'⟩ := hall (a * d'') hM'M
      haveI hfd' : FiniteDimensional ℚ⟮jq⟯
          (IntermediateField.adjoin ℚ⟮jq⟯ ({jqN (a * d'')} : Set (LaurentSeries ℚ))) :=
        FiniteDimensional.of_finrank_pos (htM' ▸ dedekindPsi_pos hM'0)
      have hα' : IsIntegral ℚ⟮jq⟯ (jqN (a * d'')) :=
        isIntegral_of_finite_adjoin_simple ℚ⟮jq⟯ (jqN (a * d'')) hfd'
      have hy_mem : qExpand K p (sv K (ζ ^ p) a (b % d''))
          ∈ (minpoly ℚ⟮jq⟯ (jqN (a * d''))).aroots (LaurentSeries K) := by
        rw [Polynomial.mem_aroots]
        refine ⟨minpoly.ne_zero hα', ?_⟩
        rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map]
        exact hroot'
      obtain ⟨ψ₁, hψ₁⟩ : ∃ ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →ₐ[ℚ⟮jq⟯] LaurentSeries K,
          ψ₁ (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d'')))
            = qExpand K p (sv K (ζ ^ p) a (b % d'')) :=
        ⟨(IntermediateField.algHomAdjoinIntegralEquiv ℚ⟮jq⟯ hα').symm ⟨_, hy_mem⟩,
          IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ⟮jq⟯ hα' ⟨_, hy_mem⟩⟩

      obtain ⟨dp, hdpirr, hdpsym⟩ := ModularCurve.exists_phiIrreducible_evalSymm p
      have hup : (phiAtSeed dp (jqN (a * d''))).eval (jqN M) = 0 := by
        have h1 := phiAtSeed_jqN_eval p dp (a * d'')
        rwa [show jqN (a * d'' * p) = jqN M from jqN_congr hMM'.symm] at h1
      have haev : Polynomial.aeval (jqN M)
          (phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d'')))) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, phiAtSeed_map]
        exact hup
      have hα₁ : IsIntegral ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M) :=
        ⟨phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d''))),
          phiAtSeed_monic dp _, by rw [← Polynomial.aeval_def]; exact haev⟩
      have hmindvd : minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
          ∣ phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d''))) :=
        minpoly.dvd _ _ haev

      have htow := Module.finrank_mul_finrank ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯
        ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯
      have habs : IntermediateField.adjoin ℚ⟮jq⟯
          (({jqN (a * d'')} : Set (LaurentSeries ℚ)) ∪ {jqN M})
          = IntermediateField.adjoin ℚ⟮jq⟯ ({jqN M} : Set (LaurentSeries ℚ)) := by
        obtain ⟨-, hgM⟩ := hall M dvd_rfl
        refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
          (IntermediateField.adjoin.mono _ _ _ Set.subset_union_right)
        rintro z (hz | hz)
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have h1 : jqN (a * d'') ∈ modularFunctionFieldFull M := jqd_mem_full M hM'M
          rw [← hgM] at h1
          exact mem_adjoin_jqN_of_mem_mff h1
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          exact IntermediateField.subset_adjoin _ _ rfl
      have htop : Module.finrank ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯ = dedekindPsi M := by
        obtain ⟨htM, -⟩ := hall M dvd_rfl
        have h1 := IntermediateField.adjoin_adjoin_left ℚ⟮jq⟯
          ({jqN (a * d'')} : Set (LaurentSeries ℚ)) {jqN M}
        have h2 : Module.finrank ℚ⟮jq⟯
            (IntermediateField.restrictScalars ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯)
            = Module.finrank ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯ := rfl
        rw [← h2, h1, habs]
        exact htM
      have hstep_deg : Module.finrank ℚ⟮jq⟯⟮jqN (a * d'')⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯
          * dedekindPsi (a * d'') = dedekindPsi M := by
        rw [← htM', ← htop, Nat.mul_comm]
        exact htow

      have hseed : qExpand K p (sv K (ζ ^ p) a (b % d''))
          = qExpand K (p * (a * a)) (qTwist ((ζ ^ (b % d'' * a)) ^ p) (coeffEmb K jq)) := by
        rw [sv_eq_TS, qExpand_TS]
        show TS K (p * (a * a)) ((ζ ^ p) ^ (b % d'' * a))
          = TS K (p * (a * a)) ((ζ ^ (b % d'' * a)) ^ p)
        exact TS_congr' rfl (by rw [← pow_mul, ← pow_mul, Nat.mul_comm])
      have hC5 := ModularCurve.PhiGen.splits_prime_at_slot M ζ hζ p hpM dp (a * a)
        (ζ ^ (b % d'' * a))
      have hΦfact : phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d'')))
          = (Polynomial.X - Polynomial.C (qExpand K (p * (p * (a * a)))
              (qTwist ((ζ ^ (b % d'' * a)) ^ (p * p)) (coeffEmb K jq))))
            * ∏ c ∈ Finset.range p, (Polynomial.X - Polynomial.C (qExpand K (a * a)
              (qTwist (ζ ^ (b % d'' * a) * ζ ^ (c * (M / p))) (coeffEmb K jq)))) := by
        rw [hseed]
        exact hC5
      have hMp : M / p = a * d'' := by
        rw [hMM']
        exact Nat.mul_div_cancel _ hpp.pos
      have htarget : qExpand K (a * a) (qTwist (ζ ^ (b % d'' * a) * ζ ^ (b / d'' * (M / p)))
          (coeffEmb K jq)) = sv K ζ a b := by
        rw [sv_eq]
        show TS K (a * a) (ζ ^ (b % d'' * a) * ζ ^ (b / d'' * (M / p)))
          = TS K (a * a) (ζ ^ (b * a))
        refine TS_congr' rfl ?_
        rw [hMp, ← pow_add]
        congr 1
        rw [show b % d'' * a + b / d'' * (a * d'')
          = (b % d'' + b / d'' * d'') * a from by ring, hbsplit]

      by_cases hpM' : p ∣ a * d''
      ·
        have hψM : dedekindPsi M = dedekindPsi (a * d'') * p := by
          rw [hMM']
          exact dedekindPsi_mul_prime_dvd hM'0 hpp hpM'
        have he : Module.finrank ℚ⟮jq⟯⟮jqN (a * d'')⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯ = p := by
          have h1 : Module.finrank ℚ⟮jq⟯⟮jqN (a * d'')⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯
              * dedekindPsi (a * d'') = p * dedekindPsi (a * d'') := by
            rw [hstep_deg, hψM]
            ring
          exact Nat.eq_of_mul_eq_mul_right (dedekindPsi_pos hM'0) h1

        obtain ⟨m'', hm''⟩ := hpM'
        have hm''0 : m'' ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hm''
          exact hM'0 hm''
        haveI : NeZero m'' := ⟨hm''0⟩
        have hm''M : m'' ∣ M := ⟨p * p, by rw [hMM', hm'']; ring⟩
        have hm''lt : m'' < M := by
          calc m'' ≤ a * d'' := by rw [hm'']; exact Nat.le_mul_of_pos_left m'' hpp.pos
            _ < M := hM'lt
        have hdown : (phiAtSeed dp (jqN (a * d''))).eval (jqN m'') = 0 := by
          rw [phiAtSeed_eval_symm dp hdpsym]
          have h1 := phiAtSeed_jqN_eval p dp m''
          rwa [show jqN (m'' * p) = jqN (a * d'') from jqN_congr (by rw [hm'']; ring)] at h1
        have hmem'' : jqN m'' ∈ ℚ⟮jq⟯⟮jqN (a * d'')⟯ := by
          have h1 : jqN m'' ∈ modularFunctionFieldFull (a * d'') :=
            jqd_mem_full (a * d'') ⟨p, by rw [hm'']; ring⟩
          rw [← hgM'] at h1
          exact mem_adjoin_jqN_of_mem_mff h1
        have hdownF₁ : (phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯
            (jqN (a * d'')))).eval (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) = 0 :=
          phiAtSeed_eval_of_injective dp _ _
            (algebraMap ℚ⟮jq⟯⟮jqN (a * d'')⟯ (LaurentSeries ℚ)) (RingHom.injective _) hdown
        have hψx'' : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d'')))).IsRoot
            (ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯)) := by
          have h1 := phiAtSeed_eval_map dp _ _
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K) hdownF₁
          rw [show (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d'')))
            = qExpand K p (sv K (ζ ^ p) a (b % d'')) from hψ₁] at h1
          exact h1
        have hx''notmin : ¬ (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).IsRoot
            (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) := by
          intro hcon
          obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hcon
          have hirr := minpoly.irreducible hα₁
          rcases hirr.isUnit_or_isUnit hq with hu | hu
          · exact Polynomial.not_isUnit_X_sub_C _ hu
          · have hq0 : q ≠ 0 := by
              rintro rfl
              rw [mul_zero] at hq
              exact minpoly.ne_zero hα₁ hq
            have hdm : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).natDegree = 1 := by
              rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
                Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu]
            have hdm' : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).natDegree = p := by
              rw [← IntermediateField.adjoin.finrank hα₁]
              exact he
            rw [hdm] at hdm'
            exact (Nat.ne_of_lt hpp.one_lt) hdm'
        have hψx''notmin : ¬ ((minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)).IsRoot
            (ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯)) := by
          intro hcon
          refine hx''notmin ?_
          rw [Polynomial.IsRoot, Polynomial.eval_map,
            show ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯)
              = (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
                (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) from rfl,
            Polynomial.eval₂_hom] at hcon
          exact (injective_iff_map_eq_zero _).mp
            (RingHom.injective (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)) _ hcon

        have htarget_ne : sv K ζ a b ≠ ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) := by
          intro hcon
          have hroot'' : ((minpoly ℚ⟮jq⟯ (jqN m'')).map (((coeffEmb K).comp
              (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).IsRoot
              (ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯)) := by
            have h1 : Polynomial.aeval (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯)
                (minpoly ℚ⟮jq⟯ (jqN m'')) = 0 := by
              refine aeval_intermediateField_eq_zero ?_
              show Polynomial.aeval (jqN m'') (minpoly ℚ⟮jq⟯ (jqN m'')) = 0
              exact minpoly.aeval _ _
            have h2 := Polynomial.aeval_algHom_apply ψ₁
              (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) (minpoly ℚ⟮jq⟯ (jqN m''))
            rw [h1, map_zero] at h2
            rw [Polynomial.aeval_def, halg, Polynomial.eval₂_eq_eval_map] at h2
            exact h2
          have hζ'' : IsPrimitiveRoot ((ζ ^ (p * p) : Kˣ) : K) m'' := by
            have h1 := isPrimitiveRoot_pow_div hζ hm''M
            have h2 : M / m'' = p * p := by
              rw [hMM', hm'', show p * m'' * p = m'' * (p * p) from by ring]
              exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm''0)
            rwa [h2] at h1
          have hIH'' := IH m'' hm''lt (ζ ^ (p * p)) hζ''
            (fun e he'' _ => hall e (he''.trans hm''M))
          have hIHM'' := map_qExpand_minpoly_eq (p * p)
            (show M = p * p * m'' from by rw [hMM', hm'']; ring) (ζ ^ (p * p)) hIH''
          rw [hIHM''] at hroot''
          rw [Polynomial.IsRoot, Polynomial.eval_prod] at hroot''
          obtain ⟨α, hαmem, hα0⟩ := Finset.prod_eq_zero_iff.mp hroot''
          rw [Polynomial.eval_prod] at hα0
          obtain ⟨β, hβmem, hβ0⟩ := Finset.prod_eq_zero_iff.mp hα0
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ0
          obtain ⟨hαdvd, -⟩ := Nat.mem_divisors.mp hαmem
          obtain ⟨hβr, -⟩ := Finset.mem_filter.mp hβmem
          rw [Finset.mem_range] at hβr
          have hα0' : α ≠ 0 := by
            rintro rfl
            exact hm''0 (Nat.eq_zero_of_zero_dvd hαdvd)
          haveI : NeZero α := ⟨hα0'⟩
          have hcoll : TS K (a * a) (ζ ^ (b * a))
              = TS K (p * p * (α * α)) (ζ ^ (p * p * (β * α))) := by
            calc TS K (a * a) (ζ ^ (b * a)) = sv K ζ a b := (sv_eq_TS ζ a b).symm
              _ = ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯) := hcon
              _ = qExpand K (p * p) (sv K (ζ ^ (p * p)) α β) := hβ0
              _ = qExpand K (p * p) (TS K (α * α) ((ζ ^ (p * p)) ^ (β * α))) := by
                  rw [sv_eq_TS]
              _ = TS K (p * p * (α * α)) ((ζ ^ (p * p)) ^ (β * α)) := qExpand_TS _ _ _
              _ = TS K (p * p * (α * α)) (ζ ^ (p * p * (β * α))) :=
                  TS_congr' rfl (by rw [← pow_mul])
          obtain ⟨hexp, hunit⟩ := TS_injective hcoll
          have haα : a = p * α := by
            have h2 : a * a = (p * α) * (p * α) := by rw [hexp]; ring
            exact (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp h2
          have hpa : p ∣ a := ⟨α, haα⟩
          have hba : b * a < M := by
            calc b * a < M / a * a :=
                (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero ha0)).mpr hbr
              _ = M := by rw [Nat.mul_comm] at had; exact had
          have hppβα : p * p * (β * α) < M := by
            have h1 : β * α < m'' := by
              calc β * α < m'' / α * α :=
                  (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hα0')).mpr hβr
                _ ≤ m'' := Nat.div_mul_le_self m'' α
            calc p * p * (β * α) < p * p * m'' :=
                (Nat.mul_lt_mul_left (Nat.mul_pos hpp.pos hpp.pos)).mpr h1
              _ = M := by rw [hMM', hm'']; ring
          have hvv : ((ζ : K)) ^ (b * a) = ((ζ : K)) ^ (p * p * (β * α)) := by
            have h1 := congrArg Units.val hunit
            rwa [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at h1
          have hexp2 : b * a = p * p * (β * α) := hζ.pow_inj hba hppβα hvv
          have hpb : p ∣ b := by
            refine ⟨β, ?_⟩
            rw [haα] at hexp2
            have h1 : b * (p * α) = p * β * (p * α) := by
              rw [hexp2]
              ring
            exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpp.pos
              (Nat.pos_of_ne_zero hα0')) h1
          have hfinal : p ∣ Nat.gcd (Nat.gcd a b) (M / a) :=
            Nat.dvd_gcd (Nat.dvd_gcd hpa hpb) ⟨d'', hdd⟩
          rw [hbc] at hfinal
          exact hpp.ne_one (Nat.dvd_one.mp hfinal)

        have hQ : (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
            ℚ⟮jq⟯⟮jqN (a * d'')⟯))) * (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
            (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯))))
            = phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) :=
          Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hψx''
        have hΦmonic : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d'')))).Monic :=
          phiAtSeed_monic dp _
        have hQmonic : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
            (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
              ℚ⟮jq⟯⟮jqN (a * d'')⟯)))).Monic :=
          Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C _)
            (by rw [hQ]; exact hΦmonic)
        have hΦdeg : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d'')))).natDegree
            = p + 1 := by
          rw [phiAtSeed_natDegree]
          exact dedekindPsi_prime p hpp
        have hQdeg : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
            (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
              ℚ⟮jq⟯⟮jqN (a * d'')⟯)))).natDegree = p := by
          have h1 : p + 1 = 1 + (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
              (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
                ℚ⟮jq⟯⟮jqN (a * d'')⟯)))).natDegree := by
            rw [← hΦdeg]
            conv_lhs => rw [← hQ]
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hQmonic.ne_zero,
              Polynomial.natDegree_X_sub_C]
          omega
        have hP₁dvd : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            ∣ phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) := by
          have h1 := Polynomial.map_dvd (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K) hmindvd
          rwa [phiAtSeed_map, show (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d'')))
            = qExpand K p (sv K (ζ ^ p) a (b % d'')) from hψ₁] at h1
        have hcop : IsCoprime (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
            ℚ⟮jq⟯⟮jqN (a * d'')⟯)))
            ((minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
              (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)) := by
          rw [(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd]
          intro hcon
          exact hψx''notmin (Polynomial.dvd_iff_isRoot.mp hcon)
        have hP₁dvdQ : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            ∣ phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
              (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
                ℚ⟮jq⟯⟮jqN (a * d'')⟯))) := by
          have h1 := hP₁dvd
          rw [← hQ] at h1
          exact (hcop.symm).dvd_of_dvd_mul_left h1
        have hdeg₁ : ((minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)).natDegree = p := by
          rw [Polynomial.Monic.natDegree_map (minpoly.monic hα₁),
            ← IntermediateField.adjoin.finrank hα₁]
          exact he
        have hmineqQ : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            = phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d''))) /ₘ
              (Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
                ℚ⟮jq⟯⟮jqN (a * d'')⟯))) :=
          Polynomial.eq_of_monic_of_dvd_of_natDegree_le ((minpoly.monic hα₁).map _)
            hQmonic hP₁dvdQ (le_of_eq (hQdeg.trans hdeg₁.symm)) |>.symm
        have htargetΦ : (phiAtSeed dp (qExpand K p (sv K (ζ ^ p) a (b % d'')))).IsRoot
            (sv K ζ a b) := by
          rw [hΦfact, Polynomial.IsRoot, Polynomial.eval_mul]
          refine mul_eq_zero.mpr (Or.inr ?_)
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hc₀p) ?_
          rw [htarget, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        have hroot_step : ((minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)).IsRoot (sv K ζ a b) := by
          rw [hmineqQ, Polynomial.IsRoot]
          have h1 : ((Polynomial.X - Polynomial.C (ψ₁ (⟨jqN m'', hmem''⟩ :
              ℚ⟮jq⟯⟮jqN (a * d'')⟯))) * (phiAtSeed dp (qExpand K p
              (sv K (ζ ^ p) a (b % d''))) /ₘ (Polynomial.X - Polynomial.C
              (ψ₁ (⟨jqN m'', hmem''⟩ : ℚ⟮jq⟯⟮jqN (a * d'')⟯))))).eval (sv K ζ a b) = 0 := by
            rw [hQ]
            exact htargetΦ
          rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at h1
          rcases mul_eq_zero.mp h1 with h2 | h2
          · exact absurd (sub_eq_zero.mp h2) htarget_ne
          · exact h2

        have htowdvd : minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
            ∣ (minpoly ℚ⟮jq⟯ (jqN M)).map (algebraMap ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯) :=
          minpoly.dvd_map_of_isScalarTower ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
        have h1 := Polynomial.map_dvd (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K) htowdvd
        rw [Polynomial.map_map] at h1
        have h2 : (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K).comp
            (algebraMap ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯)
            = ((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) := by
          rw [AlgHom.comp_algebraMap]
          exact halg
        rw [h2] at h1
        exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h1 hroot_step
      ·
        have hψM : dedekindPsi M = dedekindPsi (a * d'') * (p + 1) := by
          rw [hMM']
          exact dedekindPsi_mul_prime_not_dvd hpp hpM'
        have he : Module.finrank ℚ⟮jq⟯⟮jqN (a * d'')⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯
            = p + 1 := by
          have h1 : Module.finrank ℚ⟮jq⟯⟮jqN (a * d'')⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯⟮jqN M⟯
              * dedekindPsi (a * d'') = (p + 1) * dedekindPsi (a * d'') := by
            rw [hstep_deg, hψM]
            ring
          exact Nat.eq_of_mul_eq_mul_right (dedekindPsi_pos hM'0) h1
        have hdeg₁ : (minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).natDegree = p + 1 := by
          rw [← IntermediateField.adjoin.finrank hα₁]
          exact he
        have hΦdeg : (phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯
            (jqN (a * d'')))).natDegree = p + 1 := by
          rw [phiAtSeed_natDegree]
          exact dedekindPsi_prime p hpp
        have hmineq : minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
            = phiAtSeed dp (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d''))) :=
          Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα₁)
            (phiAtSeed_monic dp _) hmindvd (le_of_eq (hΦdeg.trans hdeg₁.symm)) |>.symm
        have hroot_step : ((minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)).map
            (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)).IsRoot (sv K ζ a b) := by
          rw [hmineq, phiAtSeed_map, show (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K)
            (IntermediateField.AdjoinSimple.gen ℚ⟮jq⟯ (jqN (a * d'')))
            = qExpand K p (sv K (ζ ^ p) a (b % d'')) from hψ₁]
          rw [hΦfact, Polynomial.IsRoot, Polynomial.eval_mul]
          refine mul_eq_zero.mpr (Or.inr ?_)
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_range.mpr hc₀p) ?_
          rw [htarget, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        have htowdvd : minpoly ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
            ∣ (minpoly ℚ⟮jq⟯ (jqN M)).map (algebraMap ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯) :=
          minpoly.dvd_map_of_isScalarTower ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯ (jqN M)
        have h1 := Polynomial.map_dvd (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K) htowdvd
        rw [Polynomial.map_map] at h1
        have h2 : (ψ₁ : ℚ⟮jq⟯⟮jqN (a * d'')⟯ →+* LaurentSeries K).comp
            (algebraMap ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN (a * d'')⟯)
            = ((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) := by
          rw [AlgHom.comp_algebraMap]
          exact halg
        rw [h2] at h1
        exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h1 hroot_step

  by_cases hM1 : M = 1
  · subst hM1
    have hjq1 : jqN 1 = algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ) jGen := by
      rw [show jqN 1 = jq from by rw [jqN, qExpand_one_apply]]
      rfl
    have hmin : minpoly ℚ⟮jq⟯ (jqN 1) = Polynomial.X - Polynomial.C jGen := by
      rw [hjq1]
      exact minpoly.eq_X_sub_C (B := LaurentSeries ℚ) jGen
    have hfil : (Finset.range (1 / 1)).filter
        (fun b => Nat.gcd (Nat.gcd 1 b) (1 / 1) = 1) = {0} := by decide
    rw [hmin, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Nat.divisors_one,
      Finset.prod_singleton, hfil, Finset.prod_singleton]
    congr 1
    have h1 : (((coeffEmb K).comp (qExpand ℚ 1)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))) jGen = coeffEmb K jq := by
      simp only [RingHom.comp_apply]
      rw [show (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) jGen = jq from rfl, qExpand_one_apply]
    rw [h1]
    haveI : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
    have h2 : sv K ζ 1 0 = coeffEmb K jq := by
      rw [sv_eq_TS]
      have h3 : TS K (1 * 1) (ζ ^ (0 * 1)) = TS K 1 1 :=
        TS_congr' (Nat.mul_one 1) (by rw [Nat.zero_mul, pow_zero])
      rw [h3, TS, qTwist_one_apply, qExpand_one_apply]
    rw [h2]
  · obtain ⟨htM, -⟩ := hall M dvd_rfl
    haveI hfd : FiniteDimensional ℚ⟮jq⟯
        (IntermediateField.adjoin ℚ⟮jq⟯ ({jqN M} : Set (LaurentSeries ℚ))) :=
      FiniteDimensional.of_finrank_pos (htM ▸ dedekindPsi_pos hM0)
    have hα : IsIntegral ℚ⟮jq⟯ (jqN M) :=
      isIntegral_of_finite_adjoin_simple ℚ⟮jq⟯ (jqN M) hfd
    have hdeg : (minpoly ℚ⟮jq⟯ (jqN M)).natDegree = dedekindPsi M := by
      rw [← IntermediateField.adjoin.finrank hα]
      exact htM

    set T : Multiset (LaurentSeries K) := M.divisors.val.bind
      (fun a => ((Finset.range (M / a)).filter
        (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).val.map (fun b => sv K ζ a b)) with hT
    have hTcard : Multiset.card T = dedekindPsi M := by
      rw [hT, Multiset.card_bind]
      have h2 : M.divisors.val.map (Multiset.card ∘ fun a => (((Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).val.map (fun b => sv K ζ a b)))
          = M.divisors.val.map (fun a => slotAt M (M / a)) := by
        refine Multiset.map_congr rfl ?_
        intro a ha
        show Multiset.card (((Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).val.map (fun b => sv K ζ a b))
          = slotAt M (M / a)
        rw [Multiset.card_map]
        show ((Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).card = slotAt M (M / a)
        unfold slotAt
        rw [Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_val.mp ha)).1 hM0]
      rw [h2]
      show (∑ a ∈ M.divisors, slotAt M (M / a)) = dedekindPsi M
      rw [Nat.sum_div_divisors M (slotAt M)]
      exact slots_eq_dedekindPsi M hM0
    have hmem_unpack : ∀ x ∈ T, ∃ a b : ℕ, a ∈ M.divisors ∧
        b ∈ (Finset.range (M / a)).filter (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1) ∧
        x = sv K ζ a b := by
      intro x hx
      rw [hT, Multiset.mem_bind] at hx
      obtain ⟨a, ha, hx2⟩ := hx
      rw [Multiset.mem_map] at hx2
      obtain ⟨b, hb, rfl⟩ := hx2
      exact ⟨a, b, ha, hb, rfl⟩
    have hTnodup : T.Nodup := by
      rw [hT]
      rw [Multiset.nodup_bind]
      constructor
      · intro a ha
        refine Multiset.Nodup.map_on ?_ (Finset.filter _ _).nodup
        intro b hb b' hb' hvv
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hM0 (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp (by exact ha)).1)
        have hbr := Finset.mem_range.mp (Finset.mem_filter.mp (by exact hb)).1
        have hbr' := Finset.mem_range.mp (Finset.mem_filter.mp (by exact hb')).1
        have haM := (Nat.mem_divisors.mp (by exact ha)).1
        have had : M / a * a = M := Nat.div_mul_cancel haM
        have hba : b * a < M := by
          calc b * a < M / a * a :=
              (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero ha0)).mpr hbr
            _ = M := had
        have hba' : b' * a < M := by
          calc b' * a < M / a * a :=
              (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero ha0)).mpr hbr'
            _ = M := had
        exact (sv_inj hζ ha0 ha0 hba hba' hvv).2
      ·
        refine Multiset.Nodup.pairwise ?_ M.divisors.nodup
        intro a ha a' ha' hne
        show Disjoint (((Finset.range (M / a)).filter
            (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).val.map (fun b => sv K ζ a b))
          (((Finset.range (M / a')).filter
            (fun b => Nat.gcd (Nat.gcd a' b) (M / a') = 1)).val.map (fun b => sv K ζ a' b))
        rw [Multiset.disjoint_left]
        intro x hx hx'
        rw [Multiset.mem_map] at hx hx'
        obtain ⟨b, hb, hxb⟩ := hx
        obtain ⟨b', hb', hxb'⟩ := hx'
        have haM := (Nat.mem_divisors.mp (Finset.mem_val.mp ha)).1
        have haM' := (Nat.mem_divisors.mp (Finset.mem_val.mp ha')).1
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact hM0 (Nat.eq_zero_of_zero_dvd haM)
        have ha0' : a' ≠ 0 := by
          rintro rfl
          exact hM0 (Nat.eq_zero_of_zero_dvd haM')
        have hbr := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_val.mp hb)).1
        have hbr' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_val.mp hb')).1
        have hba : b * a < M := by
          calc b * a < M / a * a :=
              (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero ha0)).mpr hbr
            _ = M := Nat.div_mul_cancel haM
        have hba' : b' * a' < M := by
          calc b' * a' < M / a' * a' :=
              (Nat.mul_lt_mul_right (Nat.pos_of_ne_zero ha0')).mpr hbr'
            _ = M := Nat.div_mul_cancel haM'
        have hvv : sv K ζ a b = sv K ζ a' b' := by rw [hxb, ← hxb']
        exact hne (sv_inj hζ ha0 ha0' hba hba' hvv).1

    have hPne : (minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ))) ≠ 0 :=
      ((minpoly.monic hα).map _).ne_zero
    have hPdeg : ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).natDegree = dedekindPsi M := by
      rw [Polynomial.Monic.natDegree_map (minpoly.monic hα)]
      exact hdeg
    have hTle : T ≤ ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).roots := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ T
      · have h1 : Multiset.count x T ≤ 1 := Multiset.nodup_iff_count_le_one.mp hTnodup x
        have h2 : 1 ≤ Multiset.count x (((minpoly ℚ⟮jq⟯ (jqN M)).map
            (((coeffEmb K).comp (qExpand ℚ M)).comp
              (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).roots) := by
          rw [Multiset.one_le_count_iff_mem, Polynomial.mem_roots']
          obtain ⟨a, b, ha, hb, rfl⟩ := hmem_unpack x hx
          exact ⟨hPne, hslot_root a b ha hb⟩
        omega
      · rw [Multiset.count_eq_zero.mpr hx]
        exact Nat.zero_le _
    have hroots_eq : ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
        (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).roots = T := by
      refine (Multiset.eq_of_le_of_card_le hTle ?_).symm
      rw [hTcard]
      calc Multiset.card (((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp
            (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).roots)
          ≤ ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp
            (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))).natDegree := Polynomial.card_roots' _
        _ = dedekindPsi M := hPdeg
    have hsp : Polynomial.Splits ((minpoly ℚ⟮jq⟯ (jqN M)).map (((coeffEmb K).comp
        (qExpand ℚ M)).comp (algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)))) := by
      rw [Polynomial.splits_iff_card_roots, hroots_eq, hTcard, hPdeg]
    have hfact := hsp.eq_prod_roots_of_monic ((minpoly.monic hα).map _)
    rw [hfact, hroots_eq, hT, Multiset.map_bind, Multiset.prod_bind]
    show (M.divisors.val.map fun a => ((((Finset.range (M / a)).filter
        (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1)).val.map
        (fun b => sv K ζ a b)).map (fun r => Polynomial.X - Polynomial.C r)).prod).prod
      = ∏ a ∈ M.divisors, ∏ b ∈ (Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1),
          (Polynomial.X - Polynomial.C (sv K ζ a b))
    simp only [Multiset.map_map, Function.comp]
    rfl

end RValCore
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"

end ModularCurve.W1
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"
namespace ModularCurve p2m_export "ModularCurve" "qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd qExpand_one_apply qExpand_congr qExpand_qExpand jq coeff_jq_neg_one coeff_jq_of_lt jqN dedekindPsi dedekindPsi_one evalAtJ_X ModularPolynomialData modularFunctionField jq_mem jGen modularFunctionFieldFull jqd_mem_full modularFunctionField_le_full coeffEmb coeffEmb_coeff qTwist qTwist_coeff qTwist_one_apply qTwist_qTwist qTwist_qExpand EvalSymm coeffMap_qExpand PhiGen.splits_prime_at_slot exists_phiIrreducible_evalSymm finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime_pow dedekindPsi_mul_of_coprime functionFieldGeneration_of_squarefree functionFieldGeneration_iff_full_eq" end ModularCurve
p2m_open_scoped "ModularCurve" in
private theorem ModularCurve.minpoly_jqN_map_eq_prod_slots {K : Type*} [Field K] [Algebra ℚ K]
    (M : ℕ) [NeZero M] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) M)
    (hall : ∀ d : ℕ, d ∣ M → ∀ [NeZero d],
      Module.finrank (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
          (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
            ({jqN d} : Set (LaurentSeries ℚ))) = dedekindPsi d
        ∧ modularFunctionField d = modularFunctionFieldFull d) :
    (minpoly (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) (jqN M)).map
        (((coeffEmb K).comp (qExpand ℚ M)).comp
          (algebraMap (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ)))
            (LaurentSeries ℚ)))
      = ∏ a ∈ M.divisors, ∏ b ∈ (Finset.range (M / a)).filter
          (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1),
          (Polynomial.X - Polynomial.C (if h : a = 0 then 0 else
            letI : NeZero a := ⟨h⟩
            qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq)))) :=
  ModularCurve.W1.rval_aux M ζ hζ hall

end
p2m_reactivate "P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve.W1"

p2m_open "ModularCurve~dedekindPsi_prime~coeffEmb_qExpand~jqN_prime_not_mem_adjoin" in open _root_.P2MW.S_ModularCurve_minpoly_jqN_map_eq_prod_slots.ModularCurve in

theorem solution {K : Type*} [Field K] [Algebra ℚ K] (M : ℕ) [NeZero M] (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) M) (hall : ∀ d : ℕ, d ∣ M → ∀ [NeZero d], Module.finrank (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) ({jqN d} : Set (LaurentSeries ℚ))) = dedekindPsi d ∧ modularFunctionField d = modularFunctionFieldFull d) : (minpoly (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) (jqN M)).map (((coeffEmb K).comp (qExpand ℚ M)).comp (algebraMap (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) (LaurentSeries ℚ))) = ∏ a ∈ M.divisors, ∏ b ∈ (Finset.range (M / a)).filter (fun b => Nat.gcd (Nat.gcd a b) (M / a) = 1), (Polynomial.X - Polynomial.C (if h : a = 0 then 0 else letI : NeZero a := ⟨h⟩; qExpand K (a * a) (qTwist (ζ ^ (b * a)) (coeffEmb K jq)))) :=
  ModularCurve.minpoly_jqN_map_eq_prod_slots M ζ hζ hall

#print axioms solution
