module

public import NewmanParity.LevelSixHeckePrimeCosets
public import NewmanParity.LevelSixDiagonalOrder
import all NewmanParity.LevelSixDeterminantDiagonal
import all NewmanParity.LevelSixDiagonalInvariance
import all NewmanParity.LevelSixProjectiveCosets
import all NewmanParity.LevelSixOrbitMap
import all NewmanParity.LevelSixTwistFixedForms
import Mathlib.Analysis.Analytic.Constructions

/-!
# The unnormalized determinant operator on Hauptmodul functions

The Hecke operator sums once over each ordinary left coset in the actual
integral determinant correspondence. At a good prime it has a single
term at `pz` and `p` terms at `(z+b)/p`, with no averaging factor.
-/

public section

open Matrix UpperHalfPlane
open scoped BigOperators MatrixGroups

namespace NewmanParity

/-- The sum of a function of the actual translate of the Hauptmodul,
over the ordinary left cosets of the determinant correspondence. -/
noncomputable def levelSixDeterminantHecke {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℂ) (z : ℍ) : ℂ := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  exact ∑ C : LevelSixDeterminantCoset n,
    f (levelSixAnalyticJ z - levelSixDeterminantDiagonalFactor hn C z)

/-- The coset sum can be computed from any complete system of actual
integral representatives. -/
theorem levelSixDeterminantHecke_eq_sum {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (e : ι ≃ LevelSixDeterminantCoset n) (A : ι → LevelSixDeterminantMatrix n)
    (he : ∀ i, e i = Quotient.mk'' (A i)) (f : ℂ → ℂ) (z : ℍ) :
    levelSixDeterminantHecke hn f z = ∑ i, f (levelSixAnalyticJ ((A i).realMatrix hn • z)) := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  unfold levelSixDeterminantHecke
  refine (Fintype.sum_equiv e
    (fun i ↦ f (levelSixAnalyticJ ((A i).realMatrix hn • z)))
    (fun C ↦ f (levelSixAnalyticJ z - levelSixDeterminantDiagonalFactor hn C z)) ?_).symm
  intro i
  rw [he, levelSixDeterminantDiagonalFactor_mk, sub_sub_cancel]

private theorem levelSixDeterminantHecke_invariant_of_equiv {n : ℕ} (hn : 0 < n)
    (g : Equiv.Perm ℍ) (hg : g ∈ levelSixProjectiveGroup)
    (e : LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n)
    (he : ∀ C z, levelSixDeterminantDiagonalFactor hn C (g z) =
      levelSixDeterminantDiagonalFactor hn (e C) z) (f : ℂ → ℂ) (z : ℍ) :
    levelSixDeterminantHecke hn f (g z) = levelSixDeterminantHecke hn f z := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  unfold levelSixDeterminantHecke
  refine Fintype.sum_equiv e _ _ (fun C ↦ ?_)
  rw [levelSixAnalyticJ_invariant hg, he]

/-- The coset sum of a function of the Hauptmodul is invariant under the
actual extended projective group at level six. -/
theorem levelSixDeterminantHecke_invariant {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℂ) (g : levelSixProjectiveGroup) (z : ℍ) :
    levelSixDeterminantHecke hn f (g.val z) = levelSixDeterminantHecke hn f z := by
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply,
    levelSixDeterminantHecke_invariant_of_equiv hn (levelSixGammaPerm γ)
      (levelSixGammaPerm_mem γ) (gammaCosetRightEquiv γ) (diagonalFactor_gammaRight hn γ)]
  have hAtkin (p : Bool) (w : ℍ) :
      levelSixDeterminantHecke hn f (levelSixAtkinPerm p w) = levelSixDeterminantHecke hn f w :=
    levelSixDeterminantHecke_invariant_of_equiv hn (levelSixAtkinPerm p) (levelSixAtkinPerm_mem p)
      (atkinCosetEquiv p) (diagonalFactor_atkin hn p) f w
  cases b <;> cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, hAtkin]

/-- Polynomials of the Hauptmodul give analytic determinant sums on `ℍ`. -/
theorem analyticAt_levelSixDeterminantHecke {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ)
    (hf : ∀ x : ℂ, AnalyticAt ℂ f x) (z : ℍ) :
    AnalyticAt ℂ (levelSixDeterminantHecke hn f ∘ ofComplex) (z : ℂ) := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  change AnalyticAt ℂ (fun w : ℂ ↦ ∑ C : LevelSixDeterminantCoset n,
    f (levelSixAnalyticJ (ofComplex w) - levelSixDeterminantDiagonalFactor hn C (ofComplex w))) _
  apply Finset.analyticAt_fun_sum
  intro C _
  exact (hf _).comp ((analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos).fun_sub
    (analyticAt_levelSixDeterminantDiagonalFactor hn C z))

/-- At a prime not dividing six, the operator has precisely the usual
`p+1` terms with their genuine analytic arguments. -/
theorem levelSixDeterminantHecke_prime {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (f : ℂ → ℂ) (z : ℍ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    levelSixDeterminantHecke hp.pos f z =
      f (levelSixAnalyticJ (ofComplex ((p : ℂ) * (z : ℂ)))) +
        ∑ t : ZMod p, f (levelSixAnalyticJ (ofComplex (((z : ℂ) + (t.val : ℂ)) / (p : ℂ)))) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [levelSixDeterminantHecke_eq_sum hp.pos (levelSixHeckePrimeCosetEquiv hp hc)
    (levelSixHeckePrimeRepresentative p) (levelSixHeckePrimeCosetEquiv_apply hp hc),
    Fintype.sum_option]
  have h (t : Option (ZMod p)) :
      ((levelSixHeckePrimeRepresentative p t).realMatrix hp.pos • z : ℍ) =
        ofComplex (match t with
          | none => (p : ℂ) * (z : ℂ)
          | some b => ((z : ℂ) + (b.val : ℂ)) / (p : ℂ)) := by
    rw [← ofComplex_apply ((levelSixHeckePrimeRepresentative p t).realMatrix hp.pos • z : ℍ),
      (levelSixHeckePrimeRepresentative p t).coe_realMatrix_smul hp.pos z]
    congr 1
    cases t <;> simp [levelSixHeckePrimeRepresentative, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val']
  rw [h none]
  congr 1
  exact Finset.sum_congr rfl (fun t _ ↦ by rw [h (some t)])

end NewmanParity
