module

public import NewmanParity.LevelSixFaberHecke
public import NewmanParity.LevelSixHeckeTrace
import all NewmanParity.LevelSixOrientedTraces

/-!
# Hecke recurrence for the actual Faber CM traces

The analytic operator on Faber polynomials and the geometric operator on the
weighted CM orbit sum give the same determinant trace. At a good prime the
Legendre term occurs on the discriminant side only.
-/

public section

open scoped BigOperators

namespace NewmanParity

/-- The extended projectively weighted CM trace of the analytic Faber polynomial. -/
noncomputable def levelSixFaberWeightedTrace {d : ℕ} (hd : 0 < d) (m : ℕ) : ℂ :=
  levelSixWeightedTrace hd (levelSixFaber ℂ m).eval

/-- The good-prime recurrence, including the imprimitive lower-discriminant
term when `p² ∣ d`. It holds throughout the split progression. -/
theorem levelSixFaberWeightedTrace_prime {d p m : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) [Fact p.Prime] (hc : p.Coprime 6) :
    let hp : p.Prime := Fact.out
    levelSixFaberWeightedTrace hd (m * p) +
      (if p ∣ m then (p : ℂ) * levelSixFaberWeightedTrace hd (m / p) else 0) =
    levelSixFaberWeightedTrace (Nat.mul_pos hd (pow_pos hp.pos 2)) m +
      (legendreSym p (-(d : ℤ)) : ℂ) * levelSixFaberWeightedTrace hd m +
      (if h : p ^ 2 ∣ d then
        (p : ℂ) * levelSixFaberWeightedTrace (levelSixHeckeLowerDiscriminant_pos hd hp.pos h) m
      else 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hg := levelSixDeterminantWeightedTrace_prime hd hD hc (levelSixFaber ℂ m).eval
  dsimp only at hg
  rw [levelSixDeterminantWeightedTrace_eq_weightedTrace_of_pointwise_eq hd hp.pos _
    (fun x ↦ (levelSixFaber ℂ (m * p)).eval x +
      if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval x else 0)
    (levelSixDeterminantHecke_levelSixFaber hp hc)] at hg
  unfold levelSixFaberWeightedTrace
  rw [← hg]
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixWeightedTrace
  by_cases hm : p ∣ m
  · simp only [ite_eq_left hm, add_div, ← mul_div_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  · simp only [ite_eq_right hm, add_zero]

end NewmanParity
