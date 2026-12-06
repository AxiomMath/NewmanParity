module

public import NewmanParity.CMExample47
import all NewmanParity.CMExample47
import all NewmanParity.CMExample23
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The algebraic diagonal of the degree-twelve correspondence

These polynomial identities identify the possible classical `j`-values
at a fixed point of the degree-twelve correspondence. The diagonal in
its rational parameter is factored first. Each factor is then transported
to the ordinary level-six coordinate and to a polynomial in `j`.
-/

public section

open UpperHalfPlane

namespace NewmanParity

private noncomputable def parameterFactor1 (w : ℂ) : ℂ :=
  w ^ 2 + 3

private noncomputable def coordinateFactor1 (x : ℂ) : ℂ :=
  x - 3

private noncomputable def parameterFactor2 (w : ℂ) : ℂ :=
  w ^ 2 + 6 * w - 3

private noncomputable def coordinateFactor2 (x : ℂ) : ℂ :=
  x ^ 2 - 12 * x + 9

private noncomputable def parameterFactor3 (w : ℂ) : ℂ :=
  w ^ 4 + 4 * w ^ 3 + 14 * w ^ 2 - 12 * w + 9

private noncomputable def coordinateFactor3 (x : ℂ) : ℂ :=
  x ^ 4 - 16 * x ^ 3 + 86 * x ^ 2 - 144 * x + 81

private noncomputable def parameterFactor4 (w : ℂ) : ℂ :=
  w ^ 6 - 8 * w ^ 5 + 9 * w ^ 4 + 80 * w ^ 3 + 27 * w ^ 2 - 72 * w + 27

private noncomputable def coordinateFactor4 (x : ℂ) : ℂ :=
  x ^ 6 - 18 * x ^ 5 + 71 * x ^ 4 + 100 * x ^ 3 + 639 * x ^ 2 - 1458 * x + 729

private noncomputable def parameterFactor5 (w : ℂ) : ℂ :=
  w ^ 6 - 6 * w ^ 5 + 2 * w ^ 4 + 25 * w ^ 3 + 6 * w ^ 2 + 9 * w + 27

private noncomputable def coordinateFactor5 (x : ℂ) : ℂ :=
  x ^ 6 + 3 * x ^ 5 - 34 * x ^ 4 - 439 * x ^ 3 + 2844 * x ^ 2 - 2592 * x + 729

private noncomputable def parameterFactor6 (w : ℂ) : ℂ :=
  w ^ 8 + 3 * w ^ 7 - 9 * w ^ 6 - 99 * w ^ 5 + 144 * w ^ 4 + 297 * w ^ 3 - 81 * w ^ 2 - 81 * w + 81

private noncomputable def coordinateFactor6 (x : ℂ) : ℂ :=
  x ^ 8 - 27 * x ^ 7 + 963 * x ^ 6 - 14337 * x ^ 5 + 81648 * x ^ 4 - 129033 * x ^ 3 + 78003 * x ^ 2
    - 19683 * x + 6561

private noncomputable def parameterFactor7 (w : ℂ) : ℂ :=
  w ^ 10 - 4 * w ^ 9 + 25 * w ^ 8 + 3 * w ^ 7 - 269 * w ^ 6 - 340 * w ^ 5 + 1338 * w ^ 4
    + 1323 * w ^ 3 - 810 * w ^ 2 - 486 * w + 243

private noncomputable def coordinateFactor7 (x : ℂ) : ℂ :=
  x ^ 10 - 96 * x ^ 9 + 3556 * x ^ 8 - 54063 * x ^ 7 + 348970 * x ^ 6 - 887284 * x ^ 5
    + 1352385 * x ^ 4 - 1093743 * x ^ 3 + 80919 * x ^ 2 + 223074 * x + 59049

private theorem diagonal_factors (w : ℂ) :
    (w - 1) ^ 11 * (w + 1) ^ 2 * (w + 3) * diagonal47SourceNumerator w -
      diagonal47TargetNumerator w * w ^ 11 * (w - 3) ^ 2 =
    parameterFactor1 w * (parameterFactor2 w * (parameterFactor3 w * (parameterFactor4 w *
      (parameterFactor5 w * (parameterFactor6 w * parameterFactor7 w))))) := by
  unfold diagonal47SourceNumerator diagonal47TargetNumerator
    parameterFactor1 parameterFactor2 parameterFactor3 parameterFactor4
    parameterFactor5 parameterFactor6 parameterFactor7
  ring

private theorem coordinate_root_of_parameter1 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor1 w = 0) : coordinateFactor1 x = 0 := by
  have he : (w ^ 2 - 1) ^ 2 * coordinateFactor1 ((w ^ 2 - 9) / (w ^ 2 - 1)) ^ 2 =
      (4) * parameterFactor1 w * parameterFactor1 (-w) := by
    unfold coordinateFactor1 parameterFactor1
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd))

private theorem coordinate_root_of_parameter2 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor2 w = 0) : coordinateFactor2 x = 0 := by
  have he : (w ^ 2 - 1) ^ 2 * coordinateFactor2 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (-2) * parameterFactor2 w * parameterFactor2 (-w) := by
    unfold coordinateFactor2 parameterFactor2
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem coordinate_root_of_parameter3 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor3 w = 0) : coordinateFactor3 x = 0 := by
  have he : (w ^ 2 - 1) ^ 4 * coordinateFactor3 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (8) * parameterFactor3 w * parameterFactor3 (-w) := by
    unfold coordinateFactor3 parameterFactor3
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem coordinate_root_of_parameter4 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor4 w = 0) : coordinateFactor4 x = 0 := by
  have he : (w ^ 2 - 1) ^ 6 * coordinateFactor4 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (64) * parameterFactor4 w * parameterFactor4 (-w) := by
    unfold coordinateFactor4 parameterFactor4
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem coordinate_root_of_parameter5 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor5 w = 0) : coordinateFactor5 x = 0 := by
  have he : (w ^ 2 - 1) ^ 6 * coordinateFactor5 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (512) * parameterFactor5 w * parameterFactor5 (-w) := by
    unfold coordinateFactor5 parameterFactor5
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem coordinate_root_of_parameter6 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor6 w = 0) : coordinateFactor6 x = 0 := by
  have he : (w ^ 2 - 1) ^ 8 * coordinateFactor6 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (4096) * parameterFactor6 w * parameterFactor6 (-w) := by
    unfold coordinateFactor6 parameterFactor6
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem coordinate_root_of_parameter7 {x w : ℂ}
    (hd : w ^ 2 - 1 ≠ 0) (hx : x = (w ^ 2 - 9) / (w ^ 2 - 1))
    (hf : parameterFactor7 w = 0) : coordinateFactor7 x = 0 := by
  have he : (w ^ 2 - 1) ^ 10 * coordinateFactor7 ((w ^ 2 - 9) / (w ^ 2 - 1)) =
      (32768) * parameterFactor7 w * parameterFactor7 (-w) := by
    unfold coordinateFactor7 parameterFactor7
    field_simp
    ring
  rw [← hx, hf, mul_zero, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hd)

private theorem source_certificate1 (x : ℂ) :
    (sourceNumerator x) - 54000 * (sourceDenominator x) =
      coordinateFactor1 x * (
        (x ^ 2 - 42 * x + 9) *
        (x ^ 3 - 9 * x ^ 2 + 243 * x - 243) *
        (x ^ 6 - 53262 * x ^ 5 + 303831 * x ^ 4 - 1153764 * x ^ 3 + 693279 * x ^ 2 + 118098 * x
          + 59049)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor1
  ring

private theorem root_of_coordinate1 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor1 x = 0) :
    j - 54000 = 0 := by
  have h := source_certificate1 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 1 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate2 (x : ℂ) :
    (sourceNumerator x) ^ 2 - 2835810000 * (sourceNumerator x) * (sourceDenominator x)
      + 6549518250000 * (sourceDenominator x) ^ 2 =
      coordinateFactor2 x * (
        (x ^ 4 - 1428 * x ^ 3 + 12150 * x ^ 2 - 12852 * x + 81) *
        (x ^ 6 - 252 * x ^ 5 + 4131 * x ^ 4 - 21384 * x ^ 3 + 37179 * x ^ 2 - 78732 * x + 59049) *
        (x ^ 12 - 2835806940 * x ^ 11 - 29555387406 * x ^ 10 + 614804664564 * x ^ 9
          + 9300170464191 * x ^ 8 - 131378707283256 * x ^ 7 + 317504052227196 * x ^ 6
          - 313863030184824 * x ^ 5 + 293367607844751 * x ^ 4 - 260408154116844 * x ^ 3
          + 84348930584754 * x ^ 2 + 534640274820 * x + 3486784401)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor2
  ring

private theorem root_of_coordinate2 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor2 x = 0) :
    j ^ 2 - 2835810000 * j + 6549518250000 = 0 := by
  have h := source_certificate2 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate3 (x : ℂ) :
    (sourceNumerator x) ^ 2 - 52250000 * (sourceNumerator x) * (sourceDenominator x)
      + 12167000000 * (sourceDenominator x) ^ 2 =
      coordinateFactor3 x * (
        (x ^ 4 + 72 * x ^ 3 - 810 * x ^ 2 - 5832 * x + 6561) *
        (x ^ 8 - 52249032 * x ^ 7 + 254246364 * x ^ 6 + 466052616 * x ^ 5 - 338823162 * x ^ 4
          - 1371353976 * x ^ 3 + 2871907164 * x ^ 2 - 1874923848 * x + 43046721) *
        (x ^ 8 + 344 * x ^ 7 + 130428 * x ^ 6 - 2967896 * x ^ 5 + 20823334 * x ^ 4
          - 26711064 * x ^ 3 + 10564668 * x ^ 2 + 250776 * x + 6561)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor3
  ring

private theorem root_of_coordinate3 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor3 x = 0) :
    j ^ 2 - 52250000 * j + 12167000000 = 0 := by
  have h := source_certificate3 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate4 (x : ℂ) :
    (sourceNumerator x) ^ 3 - 1122662608 * (sourceNumerator x) ^ 2 * (sourceDenominator x)
      + 270413882112 * (sourceNumerator x) * (sourceDenominator x) ^ 2
      - 653249011576832 * (sourceDenominator x) ^ 3 =
      coordinateFactor4 x * (
        (x ^ 6 - 18 * x ^ 5 + 33615 * x ^ 4 - 335340 * x ^ 3 + 833247 * x ^ 2 - 1062882 * x
          + 531441) *
        (x ^ 12 - 1122661548 * x ^ 11 - 88838399646 * x ^ 10 - 2428696389564 * x ^ 9
          + 65256400409679 * x ^ 8 - 331857293659992 * x ^ 7 + 806909078156508 * x ^ 6
          - 1149435266010840 * x ^ 5 + 1042134899956911 * x ^ 4 - 607585354170876 * x ^ 3
          + 211334002544610 * x ^ 2 - 34519165569900 * x + 282429536481) *
        (x ^ 12 + 1028 * x ^ 11 + 1072530 * x ^ 10 - 3661676 * x ^ 9 - 85685345 * x ^ 8
          + 29524360 * x ^ 7 + 3378543292 * x ^ 6 + 265719240 * x ^ 5 - 6940512945 * x ^ 4
          - 2669361804 * x ^ 3 + 7036869330 * x ^ 2 + 60702372 * x + 531441)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor4
  ring

private theorem root_of_coordinate4 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor4 x = 0) :
    j ^ 3 - 1122662608 * j ^ 2 + 270413882112 * j - 653249011576832 = 0 := by
  have h := source_certificate4 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 3 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate5 (x : ℂ) :
    (sourceNumerator x) ^ 3 + 3491750 * (sourceNumerator x) ^ 2 * (sourceDenominator x)
      - 5151296875 * (sourceNumerator x) * (sourceDenominator x) ^ 2
      + 12771880859375 * (sourceDenominator x) ^ 3 =
      coordinateFactor5 x * (
        (x ^ 6 - 158 * x ^ 5 + 23367 * x ^ 4 + 40700 * x ^ 3 + 210303 * x ^ 2 - 12798 * x + 729) *
        (x ^ 6 - 32 * x ^ 5 + 316 * x ^ 4 - 439 * x ^ 3 - 306 * x ^ 2 + 243 * x + 729) *
        (x ^ 6 + 3493962 * x ^ 5 - 12730689 * x ^ 4 + 25179660 * x ^ 3 - 23416209 * x ^ 2
          + 7203978 * x + 531441) *
        (x ^ 12 + 27 * x ^ 11 + 3494502 * x ^ 10 + 122259861 * x ^ 9 + 2824772940 * x ^ 8
          - 79461294516 * x ^ 7 + 752851543743 * x ^ 6 - 2606555484054 * x ^ 5
          + 4568548499730 * x ^ 4 - 4733890955091 * x ^ 3 + 3162513451707 * x ^ 2
          - 1349385563187 * x + 282429536481)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor5
  ring

private theorem root_of_coordinate5 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor5 x = 0) :
    j ^ 3 + 3491750 * j ^ 2 - 5151296875 * j + 12771880859375 = 0 := by
  have h := source_certificate5 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 3 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate6 (x : ℂ) :
    (sourceNumerator x) ^ 4 + 331531596 * (sourceNumerator x) ^ 3 * (sourceDenominator x)
      - 429878960946 * (sourceNumerator x) ^ 2 * (sourceDenominator x) ^ 2
      + 109873509788637459 * (sourceNumerator x) * (sourceDenominator x) ^ 3
      + 20919104368024767633 * (sourceDenominator x) ^ 4 =
      coordinateFactor6 x * (
        (x ^ 4 + 684 * x ^ 3 - 2826 * x ^ 2 + 6156 * x + 81) *
        (x ^ 12 + 331533540 * x ^ 11 - 31044636558 * x ^ 10 + 1078931725236 * x ^ 9
          - 4179136486977 * x ^ 8 + 23932729603656 * x ^ 7 - 25048640833668 * x ^ 6
          - 40638821350392 * x ^ 5 + 98267776927119 * x ^ 4 - 74750286642732 * x ^ 3
          + 21716984651058 * x ^ 2 - 283591797948 * x + 3486784401) *
        (x ^ 24 + 135 * x ^ 23 + 331543368 * x ^ 22 + 47408648031 * x ^ 21 + 3603905693361 * x ^ 20
          - 190881562640859 * x ^ 19 + 3607806641107887 * x ^ 18 - 43656799505459940 * x ^ 17
          + 415060067392383087 * x ^ 16 - 2668244332688309727 * x ^ 15
          + 7822266361744109283 * x ^ 14 + 6440418682365285639 * x ^ 13
          - 56479490078717023560 * x ^ 12 - 326156524245391983615 * x ^ 11
          + 2841001764127645064931 * x ^ 10 - 8954403607956492156987 * x ^ 9
          + 15723465677211888045243 * x ^ 8 - 16490416206614456134908 * x ^ 7
          + 9765565666319970690525 * x ^ 6 - 2350893359232931343562 * x ^ 5
          - 349770531787106951637 * x ^ 4 + 50131608189197706414 * x ^ 3
          + 217036842639460728966 * x ^ 2 - 93208768519436454141 * x + 12157665459056928801)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor6
  ring

private theorem root_of_coordinate6 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor6 x = 0) :
    j ^ 4 + 331531596 * j ^ 3 - 429878960946 * j ^ 2 + 109873509788637459 * j
      + 20919104368024767633 = 0 := by
  have h := source_certificate6 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 4 hb)
  rw [mul_zero, ← h]
  field_simp

private theorem source_certificate7 (x : ℂ) :
    (sourceNumerator x) ^ 5 + 2257834125 * (sourceNumerator x) ^ 4 * (sourceDenominator x)
      - 9987963828125 * (sourceNumerator x) ^ 3 * (sourceDenominator x) ^ 2
      + 5115161850595703125 * (sourceNumerator x) ^ 2 * (sourceDenominator x) ^ 3
      - 14982472850828613281250 * (sourceNumerator x) * (sourceDenominator x) ^ 4
      + 16042929600623870849609375 * (sourceDenominator x) ^ 5 =
      coordinateFactor7 x * (
        (x ^ 10 - 1330 * x ^ 9 + 1739797 * x ^ 8 - 17635864 * x ^ 7 + 251176946 * x ^ 6
          - 1253270188 * x ^ 5 + 2260592514 * x ^ 4 - 1428504984 * x ^ 3 + 1268312013 * x ^ 2
          - 8726130 * x + 59049) *
        (x ^ 10 + 34 * x ^ 9 + 111 * x ^ 8 - 13503 * x ^ 7 + 150265 * x ^ 6 - 887284 * x ^ 5
          + 3140730 * x ^ 4 - 4379103 * x ^ 3 + 2592324 * x ^ 2 - 629856 * x + 59049) *
        (x ^ 10 + 2257839270 * x ^ 9 - 44450349507 * x ^ 8 + 1240862142024 * x ^ 7
          - 2275193018862 * x ^ 6 + 1063313057700 * x ^ 5 - 1212356158542 * x ^ 4
          + 2845024752456 * x ^ 3 - 2113895328147 * x ^ 2 + 492024021030 * x + 3486784401) *
        (x ^ 20 - 333 * x ^ 19 + 2257893306 * x ^ 18 - 733798572516 * x ^ 17
          + 116071706789559 * x ^ 16 - 879412935939210 * x ^ 15 - 12147557988544506 * x ^ 14
          + 83598621521716566 * x ^ 13 + 1130107309848247221 * x ^ 12
          - 14674526017999595982 * x ^ 11 + 80448323906486068767 * x ^ 10
          - 280636877195446997538 * x ^ 9 + 759278749322205253026 * x ^ 8
          - 1715819508579061727586 * x ^ 7 + 3013446492708605743284 * x ^ 6
          - 3706186560407469200790 * x ^ 5 + 2963320237688842497744 * x ^ 4
          - 1451598572320677832329 * x ^ 3 + 417413180760954555501 * x ^ 2
          - 78349399625033541162 * x + 12157665459056928801)) := by
  unfold sourceNumerator sourceDenominator coordinateFactor7
  ring

private theorem root_of_coordinate7 {x j : ℂ} (hj : j = sourceNumerator x / sourceDenominator x)
    (hb : sourceDenominator x ≠ 0) (hf : coordinateFactor7 x = 0) :
    j ^ 5 + 2257834125 * j ^ 4 - 9987963828125 * j ^ 3 + 5115161850595703125 * j ^ 2
      - 14982472850828613281250 * j + 16042929600623870849609375 = 0 := by
  have h := source_certificate7 x
  rw [hf, zero_mul] at h
  rw [hj]
  apply mul_left_cancel₀ (pow_ne_zero 5 hb)
  rw [mul_zero, ← h]
  field_simp

/-- The classical modular invariant at an actual orientation-one form of
discriminant `-47` satisfies one of the polynomials in the diagonal elimination.
The factors before the quintic are excluded by the common reduction at two. -/
theorem cmExample47_root_alternatives (Q : LevelSixOrientedCMForm 47 1) :
    let j := modularJ (Q.val.point (by decide))
    j * (j - 54000) * (j + 32768) * (j - 8000) = 0 ∨
    j - 54000 = 0 ∨
    j ^ 2 - 2835810000 * j + 6549518250000 = 0 ∨
    j ^ 2 - 52250000 * j + 12167000000 = 0 ∨
    j ^ 3 - 1122662608 * j ^ 2 + 270413882112 * j - 653249011576832 = 0 ∨
    j ^ 3 + 3491750 * j ^ 2 - 5151296875 * j + 12771880859375 = 0 ∨
    j ^ 4 + 331531596 * j ^ 3 - 429878960946 * j ^ 2 + 109873509788637459 * j
      + 20919104368024767633 = 0 ∨
    j ^ 5 + 2257834125 * j ^ 4 - 9987963828125 * j ^ 3 + 5115161850595703125 * j ^ 2
      - 14982472850828613281250 * j + 16042929600623870849609375 = 0 := by
  obtain ⟨R, ha, hb, hval⟩ := exists_levelTwelve_rep_discriminant47 Q
  let z := R.point (by decide : 0 < 47)
  let x := levelSixOrdinaryEta z
  change modularJ z = _ at hval
  rw [← hval]
  have he := modularJ_scaleTwelve_point_discriminant47 R ha hb
  rcases levelTwelveCoord_alternatives z with hl | hq
  · exact Or.inl (diagonal47_root_linear z he hl)
  obtain ⟨w, h₁, h₂, hx, hw⟩ := diagonal47_parameter_root z he hq
  have hd : w ^ 2 - 1 ≠ 0 := by
    rw [show w ^ 2 - 1 = (w - 1) * (w + 1) by ring]
    exact mul_ne_zero h₁ h₂
  rw [diagonal_factors] at hw
  simp only [mul_eq_zero] at hw
  rcases hw with h₁ | h₂ | h₃ | h₄ | h₅ | h₆ | h₇
  · exact Or.inr (Or.inl
      (root_of_coordinate1 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter1 hd hx h₁)))
  · exact Or.inr (Or.inr (Or.inl
      (root_of_coordinate2 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter2 hd hx h₂))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (root_of_coordinate3 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter3 hd hx h₃)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (root_of_coordinate4 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter4 hd hx h₄))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (root_of_coordinate5 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter5 hd hx h₅)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (root_of_coordinate6 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter6 hd hx h₆))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (root_of_coordinate7 (source_eq z) (sourceDenominator_ne_zero z)
        (coordinate_root_of_parameter7 hd hx h₇))))))))

end NewmanParity
