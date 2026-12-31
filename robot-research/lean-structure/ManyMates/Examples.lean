import ManyMates.Main

/-!
# Controls
-/

open TriangleRules

namespace ManyMates

open TurnsHarmonic (jc js F2)

/-- (2) of the text at `X = 1, Y = 0`: the correction there is `35/64`, so it is not void. -/
theorem correction_one : 3000 * (jc 1 + jc 0) - 3000 * (105 / 32 * 1 - 77 / 32) = 3000 * (35 / 64 : ℝ) := by
  norm_num [jc]

/-- The deduction at one end cannot be raised from 1640 to 1641 (centre and centre): `X = (1, 0)`, `Y = (1/2, 1/2)`. -/
theorem ded_sharp : ¬∀ X₁ X₂ Y₁ Y₂ : ℝ, 1641 * ((X₁ - X₂) ^ 2 + (Y₁ - Y₂) ^ 2) ≤
    3000 * (35 / 64) * ((X₁ - Y₁) ^ 2 + (X₁ - Y₂) ^ 2 + (X₂ - Y₁) ^ 2 + (X₂ - Y₂) ^ 2) := by
  intro h
  have := h 1 0 (1 / 2) (1 / 2)
  norm_num at this

/-- The entry 15750 is exact: a centre without blockers whose two bases coincide. -/
theorem centre_sharp (s : Fin 0 → Bool) (r c : ℝ) (h : CentreBound 0 0 s r c) : 15750 ≤ c := by
  obtain ⟨u, v, w, hf⟩ : ∃ u v w : E, Polygon.Frame u v w :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, by
      constructor <;> simp [EuclideanSpace.inner_single_left]⟩
  obtain ⟨M, -, -, h⟩ := h u v w hf 0 fun i => i.elim0
  have hM : M = ∅ := Finset.eq_empty_of_forall_notMem fun p _ => by
    rcases p.1 with (i | i) | i <;> exact i.elim0
  subst hM
  have h0 : (0 : ℝ) ≤ PatternRule.dir.real (WeightedWinners.WLoss u v w ![0, 0] (azi 0 0 0 fun i : Fin 0 => i.elim0)
    (rat 0 0 s r)) := MeasureTheory.measureReal_nonneg
  norm_num [js, F2] at h
  linarith

/-- **The counting**: with the next number of extra pairs each inequality of section 3 holds, so none of the six bounds can be
raised with these tables. -/
theorem margins :
    (10 : ℝ) ^ 7 < 25 * 289060 + 44920 * (2 * 31 - 50) + 15850 * (55 - 4 - 4 - 31) + 86625 + 1922560 ∧
    (10 : ℝ) ^ 7 < 25 * 289060 + 44920 * (2 * 34 - 50) + 15850 * (55 - 4 - 3 - 34) + 86625 + 1730350 ∧
    (10 : ℝ) ^ 7 < 25 * 289060 + 44920 * (2 * 33 - 50) + 15850 * (55 - 4 - 3 - 33) + 86625 + 1792000 ∧
    (10 : ℝ) ^ 7 < 25 * 289060 + 44920 * (2 * 34 - 50) + 15850 * (55 - 4 - 2 - 34) + 86625 + 1704855 ∧
    (10 : ℝ) ^ 7 < 27 * 289060 + 44920 * (2 * 32 - 54) + 15850 * (55 - 3 - 3 - 32) + 86625 + 1441320 ∧
    (10 : ℝ) ^ 7 < 27 * 289060 + 44920 * (2 * 34 - 54) + 15850 * (55 - 3 - 2 - 34) + 86625 + 1300260 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The checker can fail: the same stream with a smaller bound is refused. -/
theorem refused : ManyMatesHigh.progH { ManyMatesHigh.h21 with cap := 384 * 280000 + 1386000 * 3 } [ManyMatesHigh.h21_job] = false := by decide +kernel

/-- **The counting without marks**: with one more extra pair the inequality holds, so the numbers 31 and 32 of `extra_plain` are the
best for these tables. -/
theorem margins_plain :
    (10 : ℝ) ^ 7 < 25 * 289300 + 50400 * (2 * 31 - 2 * 25) + 15850 * (55 - 4 - 31) + 86625 + 1832185 ∧
    (10 : ℝ) ^ 7 < 27 * 289300 + 50400 * (2 * 32 - 2 * 27) + 15850 * (55 - 3 - 32) + 86625 + 1360890 := by
  constructor <;> norm_num

end ManyMates
