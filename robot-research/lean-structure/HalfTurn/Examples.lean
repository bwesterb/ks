import HalfTurn.Main
import HalfTurn.Equality
import FrameRings.Examples

/-! # Controls for the bound of 180 degrees -/

open scoped InnerProductSpace
open Real Quaternion TriangleRules FrameRings

namespace HalfTurn.Examples

/-- The word: `a` about the first axis, a quarter-turn about the second, `90 - a` about the third one. -/
noncomputable def split (a : ℝ) : Word := [(0, a), (1, π / 2), (2, π / 2 - a)]

/-- **180 degrees is attained** by a whole family with three turns, for every `a` from 0 to 90 degrees; so the second
case of `equality` occurs. -/
theorem split_sharp {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) : IsCycling (val (split a)) ∧ cost (split a) = π := by
  constructor
  · have e : (π / 2 - a) / 2 = π / 4 - a / 2 := by ring
    have e' : π / 2 / 2 = π / 4 := by ring
    have s : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    have o := cos_sq_add_sin_sq (a / 2)
    simp only [split, val_cons, val_nil, mul_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [turn, e, e', cos_sub, sin_sub] <;>
      generalize cos (a / 2) = c at * <;> generalize sin (a / 2) = t at * <;> generalize √2 = r at *
    all_goals
      refine Eq.trans (congrArg (· ^ 2) (?_ : _ = (1 / 2 : ℝ))) (by norm_num)
      linear_combination r ^ 2 / 4 * o + s / 4
  · simp only [split, cost_cons, cost_nil]
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [pi_pos]), abs_of_nonneg (by linarith)]; ring

/-- **"Different frames" is needed for more than 180 degrees**: two quarter-turns. -/
theorem strict_needs_different : ¬∀ (n : ℕ) (f : ℕ → Fin 3 → E), (∀ k ≤ n, IsAxes (f k)) →
    (∀ k < n, ∃ i, SameLine (f k i) (f (k + 1) i)) →
    (∃ σ : Equiv.Perm (Fin 3), MovesAll σ ∧ ∀ i, SameLine (f n i) (f 0 (σ i))) →
    π < ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := FrameRings.Examples.half_sharp
  exact absurd h4 (h 2 _ h1 h2 h3).ne'

/-- **"One axis stays at each step" is needed**: without it 135 degrees is enough. -/
theorem needs_pivot : ¬∀ (n : ℕ) (f : ℕ → Fin 3 → E), (∀ k ≤ n, IsAxes (f k)) →
    (∃ σ : Equiv.Perm (Fin 3), MovesAll σ ∧ ∀ i, SameLine (f n i) (f 0 (σ i))) →
    π ≤ ∑ k ∈ Finset.range n, turning (f k) (f (k + 1)) := by
  intro h
  obtain ⟨f, h1, h2, h3⟩ := FrameRings.Examples.easy_sharp
  have := h 1 f h1 h2
  rw [h3] at this
  linarith [pi_pos]

/-- **"All axes move" is needed**: one quarter-turn returns the lines with two axes exchanged. -/
theorem needs_all : ∃ f : ℕ → Fin 3 → E, (∀ k ≤ 1, IsAxes (f k)) ∧ (∀ k < 1, ∃ i, SameLine (f k i) (f (k + 1) i)) ∧
    SameFrame (f 1) (f 0) ∧ ∑ k ∈ Finset.range 1, turning (f k) (f (k + 1)) ≤ π / 2 := by
  obtain ⟨h1, h2, -, -⟩ := FrameRings.Examples.half_sharp
  obtain ⟨i, hi⟩ := h2 0 (by omega)
  refine ⟨FrameRings.Examples.two, fun k hk => h1 k (by omega), fun k hk => h2 k (by omega), ⟨Equiv.swap 1 2, fun i => ?_⟩, ?_⟩
  · have : FrameRings.Examples.two 1 i = FrameRings.Examples.two 0 (Equiv.swap 1 2 i) := by fin_cases i <;> rfl
    rw [this]; exact SameLine.refl _
  · rw [Finset.sum_range_one]
    exact turning_le (h1 0 (by omega)) (h1 1 (by omega)) hi

end HalfTurn.Examples
