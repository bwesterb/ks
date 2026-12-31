import ExceptionalTurn.General
import Turns.Examples

/-!
# Controls

* `nine_count`: nine rays with whole coordinates, two bases, three turns: all conditions of (2) hold, and (2) holds with
  equality for the weight `(1 - Y)₊/2`.
* `once_needed`: with one path counted in both directions, (2) is false.
* `third_sharp`: "at most one entry" is false for `Y ≤ 1/3` in place of `Y < 1/3`.
* `cond_needed`: the weight `(1 - Y)₊` does not satisfy (1), and a matrix has the sum 2 > 1 for it.
-/

open scoped InnerProductSpace ENNReal
open TriangleRules Classical

namespace ExceptionalTurn

open Turns

/-- The nine rays. -/
noncomputable abbrev ni : Fin 9 → E := fun i => vec (nine i)

/-- `(1 - Y)₊/2`. -/
noncomputable def half (y : ℝ) : ℝ := max 0 (1 - y) / 2

theorem nine_val {p : Turn (Fin 9)}
    (h : 9 * dot (nine p.y) (nine p.z) ^ 2 = dot (nine p.y) (nine p.y) * dot (nine p.z) (nine p.z))
    (h1 : 2 * dot (nine p.m) (nine p.w) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.w) (nine p.w))
    (h2 : 2 * dot (nine p.m) (nine p.u) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.u) (nine p.u)) :
    sT ni p = 1 / 3 ∧ tT ni p = 1 ∧ uT ni p = 1 := by
  have nz : ∀ i, (dot (nine i) (nine i) : ℝ) ≠ 0 := by
    intro i; exact_mod_cast (by decide : ∀ i, dot (nine i) (nine i) ≠ 0) i
  have e : ∀ i j (k : ℝ), k ≠ 0 → k * (dot (nine i) (nine j) : ℝ) ^ 2 =
      dot (nine i) (nine i) * dot (nine j) (nine j) → cosSq ni i j = 1 / k := by
    intro i j k hk h
    rw [vec_cosSq, div_eq_div_iff (mul_ne_zero (nz i) (nz j)) hk]; linarith
  have q : √(1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have r : ratio √(1 / 2) √(1 / 2) = 1 := by
    unfold ratio; rw [min_self, max_self, div_self]; positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [sT, e _ _ 9 (by norm_num) (by exact_mod_cast h), show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rw [tT, tanNear_eq nine_rays.ne_zero _ _ (X1 := √(1 / 2)) (X2 := √(1 / 2))
      (by rw [e _ _ 2 (by norm_num) (by exact_mod_cast h1), q]) (by rw [q]; norm_num), r]
  · rw [uT, tanNear_eq nine_rays.ne_zero _ _ (X1 := √(1 / 2)) (X2 := √(1 / 2))
      (by rw [e _ _ 2 (by norm_num) (by exact_mod_cast h2), q]) (by rw [q]; norm_num), r]

theorem nine_half {p : Turn (Fin 9)}
    (h : 9 * dot (nine p.y) (nine p.z) ^ 2 = dot (nine p.y) (nine p.y) * dot (nine p.z) (nine p.z))
    (h1 : 2 * dot (nine p.m) (nine p.w) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.w) (nine p.w))
    (h2 : 2 * dot (nine p.m) (nine p.u) ^ 2 = dot (nine p.m) (nine p.m) * dot (nine p.u) (nine p.u)) :
    half (sT ni p / (tT ni p * uT ni p)) = 1 / 3 := by
  obtain ⟨a, b, c⟩ := nine_val h h1 h2
  rw [a, b, c, half]; norm_num

/-- **All conditions of (2) hold, with equality**: `U = 1`, three turns with `Y = 1/3`. -/
theorem nine_count : Weight half ∧ CondOne half ∧ BowTies.IsRays ni ∧ Bases ni nineT ∧
    TurnList ni nineT {turn0, turn1, turn2} ∧ untouched ni nineT = 1 ∧
    ∑ p ∈ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))), half (sT ni p / (tT ni p * uT ni p)) = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := nine_equality 0
  have d1 : turn0 ≠ turn1 := fun h => absurd (congrArg Turn.m h) (by decide)
  have d2 : turn0 ≠ turn2 := fun h => absurd (congrArg Turn.m h) (by decide)
  have d3 : turn1 ≠ turn2 := fun h => absurd (congrArg Turn.m h) (by decide)
  refine ⟨weight_half.1, weight_half.2, h1, h2, ⟨h3, fun p hp q hq h _ => h4 p hp q hq h⟩, nine_untouched, ?_⟩
  rw [Finset.sum_insert (by simp [d1, d2]), Finset.sum_insert (by simp [d3]), Finset.sum_singleton,
    nine_half (by decide) (by decide) (by decide), nine_half (by decide) (by decide) (by decide),
    nine_half (by decide) (by decide) (by decide)]
  norm_num

/-- **Counting every path once is needed.** -/
theorem once_needed : ∃ P : Finset (Turn (Fin 9)), (∀ p ∈ P, IsTurn ni nineT p) ∧
    (untouched ni nineT : ℝ) < ∑ p ∈ P, half (sT ni p / (tT ni p * uT ni p)) := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := nine_count
  have hn : turn0.rev ∉ ({turn0, turn1, turn2} : Finset (Turn (Fin 9))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;> exact absurd (congrArg Turn.y h) (by decide)
  refine ⟨insert turn0.rev {turn0, turn1, turn2}, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact nine_turn (by decide)
    · exact h1.1 p hp
  · rw [Finset.sum_insert hn, h3, nine_half (by decide) (by decide) (by decide), h2]
    norm_num

/-- **`<` in part 3 is needed**: three entries with `Y = 1/3`. -/
theorem third_sharp : ∃ R : Mat, Orth R ∧ (∀ i j, R i j ≠ 0) ∧ ∀ i, Y R i i = ENNReal.ofReal (1 / 3) := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := partTwoSharp (1 / 3) (by norm_num) le_rfl
  rw [F_third] at h4 h5
  exact ⟨R, h1, h2, fun i => by fin_cases i <;> assumption⟩

/-- **Condition (1) is needed**: `(1 - Y)₊` is a weight without it, and some matrix has a sum above 1. -/
theorem cond_needed : Weight (fun y => max 0 (1 - y)) ∧
    ∃ R : Mat, Orth R ∧ 1 < ∑ i, ∑ j, gY (fun y => max 0 (1 - y)) R i j := by
  have w : Weight (fun y => max 0 (1 - y)) :=
    ⟨fun _ _ => le_max_left _ _, fun y z _ h => max_le_max le_rfl (by linarith), fun y h => max_eq_left (by linarith)⟩
  refine ⟨w, ?_⟩
  by_contra h
  push Not at h
  have := (necessary w h).1
  norm_num at this

end ExceptionalTurn
