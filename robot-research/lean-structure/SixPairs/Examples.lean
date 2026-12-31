import SixPairs.General
import FourPairs.Examples

/-!
# Controls

* `nine_needed`: TWELVE bases of whole-number rays that miss a ray `v`, forbid it at one, and contain two rays at right angles to `v` three times each:
  "at most nine" cannot be replaced by "at most twelve" in `at_most_five`.
* `five_reached`: ELEVEN such bases with 3 + 2 occurrences.
* `forces_needed`: nine bases with 3 + 3 occurrences that do not forbid `v`.
* `both_zero_met`: the hypotheses of the corollary `both_zero` can be met.

No list of nine bases that forbids a ray is known to us, so nothing here shows that the hypotheses of
`at_most_five` can be met, or that "five" is the best number for nine bases.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open QuadrantSwitches.Examples (Z3 sys ob good raysOK sets)
open ActivePairs.Examples (mem3 bases_ok forbids ob_iff)
open ActivePairs (cut)
open FourPairs (through)
open FourPairs.Examples (through_eq)

namespace SixPairs.Examples

def L12 : List Z3 := [(1, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, -2, 0), (1, -2, 2), (1, -1, -2), (1, -1, 0), (1, -1, 1), (1, 0, -2), (1, 0, -1), (1, 0, 1), (1, 0, 2), (1, 1, -1), (1, 1, 0), (1, 2, -2), (1, 2, 0), (1, 2, 2), (2, -2, -1), (2, -2, 1), (2, -1, -2), (2, -1, 0), (2, -1, 1), (2, 0, -1), (2, 0, 1), (2, 1, -2), (2, 1, -1), (2, 1, 0), (2, 1, 2), (2, 2, 1)]
def T12 : List (Fin 30 × Fin 30 × Fin 30) := [(3, 8, 26), (2, 10, 11), (2, 9, 24), (1, 4, 27), (2, 12, 23), (1, 7, 14), (1, 16, 21), (3, 13, 22), (17, 19, 25), (15, 18, 28), (5, 20, 29), (6, 8, 14)]
def L11 : List Z3 := [(0, 1, 0), (0, 0, 1), (0, 1, -1), (0, 1, 1), (0, 1, 2), (0, 2, -1), (1, -2, -2), (1, -2, 0), (1, -2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, -2), (1, 2, -1), (1, 2, 0), (2, -2, -1), (2, -1, 0), (2, -1, 2), (2, 1, -1), (2, 1, 0), (2, 1, 2), (2, 2, -1)]
def T11 : List (Fin 28 × Fin 28 × Fin 28) := [(10, 15, 19), (4, 5, 14), (1, 7, 25), (1, 20, 22), (1, 11, 16), (2, 3, 14), (8, 13, 17), (6, 23, 27), (3, 12, 24), (18, 21, 26), (9, 12, 16)]
/-- Nine of the bases of `T12`: all six through `1` or `2` and three others. -/
def T9 : List (Fin 30 × Fin 30 × Fin 30) := (T12.filter fun t => mem3 1 t || mem3 2 t) ++ [(3, 8, 26), (3, 13, 22), (17, 19, 25)]

theorem rays12 : Cutting.IsRays (sys L12 : Fin 30 → E) := cut (QuadrantSwitches.Examples.isRays L12 (by decide +kernel))
theorem rays11 : Cutting.IsRays (sys L11 : Fin 28 → E) := cut (QuadrantSwitches.Examples.isRays L11 (by decide +kernel))

/-- **"Nine" is needed**: twelve bases, none through `0`, forbid `0`; the rays `1` and `2` at right angles to it occur three times each. -/
theorem nine_needed : ∃ (x : Fin 30 → E) (F : Finset (Finset (Fin 30))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card = 12 ∧
    Cutting.Forces x F 0 ∧ ⟪x 0, x 1⟫_ℝ = 0 ∧ ⟪x 0, x 2⟫_ℝ = 0 ∧ (through F 1).card = 3 ∧ (through F 2).card = 3 :=
  ⟨sys L12, sets T12, rays12, bases_ok L12 T12 (by decide +kernel) (by decide +kernel), by decide +kernel,
    forbids L12 T12 (z := 1) (by decide +kernel) (by decide) (by decide +kernel), (ob_iff L12).1 (by decide +kernel), (ob_iff L12).1 (by decide +kernel),
    by rw [through_eq]; decide +kernel, by rw [through_eq]; decide +kernel⟩

/-- **Five occurrences with eleven bases.** -/
theorem five_reached : ∃ (x : Fin 28 → E) (F : Finset (Finset (Fin 28))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card = 11 ∧
    Cutting.Forces x F 0 ∧ ⟪x 0, x 1⟫_ℝ = 0 ∧ ⟪x 0, x 14⟫_ℝ = 0 ∧ (through F 1).card = 3 ∧ (through F 14).card = 2 :=
  ⟨sys L11, sets T11, rays11, bases_ok L11 T11 (by decide +kernel) (by decide +kernel), by decide +kernel,
    forbids L11 T11 (z := 1) (by decide +kernel) (by decide) (by decide +kernel), (ob_iff L11).1 (by decide +kernel), (ob_iff L11).1 (by decide +kernel),
    by rw [through_eq]; decide +kernel, by rw [through_eq]; decide +kernel⟩

/-- **"Forbids" is needed**: nine bases with 3 + 3 occurrences (they do not forbid `0`, by `at_most_five`). -/
theorem forces_needed : ∃ (x : Fin 30 → E) (F : Finset (Finset (Fin 30))), Cutting.IsRays x ∧ (∀ t ∈ F, Exchange.IsBase x t ∧ 0 ∉ t) ∧ F.card = 9 ∧
    ⟪x 0, x 1⟫_ℝ = 0 ∧ ⟪x 0, x 2⟫_ℝ = 0 ∧ (through F 1).card + (through F 2).card = 6 ∧ ¬Cutting.Forces x F 0 := by
  have b := bases_ok L12 T9 (o := 0) (by decide +kernel) (by decide +kernel)
  have c : (through (sets T9) 1).card + (through (sets T9) 2).card = 6 := by rw [through_eq, through_eq]; decide +kernel
  have h1 : ⟪sys L12 (0 : Fin 30), sys L12 (1 : Fin 30)⟫_ℝ = 0 := (ob_iff L12).1 (by decide +kernel)
  have h2 : ⟪sys L12 (0 : Fin 30), sys L12 (2 : Fin 30)⟫_ℝ = 0 := (ob_iff L12).1 (by decide +kernel)
  have n : (sets T9).card = 9 := by decide +kernel
  refine ⟨sys L12, sets T9, rays12, b, n, h1, h2, c, fun hf => ?_⟩
  have := at_most_five rays12 (fun t ht => (b t ht).1) n.le hf h1 h2 (by decide)
  omega

/-- **The corollary at work**: in these nine bases `1` and `2` can both be 0. -/
theorem both_zero_met : ∃ c : Set (Fin 30), Cutting.NoRightAngle (sys L12 : Fin 30 → E) c ∧ (∀ t ∈ sets T9, ∃ a ∈ t, a ∈ c) ∧ 1 ∉ c ∧ 2 ∉ c :=
  both_zero rays12 (fun t ht => (bases_ok L12 T9 (o := 0) (by decide +kernel) (by decide +kernel) t ht).1) (by decide +kernel) (by decide)
    (by rw [through_eq, through_eq]; decide +kernel)

end SixPairs.Examples
