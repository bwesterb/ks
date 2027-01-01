import SeventyFive.Main
import SeventyTwo.Examples

/-!
# Controls

* the 13 rays with coordinates 0, 1, -1: 24 right angles, and the weighted bound reads 8356 ≤ 8486, so it does not allow one right angle more;
* without "no two on the same line" the bound is false.
-/

open Finset TriangleRules SeventyTwo
namespace SeventyFive

theorem cube_weighted : (∀ v, 3 ≤ deg (fun v => toE (cube v)) v) ∧
    (336 * angles (fun v => toE (cube v)) : ℤ) + ∑ v, wt (deg (fun v => toE (cube v)) v) = 8356 ∧
    (11 * (Fintype.card (Fin 13) : ℤ) ^ 2 + 529 * Fintype.card (Fin 13) - 250) = 8486 := by
  refine ⟨fun v => ?_, ?_, by norm_num⟩
  · rw [cube_deg]; revert v; decide
  · simp only [cube_deg, cube_angles]; decide

theorem parallel_needed : (∀ v, toE (axes v) ≠ 0) ∧
    ¬(336 * angles (fun v => toE (axes v)) : ℤ) ≤ 11 * (Fintype.card (Fin 12) : ℤ) ^ 2 + 529 * Fintype.card (Fin 12) - 250 := by
  refine ⟨SeventyTwo.parallel_needed.1, ?_⟩
  have := SeventyTwo.parallel_needed.2
  norm_num at this ⊢
  omega

end SeventyFive
