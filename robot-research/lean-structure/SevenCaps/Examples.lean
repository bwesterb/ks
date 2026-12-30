import SevenCaps.General
import CapCircles.Examples

/-!
# Controls
-/

open TriangleRules Exchange Exchange.Examples CapCircles

namespace SevenCaps.Examples

/-- **The hypotheses can be met.**  A list of 22 bases that force a ray to 0 and cover the cap around it; the theorem gives
`8 ≤ 22`. -/
theorem met : ∃ (x : Fin 64 → E) (F : Finset (Finset (Fin 64))), Cutting.IsRays x ∧ (∀ t ∈ F, IsBase x t ∧ 0 ∉ t) ∧
    Cutting.Forces x F 0 ∧ CoversCap x F (x 0) ∧ F.card = 22 := by
  obtain ⟨x, F, h1, h2, h3, h4, h5, _⟩ := CapCircles.Examples.cover22
  exact ⟨x, F, h1, h2, h3, h4, h5⟩

/-- **The number cannot be raised at will**: a forced 0 does not need 23 bases. -/
theorem not_23 : ¬Cutting.BasePrice 23 := fun h => by
  obtain ⟨x, F, h1, h2, h3, _, h5⟩ := met
  have := h x 0 F h1 h2 h3
  omega

/-- **The cover is needed**: one base covers one direction of the cap (here (1,1,1) itself). -/
theorem one_direction : IsBase Cutting.Examples.axes {0, 1, 2} ∧
    InGap Cutting.Examples.axes {0, 1, 2} (vec (1, 1, 1)) := CapCircles.Examples.one_direction

/-- **The triples must be bases**: with an arbitrary finite set of rays (here the empty one) a single gap covers. -/
theorem bases_needed (p : E) : CoversCap Cutting.Examples.axes {∅} p ∧ ({∅} : Finset (Finset (Fin 3))).card = 1 :=
  ⟨fun _ _ => ⟨∅, by simp, fun _ h => absurd h (by simp)⟩, rfl⟩

/-- **The checker refuses.**  With the target for eight bases (`7/8` of the limit) the first accepted part of the tree
fails, and the table with one half width made too large fails. -/
theorem refuses : triOK law (lim * 7 / 8) c2_1_1_1 4 1 1 1 true table.left.right table.left.right table.left.right = false ∧
    chordOK 3393 0 0 1073741824 1073741824 1073741824 1073741824 300000 300000 = false := by decide +kernel

/-- **The cells must cover**: a tree that skips a cell with ordered points is refused. -/
theorem no_skip : triOK law lim (.split .skip .skip .skip .skip) 1 0 0 0 true table table table = false := by decide +kernel

end SevenCaps.Examples
