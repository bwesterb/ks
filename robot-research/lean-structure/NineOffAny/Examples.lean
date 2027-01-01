import NineOffAny.Main
import NineOff.Examples

/-!
# Control: an absent axis is needed in the step from frames to extra pairs
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra)
open SixResidual.Peres
namespace NineOffAny
open NineOff

/-- In the 33 rays of Peres (a family without a colouring) the coordinate frame has all its axes in the
family, and two of them are no extra pair: `extra_of_absent` needs the absent axis. -/
theorem absent_needed : IsKS ray ∧ Orthonormal ℝ frame ∧ ∃ u w, u ≠ w ∧ OnAxis ray frame u ∧ OnAxis ray frame w ∧
    ¬Extra (orthGraph ray) u w := by
  have own : ∀ i j, j ≠ i → ⟪frame j, ray (axis i)⟫_ℝ = 0 := fun i j n => frame_orthonormal.2 n
  have h := NineOff.Examples.order_needed
  have adj : ∀ i j, i ≠ j → (orthGraph ray).Adj (axis i) (axis j) := fun i j n =>
    (axes_apart h.1 frame_orthonormal (v := axis i) (w := axis j)
      (by revert i j; decide) (i := i) (j := j) (own i) (own j)).2
  exact ⟨h.1, frame_orthonormal, axis 0, axis 1, (adj 0 1 (by decide)).1, ⟨0, own 0⟩, ⟨1, own 1⟩, fun a =>
    a.2 ⟨_, TwoThreefold.triangle (adj 0 1 (by decide)) (adj 0 2 (by decide)) (adj 1 2 (by decide)), by simp, by simp⟩⟩

end NineOffAny
