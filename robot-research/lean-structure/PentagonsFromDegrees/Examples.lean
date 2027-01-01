import PentagonsFromDegrees.Main
import OddHoles.Rays

/-! # Controls and the case of real rays -/

open Classical Finset
open Pentagons OddHoles TriangleRules

namespace PentagonsFromDegrees.Examples

/-- **29 rays, thirteen bases, 74 right angles**: at least 126 pentagons, and some ray in at least 22. -/
theorem order29 {V : Type} [Fintype V] {G : SimpleGraph V} (h4 : NoFourCycle G) (cov : ∀ x, 1 ≤ rr G x) (n : Fintype.card V = 29) (t : (triangles G).card = 13)
    (m : G.edgeFinset.card = 74) : 126 ≤ (pentagons G).card ∧ ∃ x, 22 ≤ pentAt G x := by
  have c : 126 ≤ (pentagons G).card := table_bound h4 cov (29, 13, 74, 126) (by simp [table]) n t m
  obtain ⟨x, hx⟩ := some_vertex G (k := 21) (by rw [n]; omega)
  exact ⟨c, x, hx⟩

/-- **30 rays, twelve bases, 78 right angles**: at least 159 pentagons, and some ray in at least 27. -/
theorem order30 {V : Type} [Fintype V] {G : SimpleGraph V} (h4 : NoFourCycle G) (cov : ∀ x, 1 ≤ rr G x) (n : Fintype.card V = 30) (t : (triangles G).card = 12)
    (m : G.edgeFinset.card = 78) : 159 ≤ (pentagons G).card ∧ ∃ x, 27 ≤ pentAt G x := by
  have c : 159 ≤ (pentagons G).card := table_bound h4 cov (30, 12, 78, 159) (by simp [table]) n t m
  obtain ⟨x, hx⟩ := some_vertex G (k := 26) (by rw [n]; omega)
  exact ⟨c, x, hx⟩

/-- **Real rays**: the identity for every family, the bounds if every ray is in a base. -/
theorem rays {V : Type} [Fintype V] {x : V → E} (hx : BowTies.IsRays x) : Identity (orthGraph x) ∧ ((∀ v, 1 ≤ rr (orthGraph x) v) → ∀ q ∈ rows, Bound (orthGraph x) q) :=
  ⟨identity (noFourCycle hx), fun cov _ hq => bound (noFourCycle hx) cov hq⟩

/-- The charges of the table, and the minima of section 2: the four quadratics at 6 or 7. -/
theorem charges : (rows.map fun q => [small q 2, small q 3, small q 4, small q 5]) = [[-29, 0, 15, 25], [-32, -1, 15, 25], [-50, -9, 12, 25], [-59, -13, 11, 25]] := by decide
theorem minima : (rows.map fun q => [2, 3, 4, 5].map fun j : ℕ =>
    min ((4 * (j : ℤ) - 5) * 36 + (q.2.2 + 3 - 2 * small q j - 2 * q.2.1) * 6 + 2 * q.1) ((4 * (j : ℤ) - 5) * 49 + (q.2.2 + 3 - 2 * small q j - 2 * q.2.1) * 7 + 2 * q.1)) =
    [[240, 36, 0, 24], [276, 48, 0, 24], [468, 114, 12, 0], [576, 161, 21, 0]] := by decide

/-- A single cycle of length five: both sides of (2) are 5 (`n = m = 5`, degrees two, no triangle, nothing remote). -/
theorem cycle : (5 : ℤ) * 1 = 5 * (2 * (2 + 2)) - 5 * 2 ^ 2 - (5 - 2) * 5 + 0 := by norm_num

end PentagonsFromDegrees.Examples
