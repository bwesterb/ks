import TwoHoles.Main

/-!
# Two obstructions in the second sphere: definitions

Definitions only; main theorems in `Main.lean`, controls in `Examples.lean`.
Source: math-model 052h (`odd-holes/052h-two-obstructions-in-the-second-sphere.md`), by another model.

From `TwoHoles` (052d, 052e): `bases G` (all triangles), `r G v` (number of bases through `v`), `second G x` (the vertices at distance exactly two from `x`),
`far G x` (**`U`**: the number of bases with all members at distance at least three from `x`), `Ring G c` (`c 0, …, c 4` is a pentagon).
From `OddHoles`: `NoFourCycle G` (two different vertices have at most one common neighbour).
-/

open Classical TriangleRules OddHoles TwoHoles

namespace SecondSphere
variable {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)

/-- The *untouched* bases: they avoid `x` and all its neighbours.  Their number is **`D`**. -/
noncomputable def unt : Finset (Finset V) := {t ∈ bases G | ∀ u ∈ t, u ≠ x ∧ ¬G.Adj x u}

/-- `min (r(u) - 1) (r(v) - 1)` for an edge `uv`. -/
noncomputable def cost (e : Sym2 V) : ℕ := e.lift ⟨fun u v => min (r G u - 1) (r G v - 1), fun _ _ => min_comm _ _⟩

/-- **`W = U + ∑ min (r(u) - 1) (r(v) - 1)`**, the sum over the edges `uv` with both ends at distance exactly two from `x`. -/
noncomputable def W : ℕ := far G x + ∑ e ∈ G.edgeFinset with ∀ v ∈ e, v ∈ second G x, cost G e

end SecondSphere
