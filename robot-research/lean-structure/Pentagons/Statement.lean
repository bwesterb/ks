import OddHoles.Statement

/-!
# Pentagons at a triangle of a graph without a four-cycle: definitions

Definitions only; main theorems in `Main.lean`, controls in `Examples.lean`.
Source: math-model 052b (`odd-holes/052b-pentagons-at-a-base.md`), by another model.

From other libraries: `OddHoles.NoFourCycle G` (no cycle of length four, not even with chords: two different vertices have at most one
common neighbour); `orthGraph x` (joined: different rays, orthogonal), `IsKS x` (Kochen-Specker system) from `lean-rules`.
-/

open Classical TriangleRules

namespace Pentagons
variable {V : Type}

/-- `P` is the vertex set of a cycle of length five.  Without a four-cycle such a cycle has no chord, and the set determines the cycle
(`pentagon_iff_hole`), so these sets count the unoriented pentagons. -/
def IsPentagon (G : SimpleGraph V) (P : Finset V) : Prop :=
  ∃ a b c d e : V, [a, b, c, d, e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a ∧ P = {a, b, c, d, e}

section Counts
variable [Fintype V] (G : SimpleGraph V)

/-- The pentagons; their number is **C₅**. -/
noncomputable def pentagons : Finset (Finset V) := {P | IsPentagon G P}

/-- All triangles; their number is **T**. -/
noncomputable def triangles : Finset (Finset V) := G.cliqueFinset 3

/-- **r**: the number of triangles through `x`. -/
noncomputable def rr (x : V) : ℕ := {t ∈ triangles G | x ∈ t}.card

/-- **e** `= d - 2r`: the number of extra neighbours (`degree_eq`: nothing is cut off by the subtraction). -/
noncomputable def ee (x : V) : ℕ := G.degree x - 2 * rr G x

/-- The vertices at distance two from `x`. -/
noncomputable def second (x : V) : Finset V := {z | z ≠ x ∧ ¬G.Adj x z ∧ ∃ u, G.Adj x u ∧ G.Adj u z}

/-- **s**: the number of vertices at distance two. -/
noncomputable def ss (x : V) : ℕ := (second G x).card

/-- **P**: the vertices outside `B` with a neighbour in `B`. -/
noncomputable def near (B : Finset V) : Finset V := {z | z ∉ B ∧ ∃ x ∈ B, G.Adj z x}

/-- **I**: the vertices outside `B` without a neighbour in `B`. -/
noncomputable def far (B : Finset V) : Finset V := {z | z ∉ B ∧ ∀ x ∈ B, ¬G.Adj z x}

/-- **k(z)**: the number of neighbours of `z` in `P`. -/
noncomputable def kk (B : Finset V) (z : V) : ℕ := {u ∈ near G B | G.Adj z u}.card

/-- **C(B)**: the number of pentagons that contain two vertices of `B`, so use an edge of `B`. -/
noncomputable def through (B : Finset V) : ℕ := {P ∈ pentagons G | 2 ≤ (P ∩ B).card}.card

/-- **P₅** `= ∑ C(B)` over all triangles `B`. -/
noncomputable def total : ℕ := ∑ B ∈ triangles G, through G B

/-- A mate of `x`: a neighbour in a common triangle. -/
def Mate (x u : V) : Prop := G.Adj x u ∧ ∃ w, G.Adj x w ∧ G.Adj u w

/-- A shared vertex: in two triangles or more. -/
def Shared (x : V) : Prop := 2 ≤ rr G x

/-- **z**: the number of shared mates. -/
noncomputable def zz (x : V) : ℕ := ({u | Mate G x u ∧ Shared G u} : Finset V).card

/-- **M**: extra ends at shared vertices. -/
noncomputable def numEnds : ℕ := ∑ x with Shared G x, ee G x

/-- **L**: occurrences of vertices beyond the second. -/
noncomputable def beyond : ℕ := ∑ x with Shared G x, (rr G x - 2)

/-- **b**: the number of triangles with exactly two shared vertices. -/
noncomputable def twoShared : ℕ := {t ∈ triangles G | ({x ∈ t | Shared G x} : Finset V).card = 2}.card

end Counts
end Pentagons
