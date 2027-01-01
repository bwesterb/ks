import Pentagons.Global

/-! # Pentagons from the degrees and the third sphere (math-model 052i)

For a graph without a four-cycle.  From `Pentagons`: `NoFourCycle G`; `pentagons G`: the vertex sets of the cycles of length five (without a four-cycle the set determines the cycle), so
`C = (pentagons G).card`; `triangles G`, so `T = (triangles G).card`; `rr G x`: the number of triangles through `x`. -/

open Classical
open Pentagons

namespace PentagonsFromDegrees

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- `u` is at distance at least three from `x`; infinite distances are included. -/
def Far (x u : V) : Prop := u ≠ x ∧ ¬G.Adj x u ∧ ¬∃ y, G.Adj x y ∧ G.Adj y u

/-- **H**: the pairs of a vertex `x` and an edge `uv` with both ends at distance at least three from `x`. -/
noncomputable def remote : ℕ := ∑ x, (G.edgeFinset.filter fun e => ∀ u ∈ e, Far G x u).card

/-- `C(x)`: the number of pentagons through `x`. -/
noncomputable def pentAt (x : V) : ℕ := ((pentagons G).filter fun P => x ∈ P).card

/-- **The four rows** `(a, b, c)`. -/
def rows : List (ℤ × ℤ × ℤ) := [(156, 50, 9), (165, 53, 12), (225, 65, 12), (252, 71, 15)]

/-- **The identity (2)**, doubled: `2 · 5C = 2 ∑ d_x d_y (ordered pairs) - 2 ∑ (d² + 3dr - 3r) - 2 (n - 2) m + 2H`; the sum over the edges `xy` of `2 d_x d_y` is the sum over the
vertices `x` of `d_x ∑ d_y` over the neighbours `y` of `x`. -/
def Identity : Prop :=
  5 * ((pentagons G).card : ℤ) = ∑ x, (G.degree x : ℤ) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℤ) -
    ∑ x, ((G.degree x : ℤ) ^ 2 + 3 * G.degree x * rr G x - 3 * rr G x) - (Fintype.card V - 2) * G.edgeFinset.card + remote G

/-- **The inequality (1)** for a row. -/
def Bound (q : ℤ × ℤ × ℤ) : Prop :=
  (2 * q.2.1 + 2 - Fintype.card V) * G.edgeFinset.card - q.1 * Fintype.card V - 3 * q.2.2 * (triangles G).card + remote G ≤ 5 * ((pentagons G).card : ℤ)

/-- **The table**: `n`, `T`, `m` and the lower bound for `C` (the entries that are not zero). -/
def table : List (ℕ × ℕ × ℕ × ℕ) := [
  (29, 13, 68, 24), (29, 13, 70, 56), (29, 13, 72, 87), (29, 13, 74, 126), (29, 15, 68, 10), (29, 15, 70, 41), (29, 15, 72, 73), (29, 15, 74, 112),
  (29, 17, 70, 27), (29, 17, 72, 59), (29, 17, 74, 97),
  (30, 12, 70, 16), (30, 12, 72, 47), (30, 12, 74, 78), (30, 12, 76, 114), (30, 12, 78, 159), (30, 13, 70, 9), (30, 13, 72, 40), (30, 13, 74, 71), (30, 13, 76, 107), (30, 13, 78, 150),
  (30, 15, 72, 26), (30, 15, 74, 57), (30, 15, 76, 93), (30, 15, 78, 134), (30, 17, 72, 11), (30, 17, 74, 42), (30, 17, 76, 78), (30, 17, 78, 119)]

end PentagonsFromDegrees
