import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Graphs on five vertices, with the kernel

`e i j` for `i < j`: ten truth values.  Vertex 0 is the loose base without contact with the centre of degree four.
-/

namespace ThreeBowTies

/-- The value at an unordered pair. -/
def at2 (e : Fin 10 → Bool) (i j : Fin 5) : Bool :=
  match i.1, j.1 with
  | 0, 1 => e 0 | 1, 0 => e 0 | 0, 2 => e 1 | 2, 0 => e 1 | 0, 3 => e 2 | 3, 0 => e 2 | 0, 4 => e 3 | 4, 0 => e 3
  | 1, 2 => e 4 | 2, 1 => e 4 | 1, 3 => e 5 | 3, 1 => e 5 | 1, 4 => e 6 | 4, 1 => e 6
  | 2, 3 => e 7 | 3, 2 => e 7 | 2, 4 => e 8 | 4, 2 => e 8 | 3, 4 => e 9 | 4, 3 => e 9
  | _, _ => false

def cnt (e : Fin 10 → Bool) : ℕ := ((List.finRange 10).map fun i => (e i).toNat).sum

/-- The orders of the vertices 1, 2, 3, 4. -/
def orders : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(1,2,3,4),(1,2,4,3),(1,3,2,4),(1,3,4,2),(1,4,2,3),(1,4,3,2),(2,1,3,4),(2,1,4,3),(2,3,1,4),(2,3,4,1),(2,4,1,3),(2,4,3,1),
   (3,1,2,4),(3,1,4,2),(3,2,1,4),(3,2,4,1),(3,4,1,2),(3,4,2,1),(4,1,2,3),(4,1,3,2),(4,2,1,3),(4,2,3,1),(4,3,1,2),(4,3,2,1)]

def triples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

/-- The cases of the text: a triangle; five edges: an edge at 0 and one disjoint from it; six edges: the complete
bipartite graph with 0 on the side of two, or with 0 on the side of three. -/
def cases (e : Fin 10 → Bool) : Bool :=
  (triples.any fun t => at2 e t.1 t.2.1 && at2 e t.2.1 t.2.2 && at2 e t.2.2 t.1) ||
  (cnt e == 5 && orders.any fun o => at2 e 0 o.1 && at2 e o.2.1 o.2.2.1) ||
  (cnt e == 6 && orders.any fun o => at2 e 0 o.1 && at2 e 0 o.2.1 && at2 e o.2.2.1 o.2.2.2 && at2 e 0 o.2.2.1) ||
  (cnt e == 6 && orders.any fun o => at2 e 0 o.1 && at2 e 0 o.2.1 && at2 e o.1 o.2.2.1 && at2 e o.1 o.2.2.2 &&
    at2 e o.2.1 o.2.2.1 && at2 e o.2.1 o.2.2.2)

set_option maxRecDepth 100000 in
theorem graphs' : ∀ a b c d e f g h i j : Bool,
    (cnt ![a, b, c, d, e, f, g, h, i, j] < 5 ∨ 7 < cnt ![a, b, c, d, e, f, g, h, i, j]) ∨
      cases ![a, b, c, d, e, f, g, h, i, j] = true := by decide +kernel

theorem graphs (e : Fin 10 → Bool) (h : 5 ≤ cnt e) (h' : cnt e ≤ 7) : cases e = true := by
  have := graphs' (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9)
  have k : (![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9] : Fin 10 → Bool) = e := by
    funext i; fin_cases i <;> rfl
  rw [k] at this
  rcases this with (h1 | h1) | h1
  · omega
  · omega
  · exact h1

end ThreeBowTies
