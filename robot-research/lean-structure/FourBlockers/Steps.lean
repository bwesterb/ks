import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import FourBlockers.GraphData

/-! # The certificates for the lists of graphs, checked in the kernel: one edge is added at a time -/

namespace FourBlockers

/-- The joined pairs of the graph with the number `M`. -/
def adj (M i j : ℕ) : Bool := Nat.testBit M (10 * i + j)

/-- The digit `i` of `P`: the image of the vertex `i`. -/
def dg (P i : ℕ) : ℕ := P / 10 ^ i % 10

def r10 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def deg (M i : ℕ) : ℕ := (r10.filter fun j => adj M i j).length

/-- `u v` cannot be added: joined, or a degree is three, or a triangle or a ring of four would result. -/
def blocked (M u v : ℕ) : Bool :=
  adj M u v || decide (3 ≤ deg M u) || decide (3 ≤ deg M v) || r10.any (fun a => adj M u a && adj M a v) ||
    r10.any fun a => adj M u a && r10.any fun b => adj M a b && adj M b v

/-- Joined after adding `u v`. -/
def adj' (M u v i j : ℕ) : Bool := adj M i j || (i == u && j == v) || (i == v && j == u)

/-- The renaming `P` makes the graph `M` with the new edge `u v` equal to the graph `M'`. -/
def same (M u v P M' : ℕ) : Bool :=
  decide (r10.map (dg P)).Nodup && r10.all fun i => r10.all fun j => adj' M u v (dg P i) (dg P j) == adj M' i j

def pairs : List (ℕ × ℕ) := r10.flatMap fun u => (r10.filter (u < ·)).map fun v => (u, v)

/-- All ways to add an edge to the graph `M`. -/
def okRow (M : ℕ) (next : List (ℕ × List ℕ)) (c : List (ℕ × ℕ)) : Bool :=
  pairs.zipIdx.all fun p => blocked M p.1.1 p.1.2 ||
    (let q := c.getD p.2 (0, 0); match next[q.1]? with | some G => same M p.1.1 p.1.2 q.2 G.1 | none => false)

def okStep (gs next : List (ℕ × List ℕ)) (cs : List (List (ℕ × ℕ))) : Bool :=
  gs.zipIdx.all fun g => okRow g.1.1 next (cs.getD g.2 [])

set_option maxRecDepth 100000
theorem step0 : okStep graphs0 graphs1 steps0 = true := by decide +kernel
theorem step1 : okStep graphs1 graphs2 steps1 = true := by decide +kernel
theorem step2 : okStep graphs2 graphs3 steps2 = true := by decide +kernel
theorem step3 : okStep graphs3 graphs4 steps3 = true := by decide +kernel
theorem step4 : okStep graphs4 graphs5 steps4 = true := by decide +kernel
theorem step5 : okStep graphs5 graphs6 steps5 = true := by decide +kernel
theorem step6 : okStep graphs6 graphs7 steps6 = true := by decide +kernel

end FourBlockers
