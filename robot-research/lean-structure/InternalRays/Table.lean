import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # The table of section 3: the pairs of shared rays in the 29 diagrams without a full base

A diagram is three path orders with sum `13 - c` and a cycle length `c` (0: no cycle; 5 to 9).  At most two paths are single bases. -/

namespace InternalRays.Table

/-- An edge of the diagram: the number of its component, and its place there. -/
abbrev Edge := ℕ × ℕ

/-- The diagrams. -/
def diagrams : List (List ℕ × ℕ) :=
  [0, 5, 6, 7, 8, 9].flatMap fun c => (List.range 14).flatMap fun a => (List.range 14).filterMap fun b =>
    if 1 ≤ a ∧ a ≤ b ∧ a + b + c ≤ 13 ∧ b ≤ 13 - c - a - b ∧ 2 ≤ 13 - c - a - b then some ([a, b, 13 - c - a - b], c) else none

/-- The edges: `n - 1` on a path of `n` bases, `c` on the cycle (component 3). -/
def edges (D : List ℕ × ℕ) : List Edge :=
  ((List.range 3).flatMap fun k => (List.range (D.1.getD k 0 - 1)).map fun i => (k, i)) ++ (List.range D.2).map fun i => (3, i)

/-- Two edges share a base. -/
def adj (D : List ℕ × ℕ) (e f : Edge) : Bool :=
  e.1 == f.1 && (e.2 + 1 == f.2 || f.2 + 1 == e.2 || (e.1 == 3 && ((e.2 == 0 && f.2 + 1 == D.2) || (f.2 == 0 && e.2 + 1 == D.2))))

/-- The number of mates in two bases. -/
def deg (D : List ℕ × ℕ) (e : Edge) : ℕ := (edges D).countP (adj D e)

/-- At distance one, two or three. -/
def near (D : List ℕ × ℕ) (e f : Edge) : Bool :=
  adj D e f || (edges D).any fun t => adj D e t && (adj D t f || (edges D).any fun s => adj D t s && adj D s f)

/-- The pairs still to consider with `a ≤ b` mates at the two ends. -/
def pairs (D : List ℕ × ℕ) (a b : ℕ) : ℕ :=
  ((edges D).flatMap fun e => (edges D).map fun f => (e, f)).countP fun p => decide (p.1.1 < p.2.1 ∨ p.1.1 = p.2.1 ∧ p.1.2 < p.2.2) && !near D p.1 p.2 &&
    decide (min (deg D p.1) (deg D p.2) = a ∧ max (deg D p.1) (deg D p.2) = b)

/-- One row: the number of pairs, and of diagrams that have one. -/
def row (a b : ℕ) : ℕ × ℕ := ((diagrams.map fun D => pairs D a b).sum, diagrams.countP fun D => 0 < pairs D a b)

theorem number : diagrams.length = 29 ∧ ∀ D ∈ diagrams, (edges D).length = 10 := by decide +kernel

/-- **The table**, and `145` of `782`. -/
theorem table : row 0 0 = (7, 5) ∧ row 0 1 = (36, 11) ∧ row 0 2 = (130, 14) ∧ row 1 1 = (102, 18) ∧ row 1 2 = (362, 26) ∧ row 2 2 = (145, 23) ∧ 7 + 36 + 130 + 102 + 362 + 145 = 782 := by
  decide +kernel

end InternalRays.Table
