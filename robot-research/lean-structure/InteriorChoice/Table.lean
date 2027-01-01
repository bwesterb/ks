import Mathlib.Data.List.Range

/-! # The lists of section 2 -/

namespace InteriorChoice.Table

/-- The seven edges of the complete graph on the four octants, 01 twice. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def edge (i : ℕ) : ℕ × ℕ := edges.getD i (9, 9)

/-- The pairs of blockers that can have a common interior: their edges meet, and they are not the two copies of 01. -/
def pairs : List (ℕ × ℕ) := (List.range 7).flatMap fun i => (List.range 7).filterMap fun j =>
  if i < j ∧ (i, j) ≠ (0, 1) ∧ ((edge i).1 = (edge j).1 ∨ (edge i).1 = (edge j).2 ∨ (edge i).2 = (edge j).1 ∨ (edge i).2 = (edge j).2) then some (i, j) else none

/-- The symmetries: permutations of the octants that keep the edge 01, and the exchange of its two copies. -/
def octs : List (List ℕ) := [[0, 1, 2, 3], [0, 1, 3, 2], [1, 0, 2, 3], [1, 0, 3, 2]]

def onEdge (s : List ℕ) (w i : ℕ) : ℕ :=
  if i < 2 then (i + w) % 2 else
    let a := s.getD (edge i).1 9; let b := s.getD (edge i).2 9
    edges.idxOf (min a b, max a b)

def onPair (s : List ℕ) (w : ℕ) (p : ℕ × ℕ) : ℕ :=
  let a := onEdge s w p.1; let b := onEdge s w p.2
  pairs.idxOf (min a b, max a b)

/-- Each symmetry as the list of the bits `2 ^ (image)`. -/
def syms : List (List ℕ) := octs.flatMap fun s => [0, 1].map fun w => pairs.map fun p => 2 ^ onPair s w p

/-- All sets of at most `k` of the numbers from `i` on (`n` of them), each with its eight images as bit masks. -/
def go (ss : List (List ℕ)) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, l => if l.all fun m => l.headD 0 ≤ m then 1 else 0
  | n + 1, k, l => go (ss.map List.tail) n k l + if k = 0 then 0 else go (ss.map List.tail) n (k - 1) (List.zipWith (fun s m => s.headD 0 + m) ss l)

set_option maxRecDepth 100000 in
/-- **The numbers of the text**: sixteen pairs, eight symmetries, and 997 sets of one to five pairs up to symmetry (the count includes the empty set). -/
theorem lists : pairs.length = 16 ∧ syms.length = 8 ∧ go syms 16 5 [0, 0, 0, 0, 0, 0, 0, 0] = 997 + 1 := by decide +kernel

end InteriorChoice.Table
