import PendantPairs.Table

/-! # The table of section 3, over the 78 patterns of 094e -/

namespace OrdinaryExtra.Table
open PendantPairs.Table

/-- Two edges share a base. -/
def adj (e f : Edge) : Bool := (e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2) && !(e.1 == f.1 && e.2 == f.2)

/-- The pairs of edges at distance more than three, as the pair of their numbers of mates, the smaller one first. -/
def far (l : List Edge) : List (ℕ × ℕ) :=
  let near := fun e f => adj e f || l.any fun t => adj e t && (adj t f || l.any fun s => adj t s && adj s f)
  let z := fun e => l.countP (adj e)
  (List.range l.length).flatMap fun i => (List.range i).filterMap fun j =>
    let e := l.getD i ((0, 0), (0, 0)); let f := l.getD j ((0, 0), (0, 0))
    if near e f then none else some (min (z e) (z f), max (z e) (z f))

/-- The place of a pair of numbers in the table: the last row is 5. -/
def line (p : ℕ × ℕ) : ℕ := if 3 ≤ p.2 ∨ 4 ≤ p.1 + p.2 then 5 else if p = (0, 0) then 0 else if p = (0, 1) then 1 else if p = (0, 2) then 2 else if p = (1, 1) then 3 else 4

/-- The numbers of pairs in the six rows for one pattern. -/
def tally (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : List ℕ := (far (edges s)).foldl (fun t p => t.modify (line p) (· + 1)) [0, 0, 0, 0, 0, 0]

def add (s t : List ℕ) : List ℕ := List.zipWith (· + ·) s t

/-- **The table**: the sums without and with a full base, and the number of patterns with a pair in the last row. -/
theorem table : ((codes.filter fun s => full s = 0).map tally).foldl add [0, 0, 0, 0, 0, 0] = [7, 36, 130, 102, 362, 145] ∧
    ((codes.filter fun s => 1 ≤ full s).map tally).foldl add [0, 0, 0, 0, 0, 0] = [3, 25, 126, 80, 412, 700] ∧
    (codes.countP fun s => full s = 0 ∧ 0 < (tally s).getD 5 0) = 23 ∧ (codes.countP fun s => 1 ≤ full s ∧ 0 < (tally s).getD 5 0) = 49 := by decide +kernel

end OrdinaryExtra.Table
