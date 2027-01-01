import Mathlib.Data.Multiset.Count
import Mathlib.Tactic

/-! # The table of section 2, and the four shapes of 097g -/

namespace PendantPairs.Table

/-- The pairs `(n, a)` that occur, `a ≤ min 2 (n - 1)`, in increasing order. -/
def pairs : List (ℕ × ℕ) := (List.range 42).filterMap fun k => if 1 ≤ k / 3 ∧ k % 3 + 1 ≤ k / 3 then some (k / 3, k % 3) else none

/-- The place of a pair in the order. -/
def key (p : ℕ × ℕ) : ℕ := 3 * p.1 + p.2

/-- All choices of three pairs in increasing order and a cycle length, as in `shape.py`. -/
def codes : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) :=
  pairs.flatMap fun p => pairs.flatMap fun q => pairs.filterMap fun r =>
    let s := p.1 + 2 * p.2 + (q.1 + 2 * q.2) + (r.1 + 2 * r.2)
    if key p ≤ key q ∧ key q ≤ key r ∧ s ≤ 13 ∧ (s = 13 ∨ 5 ≤ 13 - s ∧ 13 - s ≤ 9) ∧ ¬(p = (1, 0) ∧ q = (1, 0) ∧ r = (1, 0)) then some (p, q, r, 13 - s) else none

/-- The number of full bases. -/
def full (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℕ := s.1.2 + s.2.1.2 + s.2.2.1.2

/-- **The table**: a row for each number of full bases, a column for no cycle and for each length five to nine. -/
theorem table : (List.range 4).map (fun f => [0, 5, 6, 7, 8, 9].map fun c => codes.countP fun s => full s = f ∧ s.2.2.2 = c) =
      [[14, 5, 4, 3, 2, 1], [20, 4, 2, 1, 0, 0], [18, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0]] ∧
    (List.range 4).map (fun f => codes.countP fun s => full s = f) = [29, 27, 18, 4] ∧ codes.length = 78 := by decide +kernel

/-! ### Matchings -/

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

/-- A path of `n` bases, component `k`; two new pendant bases at the first of them if `1 ≤ a`, and at the last if `a = 2`. -/
def pathEdges (k : ℕ) (p : ℕ × ℕ) : List Edge :=
  (List.range (p.1 - 1)).map (fun i => ((k, i), (k, i + 1))) ++ (if 1 ≤ p.2 then [((k, 0), (k, 100)), ((k, 0), (k, 101))] else []) ++
    if 2 ≤ p.2 then [((k, p.1 - 1), (k, 102)), ((k, p.1 - 1), (k, 103))] else []

def edges (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : List Edge :=
  pathEdges 0 s.1 ++ pathEdges 1 s.2.1 ++ pathEdges 2 s.2.2.1 ++ (List.range s.2.2.2).map fun i => ((3, i), (3, (i + 1) % s.2.2.2))

/-- The greatest number of pairwise disjoint edges among `l` that avoid the bases in `used`. -/
def best : List Edge → List (ℕ × ℕ) → ℕ
  | [], _ => 0
  | e :: l, used => if used.contains e.1 || used.contains e.2 then best l used else max (best l used) (1 + best l (e.1 :: e.2 :: used))

/-- **The four shapes of 097g**: of the 49 shapes with a full base only these have six disjoint edges. -/
theorem four : (codes.filter fun s => 1 ≤ full s).length = 49 ∧ (∀ s ∈ codes, (edges s).length = 10) ∧
    codes.filter (fun s => 1 ≤ full s ∧ 6 ≤ best (edges s) []) = [((2, 0), (2, 0), (7, 1), 0), ((2, 0), (3, 1), (6, 0), 0), ((2, 0), (4, 0), (5, 1), 0), ((3, 1), (4, 0), (4, 0), 0)] := by
  decide +kernel

end PendantPairs.Table
