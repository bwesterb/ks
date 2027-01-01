import NoSharedExtra.Table

/-! # The columns of the table of section 2 -/

namespace SevenChoices.Table
open PendantPairs.Table NoSharedExtra.Table

/-- The sets of `k` disjoint edges, each as the list of its bases. -/
def sets : List Edge → List (ℕ × ℕ) → ℕ → List (List (ℕ × ℕ))
  | [], used, k => if k = 0 then [used] else []
  | e :: l, used, k => sets l used k ++ if k = 0 ∨ used.contains e.1 ∨ used.contains e.2 then [] else sets l (e.1 :: e.2 :: used) (k - 1)

/-- The bases of a pattern without a full base. -/
def verts (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : List (ℕ × ℕ) :=
  (List.range s.1.1).map (fun i => (0, i)) ++ (List.range s.2.1.1).map (fun i => (1, i)) ++ (List.range s.2.2.1.1).map (fun i => (2, i)) ++ (List.range s.2.2.2).map (fun i => (3, i))

/-- The number of private rays of a base. -/
def priv (l : List Edge) (b : ℕ × ℕ) : ℕ := 3 - l.countP fun e => e.1 == b || e.2 == b

/-- The number of pairs of private rays in different vacancies. -/
def pairsOf : List ℕ → ℕ
  | [] => 0
  | a :: l => a * l.sum + pairsOf l

/-- Orders of the three paths and of the cycle, matchings of five, clauses. -/
def row (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : List ℕ :=
  let m := sets (edges s) [] 5
  [s.1.1, s.2.1.1, s.2.2.1.1, s.2.2.2, m.length, (m.map fun u => pairsOf (((verts s).filter fun b => !u.contains b).map (priv (edges s)))).sum]

def rows : List (List ℕ) := (codes.filter fun s => full s = 0 ∧ odd s = 3).map row

/-- **The table**: the fifteen patterns with the numbers of matchings and clauses. -/
theorem table : rows.length = 15 ∧ (rows.map fun r => r.getD 4 0).sum = 160 ∧ (rows.map fun r => r.getD 5 0).sum = 1916 ∧
    ∀ r ∈ [[1, 1, 6, 5, 5, 75], [1, 2, 5, 5, 15, 145], [1, 3, 4, 5, 10, 110], [2, 3, 3, 5, 20, 160], [1, 1, 5, 6, 6, 114], [1, 3, 3, 6, 8, 128], [1, 1, 4, 7, 7, 105], [1, 2, 3, 7, 14, 154],
      [1, 1, 3, 8, 4, 84], [1, 1, 2, 9, 9, 135], [1, 1, 11, 0, 6, 102], [1, 3, 9, 0, 10, 130], [1, 5, 7, 0, 12, 144], [3, 3, 7, 0, 16, 160], [3, 5, 5, 0, 18, 170]], r ∈ rows := by
  decide +kernel

end SevenChoices.Table
