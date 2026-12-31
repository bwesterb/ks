import SevenPairs.Graphs
import SevenPairs.Statement

/-!
# Section 2: from the three graphs to the fifteen patterns

For each of the three graphs: all perfect matchings (14, 15 and 16 of them), for each all sets of pairs that may have equal normals (61 cases
in all), and for each case a pattern of the list, with the pair that stands for each terminal (`certs0`, `certs1`, `certs2`; checked by `okCase`).
A matching is a list of seven pairs of labels; a *position* is an index 0, ..., 6 in this list.
-/

namespace SevenPairs

/-! ### Computable part -/

/-- All perfect matchings of the labels in the list, along edges of the table `t`. -/
def mats (t : ℕ) : ℕ → List ℕ → List (List (ℕ × ℕ))
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | f + 1, a :: l => (l.filter fun b => bit (row t a) b).flatMap fun b => (mats t f (l.filter fun c => !Nat.beq c b)).map ((a, b) :: ·)

/-- Independent representatives of the pairs exist, not joined to the labels in the second list. -/
def serves (t : ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (a, b) :: l, c => (c.all (fun d => !bit (row t d) a) && serves t l (a :: c)) || (c.all (fun d => !bit (row t d) b) && serves t l (b :: c))

def pairAt (m : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ := m.getD i (0, 0)

/-- The pairs at the positions that are not in the list `l` can be served together. -/
def servesBut (t : ℕ) (m : List (ℕ × ℕ)) (l : List ℕ) : Bool :=
  serves t (((List.range 7).filter fun i => l.all fun j => !Nat.beq i j).map (pairAt m)) []

/-- An edge joins the pairs `i` and `j`. -/
def touch (t : ℕ) (m : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  let p := pairAt m i
  let q := pairAt m j
  bit (row t p.1) q.1 || bit (row t p.1) q.2 || bit (row t p.2) q.1 || bit (row t p.2) q.2

/-- A ray of the pair `i` and one of the pair `j` have a common neighbour. -/
def near (t : ℕ) (m : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  let p := pairAt m i
  let q := pairAt m j
  meet (row t p.1) (row t q.1) || meet (row t p.1) (row t q.2) || meet (row t p.2) (row t q.1) || meet (row t p.2) (row t q.2)

/-- The pairs of positions `i < j` that may have the same normal. -/
def equalable (t : ℕ) (m : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range 7).flatMap fun i => ((List.range 7).filter fun j => Nat.blt i j).map fun j => (i, j)).filter fun p =>
    !servesBut t m [p.1, p.2] && !touch t m p.1 p.2 && !near t m p.1 p.2

def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

/-- The cases: a matching and the set of the pairs of positions with equal normals. -/
def cases (t : ℕ) : List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  (mats t 14 (List.range 14)).flatMap fun m => (subs (equalable t m)).map fun M => (m, M)

/-- A position with the same normal as `u`, or `u` itself. -/
def partner : List (ℕ × ℕ) → ℕ → ℕ
  | [], u => u
  | (i, j) :: l, u => if Nat.beq u i then j else if Nat.beq u j then i else partner l u

/-- The case has the pattern number `k`, and the terminal `a` of the pattern is the normal at the position `s[a]`. -/
def okCase (t : ℕ) (C : List (ℕ × ℕ) × List (ℕ × ℕ)) (k : ℕ) (s : List ℕ) : Bool :=
  let P := patterns.getD k ⟨0, [], []⟩
  Nat.blt k patterns.length && all P.n fun a => all P.n fun b => Nat.beq a b ||
    let u := s.getD a 0
    let v := s.getD b 0
    let u' := partner C.2 u
    let v' := partner C.2 v
    Nat.blt u 7 && Nat.blt v 7 && !Nat.beq u v && C.2.all (fun p => !(Nat.beq p.1 u && Nat.beq p.2 v) && !(Nat.beq p.1 v && Nat.beq p.2 u)) &&
      (!bit (P.C.getD a 0) b || touch t C.1 u v || touch t C.1 u' v || touch t C.1 u v' || touch t C.1 u' v') &&
      (bit (P.A.getD a 0) b || servesBut t C.1 [u, u', v, v'])

def okAll (t : ℕ) (certs : List (ℕ × List ℕ)) : Bool :=
  Nat.beq (cases t).length certs.length && ((cases t).zip certs).all (fun p => okCase t p.1 p.2.1 p.2.2) &&
    (cases t).all fun C => Nat.beq C.1.length 7

def certs0 : List (ℕ × List ℕ) :=
    [(7, [4, 2, 6, 0, 1, 3, 5]), (6, [3, 4, 2, 5, 6, 1, 0]), (7, [1, 0, 4, 5, 6, 2, 3]), (6, [4, 6, 0, 2, 1, 3, 5]), (6, [3, 4, 0, 5, 6, 1,
   2]), (6, [1, 6, 2, 5, 4, 3, 0]), (6, [1, 2, 0, 6, 3, 4, 5]), (7, [1, 6, 3, 0, 4, 2, 5]), (7, [1, 6, 4, 0, 3, 5, 2]), (6, [1, 5, 0, 6, 4,
   3, 2]), (7, [3, 5, 6, 2, 1, 4, 0]), (4, [0, 1, 4, 6, 5, 3, 2]), (7, [3, 2, 4, 5, 6, 0, 1]), (6, [0, 3, 2, 5, 1, 4, 6]), (7, [1, 2, 3, 6,
   0, 5, 4])]

def certs1 : List (ℕ × List ℕ) :=
    [(13, [3, 5, 6, 0, 2, 1, 4]), (14, [0, 3, 5, 6, 4, 1, 2]), (14, [1, 3, 5, 6, 2, 0, 4]), (9, [4, 6, 5, 3, 0, 1, 2]), (1, [3, 4, 6, 1, 2,
   0]), (3, [0, 1, 4, 6, 3, 5]), (0, [0, 3, 1, 4, 6]), (12, [5, 6, 3, 4, 1, 2, 0]), (2, [0, 5, 6, 1, 3, 4]), (13, [6, 4, 5, 0, 1, 2, 3]),
   (14, [2, 3, 6, 1, 5, 0, 4]), (9, [2, 6, 0, 3, 1, 5, 4]), (3, [1, 2, 4, 6, 0, 3]), (1, [0, 2, 6, 5, 4, 1]), (0, [0, 1, 2, 4, 6]), (12, [4,
   5, 1, 6, 3, 0, 2]), (2, [2, 4, 5, 0, 1, 6]), (9, [1, 6, 5, 4, 2, 0, 3]), (1, [4, 1, 6, 0, 3, 2]), (3, [2, 0, 1, 6, 4, 5]), (0, [2, 4, 0,
   1, 6]), (13, [3, 1, 5, 2, 0, 4, 6]), (12, [1, 2, 0, 5, 6, 3, 4]), (2, [4, 1, 2, 3, 0, 5]), (12, [0, 6, 2, 3, 4, 5, 1]), (2, [1, 0, 6, 4,
   2, 3]), (14, [4, 3, 6, 5, 0, 1, 2]), (13, [6, 0, 2, 1, 5, 4, 3]), (9, [0, 5, 2, 1, 4, 3, 6]), (3, [4, 0, 3, 5, 1, 2]), (1, [1, 0, 5, 3,
   6, 4]), (0, [1, 4, 0, 3, 5])]

def certs2 : List (ℕ × List ℕ) :=
    [(11, [2, 3, 4, 0, 5, 1, 6]), (8, [0, 6, 1, 4, 5, 2, 3]), (10, [2, 0, 6, 5, 3, 1, 4]), (10, [2, 4, 5, 6, 0, 3, 1]), (5, [0, 6, 3, 4, 5,
   2, 1]), (5, [1, 6, 4, 3, 5, 2, 0]), (8, [4, 6, 3, 1, 2, 5, 0]), (5, [4, 5, 0, 1, 2, 6, 3]), (5, [3, 6, 1, 0, 2, 5, 4]), (11, [0, 1, 2, 3,
   6, 4, 5]), (8, [1, 6, 0, 3, 5, 2, 4]), (10, [2, 3, 5, 6, 1, 4, 0]), (10, [2, 1, 6, 5, 4, 0, 3]), (8, [3, 5, 4, 0, 2, 6, 1])]

theorem ok0 : okAll (graphs.getD 0 0) certs0 = true := by decide +kernel
theorem ok1 : okAll (graphs.getD 1 0) certs1 = true := by decide +kernel
theorem ok2 : okAll (graphs.getD 2 0) certs2 = true := by decide +kernel

/-- The numbers of the text: 14, 15 and 16 perfect matchings; 61 cases. -/
theorem counts : graphs.map (fun t => (mats t 14 (List.range 14)).length) = [15, 16, 14] ∧
    (graphs.map fun t => (cases t).length).sum = 61 := by decide +kernel

end SevenPairs
