import ThreeTerminals.Sound
import SmallCuts.Small

/-! # Four triangles on nine points and one more point (kernel computation)

`four_ok`: a graph without a four-cycle on ten points `0, ..., 9` that contains the triangles 012, 034, `i`56, `j`78 (`i < 5`, `j < 7`): for every `q < 9`
some set without an edge meets every triangle, contains 9 and not `q`.  The check goes through all graphs: pair after pair is either no edge, or an
edge that closes no four-cycle. -/

namespace SmallCuts
open ThreeTerminals

/-- `c` has no edge and contains all common neighbours of the ends of every edge that it does not meet. -/
def okC (K c : ℕ) : Bool :=
  allB (fun i => !tb c i || Nat.beq (Nat.land (nb K i) c) 0) 10 &&
    allB (fun i => allB (fun j => !aj K i j || tb c i || tb c j || Nat.beq (Nat.land (Nat.land (nb K i) (nb K j)) c) (Nat.land (nb K i) (nb K j))) i) 10

/-- For every `q < 9` one of the sets of the list is good and misses `q`. -/
def leaf4 (C : List ℕ) (K : ℕ) : Bool := allB (fun q => C.any fun c => force (fun c => !tb c q && tb c 9 && okC K c) c) 9

/-- All graphs that contain `K`, with further edges from the list. -/
def go (C : List ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], K => leaf4 C K
  | (i, j) :: l, K => bif aj K i j then go C l K else
      go C l K && (tb (force (stp K 10) (force (stp K 10) (nb K i))) j || force (go C l) (Nat.lor K (ed i j)))

/-- The pairs `j < i < 10`. -/
def pairs10 : List (ℕ × ℕ) := (List.range 10).flatMap fun i => (List.range i).map fun j => (i, j)

def tri3 (a b c : ℕ) : ℕ := Nat.lor (ed a b) (Nat.lor (ed a c) (ed b c))

/-- The four triangles. -/
def K0 (i j : ℕ) : ℕ := Nat.lor (tri3 0 1 2) (Nat.lor (tri3 0 3 4) (Nat.lor (tri3 i 5 6) (tri3 j 7 8)))

/-- 9 and one point of each triangle. -/
def cands (i j : ℕ) : List ℕ := [0, 1, 2].flatMap fun a => [0, 3, 4].flatMap fun b => [i, 5, 6].flatMap fun c => [j, 7, 8].map fun d =>
  [a, b, c, d].foldl (fun m k => Nat.lor m (Nat.shiftLeft 1 k)) 512

/-- The check for one `i`. -/
def row (i : ℕ) : Bool := allB (fun j => force (go (cands i j) pairs10) (K0 i j)) 7

theorem row0 : row 0 = true := by decide +kernel
theorem row1 : row 1 = true := by decide +kernel
theorem row2 : row 2 = true := by decide +kernel
theorem row3 : row 3 = true := by decide +kernel
theorem row4 : row 4 = true := by decide +kernel

theorem four_check : ∀ i < 5, ∀ j < 7, go (cands i j) pairs10 (K0 i j) = true := by
  intro i hi j hj
  have h : row i = true := by interval_cases i; exacts [row0, row1, row2, row3, row4]
  have := allB_iff.1 h j hj
  rwa [force_eq] at this

end SmallCuts
