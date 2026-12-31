import Mathlib.Tactic

/-!
# Section 3: the table (six bases, seven contacts), by the kernel

Everything here is about whole numbers.  The six bases are `0, ..., 5`, `ms` the list of their missing labels; the slot of the label `l` in the base `i` has the
number `4 i + l` (so 18 of the numbers below 24 are slots).  A contact is a pair of slots.  The path for the labels `a < b` goes from a base that misses `b`, at
the slot `a`, to a base that misses `a`, at the slot `b`.
-/

namespace DirectContacts.Table

abbrev Edge := ℕ × ℕ

/-- All direct paths for the labels `a`, `b`. -/
def rows (ms : List ℕ) (a b : ℕ) : List Edge :=
  (((List.range 6).product (List.range 6)).filter fun q => ms.getD q.1 9 == b && ms.getD q.2 9 == a).map fun q => (4 * q.1 + a, 4 * q.2 + b)

/-- All paths with two contacts: the inner base misses neither label. -/
def rows2 (ms : List ℕ) (a b : ℕ) : List (Edge × Edge) :=
  (((List.range 6).product ((List.range 6).product (List.range 6))).filter fun q =>
    ms.getD q.1 9 == b && ms.getD q.2.2 9 == a && ms.getD q.2.1 9 != a && ms.getD q.2.1 9 != b).map fun q =>
      ((4 * q.1 + a, 4 * q.2.1 + b), (4 * q.2.1 + a, 4 * q.2.2 + b))

/-- The two contacts join the same two bases. -/
def clash (e e' : Edge) : Bool := (e.1 / 4 == e'.1 / 4 && e.2 / 4 == e'.2 / 4) || (e.1 / 4 == e'.2 / 4 && e.2 / 4 == e'.1 / 4)

/-- All ways to choose the paths for the entries `(a, b, two contacts?)` of the list, with contacts between different pairs of bases: the direct contacts and the
contacts of the longer paths. -/
def patterns (ms : List ℕ) : List (ℕ × ℕ × Bool) → List Edge → List Edge → List (List Edge × List Edge)
  | [], D, E => [(D, E)]
  | (a, b, false) :: r, D, E => (rows ms a b).flatMap fun e => if (D ++ E).any (clash e) then [] else patterns ms r (e :: D) E
  | (a, b, true) :: r, D, E => (rows2 ms a b).flatMap fun q =>
      if (D ++ E).any (clash q.1) || (D ++ E).any (clash q.2) then [] else patterns ms r D (q.1 :: q.2 :: E)

/-- The base of the slot `z` has another slot in the list. -/
def again (S : List Edge) (z : ℕ) : Bool := S.any fun e => (e.1 / 4 == z / 4 && e.1 != z) || (e.2 / 4 == z / 4 && e.2 != z)

/-- Remove the contacts with a base that is used only once. -/
def prune (S : List Edge) : ℕ → List Edge
  | 0 => S
  | n + 1 => prune (S.filter fun e => again S e.1 && again S e.2) n

/-- **The direct contacts are not a forest**: something is left after removing ends, and there every base is used at two slots. -/
def cyclic (D : List Edge) : Bool := let S := prune D 5; !S.isEmpty && S.all fun e => again S e.1 && again S e.2

/-- The label after `l` in the cyclic orders 0123, 0132, 0213. -/
def nx (o l : ℕ) : ℕ := (([[1, 2, 3, 0], [1, 3, 0, 2], [2, 3, 1, 0]] : List (List ℕ)).getD o []).getD l 0

def valid (ms : List ℕ) (z : ℕ) : Bool := decide (z < 24) && ms.getD (z / 4) 9 != z % 4

/-- The slot `z` has a neighbour with the next label in the set `A` (a bit pattern). -/
def out (ms : List ℕ) (Es : List Edge) (o A z : ℕ) : Bool :=
  (valid ms (4 * (z / 4) + nx o (z % 4)) && A.testBit (4 * (z / 4) + nx o (z % 4))) ||
    Es.any fun e => (e.1 == z && e.2 % 4 == nx o (z % 4) && A.testBit e.2) || (e.2 == z && e.1 % 4 == nx o (z % 4) && A.testBit e.1)

/-- One round of removing the slots without such a neighbour. -/
def trim (ms : List ℕ) (Es : List Edge) (o : ℕ) : List ℕ → ℕ → ℕ
  | [], A => A
  | z :: r, A => if A.testBit z && !out ms Es o A z then trim ms Es o r (A ^^^ 2 ^ z) else trim ms Es o r A

def rounds (ms : List ℕ) (Es : List Edge) (o : ℕ) : ℕ → ℕ → ℕ
  | 0, A => A
  | n + 1, A => let A' := trim ms Es o (List.range 24) A; if A' == A then A else rounds ms Es o n A'

def start (ms : List ℕ) : ℕ := ((List.range 24).filter (valid ms)).foldl (fun A z => A + 2 ^ z) 0

/-- **The order test fails** for the cyclic order `o`: a nonempty set of slots is left, each with a neighbour in the set that has the next label. -/
def turning (ms : List ℕ) (Es : List Edge) (o : ℕ) : Bool :=
  let A := rounds ms Es o 24 (start ms)
  (List.range 24).any (fun z => A.testBit z) && (List.range 24).all fun z => !A.testBit z || (valid ms z && out ms Es o A z)

def pairsL : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- All patterns with one path of two contacts, for the labels `p0`, and five direct paths. -/
def all (ms : List ℕ) (p0 : ℕ × ℕ) : List (List Edge × List Edge) := patterns ms (pairsL.map fun q => (q.1, q.2, q == p0)) [] []

/-- The missing labels in increasing order. -/
def types : List (List ℕ) :=
  [[0, 0, 0, 1, 2, 3], [0, 1, 1, 1, 2, 3], [0, 1, 2, 2, 2, 3], [0, 1, 2, 3, 3, 3], [0, 0, 1, 1, 2, 3], [0, 0, 1, 2, 2, 3], [0, 0, 1, 2, 3, 3],
    [0, 1, 1, 2, 2, 3], [0, 1, 1, 2, 3, 3], [0, 1, 2, 2, 3, 3]]

/-- The number of patterns: all, with the direct paths a forest, and those that pass the order test as well. -/
def row (ms : List ℕ) : ℕ × ℕ × ℕ :=
  let L := pairsL.flatMap (all ms)
  let M := L.filter fun q => !cyclic q.1
  (L.length, M.length, (M.filter fun q => !(List.range 3).any (turning ms (q.1 ++ q.2))).length)

end DirectContacts.Table
