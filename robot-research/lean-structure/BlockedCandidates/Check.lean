import BlockedCandidates.Statement
import ElevenThrough28.All

/-!
# The degree check (section 6), for the kernel

A list on 12 bases is given by a graph on 11 vertices (the twelfth base is loose): `es` the codes `11 i + j` of the pairs of bases with a common ray.  `maxT`: the largest sum over the centres for
each total of the numbers `m` (one code after the other), `minT`: the smallest sum of the savings for each number of private rays with `m = 1` (one base after the other).
`chk`: for each `M` and `H` one of the inequalities fails.
-/

namespace BlockedCandidates

open ElevenThrough28 (deg dec gr lv6 lv7)

/-! ### The two recurrences -/

def zm : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => max (a + b) (zm as bs)
  | _, _ => 0
def zn : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => min (a + b) (zn as bs)
  | _, _ => 10 ^ 12
/-- `r` the entries before, the last one first. -/
def sc (z : List ℕ → List ℕ → ℕ) (g : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | o :: os, r => z (o :: r) g :: sc z g os (o :: r)
def maxT (N : ℕ) : List (List ℕ) → List ℕ
  | [] => List.replicate (N + 1) 0
  | g :: gs => sc zm g (maxT N gs) []
def minT (N : ℕ) : List (List ℕ) → List ℕ
  | [] => 0 :: List.replicate N (10 ^ 12)
  | g :: gs => sc zn g (minT N gs) []

/-! ### The data of a graph -/

/-- The prices, the savings (`1`: in (1), `2`: in (2)), the rebate, and whether (5) may be used. -/
structure Prm where
  price : ℕ → ℕ → ℕ → ℕ
  sv : Bool → ℕ → ℕ → ℕ → ℕ → ℕ
  reb : ℕ
  five : Bool

def di (es : List ℕ) (c : ℕ) : ℕ := deg es (c / 11) - 1
def dj (es : List ℕ) (c : ℕ) : ℕ := deg es (c % 11) - 1
def ca (es : List ℕ) (c : ℕ) : ℕ := max (di es c) (dj es c)
def cb (es : List ℕ) (c : ℕ) : ℕ := min (di es c) (dj es c)
def lo (es : List ℕ) (c : ℕ) : ℕ := if ca es c + cb es c ≤ 1 then 1 else 0
/-- The numbers of centres, less one, of the bases that meet the base `i`. -/
def nbd (es : List ℕ) (i : ℕ) : List ℕ := (es.filter fun c => c / 11 = i ∨ c % 11 = i).map fun c => if c / 11 = i then dj es c else di es c
def lmin (l : List ℕ) : ℕ := match l with | [] => 0 | a :: l => l.foldr min a
def lmax (l : List ℕ) : ℕ := l.foldr max 0

def g1 (P : Prm) (es : List ℕ) (N c : ℕ) : List ℕ := (List.range (N + 1)).map fun m => P.price (ca es c) (cb es c) (m + lo es c)
def g2 (P : Prm) (es : List ℕ) (N c : ℕ) : List ℕ := (List.range (N + 1)).map fun m =>
  17 * P.price (ca es c) (cb es c) (m + lo es c) - if ca es c = 2 then 8 * P.reb * min (m + lo es c) 2 else 0
def g3 (P : Prm) (es : List ℕ) (N c : ℕ) : List ℕ := (List.range (N + 1)).map fun m =>
  max (P.price (ca es c) (cb es c) (m + lo es c)) (if m + lo es c = 0 then 0 else P.price (ca es c) (cb es c) (m + lo es c - 1) + 155524 + if ca es c = 2 then 0 else 60000)
/-- The savings of the base `i` with at most `k` private rays with `m = 1`. -/
def sl (P : Prm) (es : List ℕ) (b : Bool) (k i : ℕ) : List ℕ := (List.range (min k (3 - deg es i) + 1)).map fun j => P.sv b (deg es i) (lmin (nbd es i)) (lmax (nbd es i)) j
/-- Sets of an odd number of centres, an even number in each base. -/
def evens (es : List ℕ) : ℕ := (es.sublists.filter fun s => s.length % 2 == 1 && (List.range 11).all fun i => deg s i % 2 == 0).length

/-- One pair `M`, `H`; `U1`, `U2`, `U3` the entries of the tables, `S`, `S'` the savings. -/
def cell (five : Bool) (p Z o d M H p1 U1 U2 U3 : ℕ) (S1 S2 S1' S2' : List ℕ) : Bool :=
  let l1 := 155524 * d + U1
  let r1 := 10 ^ 7 + 129284 * H
  let l2 := 25 * 145450 * d + U2 + 8 * (446582 * M + 122963 * Z) + 25 * 46429 * o
  let r2 := 25 * 10 ^ 7 + 63500 * H
  Nat.blt l1 (r1 + S1.getD p1 0) || Nat.blt l2 (r2 + 17 * S2.getD p1 0) || Nat.blt p p1 ||
    (five && Nat.beq p1 3 && Nat.beq H 0 && (Nat.blt l1 (r1 + S1'.getD 3 0) || Nat.blt l2 (r2 + 17 * S2'.getD 3 0)) &&
      Nat.blt (U3 + 155524 * d + 490000) (10 ^ 7 + 155524 * 6))

/-- The check for `n` rays and `E` extra pairs, except at the pairs `M`, `H` with `skip M H`. -/
def chkS (skip : ℕ → ℕ → Bool) (P : Prm) (n E : ℕ) (es : List ℕ) : Bool :=
  let p := n - es.length
  let M0 := (es.map (lo es)).sum
  let N := 2 * E - p - M0
  let Z := (es.map fun c => ca es c + cb es c).sum
  let o := evens es
  let T1 := maxT N (es.map (g1 P es N))
  let T2 := maxT N (es.map (g2 P es N))
  let T3 := maxT N (es.map (g3 P es N))
  let S := fun b k => minT p ((List.range 12).map (sl P es b k))
  let S1 := S false 3
  let S2 := S true 3
  let S1' := S false 2
  let S2' := S true 2
  (List.range (N + 1)).all fun k => (List.range (2 * E + 1)).all fun H =>
    let d := 2 * E - (k + M0)
    Nat.blt (2 * p + H) d || Nat.blt d (p + H) || cell P.five p Z o d (k + M0) H (2 * p + H - d) (T1.getD k 0) (T2.getD k 0) (T3.getD k 0) S1 S2 S1' S2' || skip (k + M0) H

/-- **The check** for `n` rays and `E` extra pairs. -/
def chk : Prm → ℕ → ℕ → List ℕ → Bool := chkS fun _ _ => false

def plain : Prm := ⟨ReflectedRepairs.uu, fun _ _ _ _ k => 71000 * k, 0, false⟩
def full : Prm := ⟨price, tab, 57000, true⟩

/-- The number of centres of each code. -/
def codesOf (es : List ℕ) : List ℕ := [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)].map fun q => (es.filter fun c => ca es c = q.1 ∧ cb es c = q.2).length

/-- The codes of the exceptions. -/
def ex29 : List (List ℕ) := [[0, 0, 2, 2, 2, 1], [0, 0, 1, 2, 4, 0]]
def ex30 : List (List ℕ) := [[0, 1, 0, 3, 1, 1], [0, 0, 3, 1, 2, 0]]

def ok29 (i : ℕ) : Bool := chk full 29 24 (dec 7 (gr lv7 i)) || ex29.contains (codesOf (dec 7 (gr lv7 i)))
def ok30 (i : ℕ) : Bool := chk full 30 26 (dec 6 (gr lv6 i)) || (([0, 0, 6, 0, 0, 0] :: ex30).contains (codesOf (dec 6 (gr lv6 i))))
/-- The ring of six bases: two pairs `M`, `H` are left. -/
def skip6 (M H : ℕ) : Bool := M == 6 && (H == 0 || H == 1)
def pl29 (i : ℕ) : Bool := chk plain 29 24 (dec 7 (gr lv7 i)) ||
  (ex29 ++ [[0, 1, 3, 0, 3, 0], [0, 0, 4, 1, 2, 0], [0, 0, 0, 5, 0, 2]]).contains (codesOf (dec 7 (gr lv7 i)))
def pl30 (i : ℕ) : Bool := chk plain 30 26 (dec 6 (gr lv6 i)) ||
  (ex30 ++ [[0, 0, 0, 4, 2, 0], [0, 0, 6, 0, 0, 0]]).contains (codesOf (dec 6 (gr lv6 i)))

end BlockedCandidates
