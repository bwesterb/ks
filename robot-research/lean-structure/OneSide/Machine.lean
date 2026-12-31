import OneSide.Combine

/-! # The label search as a stack machine, run by the kernel

A graph on `n ≤ 10` points is one number `A`: the bit `70 i + 7 j` says that `i`, `j` are joined.  A state is a number `m`:
the bit `7 x + h` says that the point `x` may have the label `h`.  Every command replaces the top state by states that
cover all labellings of a bad board in it; at the end no state is left. -/

namespace OneSide.Machine

def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1
/-- `m` without the bits of `z`. -/
def clr (m z : ℕ) : ℕ := Nat.xor m (Nat.land m z)
/-- `2^70 - 1`. -/
def full : ℕ := 1180591620717411303423
def row (A x : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 70 x)) full
/-- The places of the bits. -/
def bits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, z => cond (Nat.beq z 0) [] (Nat.log2 z :: bits f (Nat.xor z (Nat.shiftLeft 1 (Nat.log2 z))))
def pts : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def digit (p i : ℕ) : ℕ := Nat.land (Nat.shiftRight p (Nat.mul 4 i)) 15

/-- Give the point `x` the label `h ≠ 0`: no other label at `x`; not `h` at points with a common neighbour (`C`); not the
mate of `h` at the neighbours. -/
def asg (A C mt m x h : ℕ) : ℕ :=
  let m1 := clr (clr m (Nat.shiftLeft (Nat.xor 127 (Nat.shiftLeft 1 h)) (Nat.mul 7 x))) (Nat.shiftLeft (row C x) h)
  cond (Nat.beq (digit mt h) 0) m1 (clr m1 (Nat.shiftLeft (row A x) (digit mt h)))

/-- A point of `i` has a label of the list. -/
def sing (A C mt m i : ℕ) : List ℕ → List ℕ
  | [] => []
  | h :: hs => (bits 70 (Nat.land m (Nat.land full (Nat.shiftLeft i h)))).map (fun b => asg A C mt m (Nat.div b 7) h) ++
      sing A C mt m i hs
/-- The point `x` and a point of `w` have the same label of the list. -/
def pr (A C mt m x w : ℕ) : List ℕ → List ℕ
  | [] => []
  | h :: hs => cond (tb m (Nat.add (Nat.mul 7 x) h))
      ((bits 70 (Nat.land (asg A C mt m x h) (Nat.land full (Nat.shiftLeft w h)))).map
        fun b => asg A C mt (asg A C mt m x h) (Nat.div b 7) h) [] ++ pr A C mt m x w hs
/-- The bits after the point `x`. -/
def above (x w : ℕ) : ℕ := Nat.shiftLeft (Nat.shiftRight w (Nat.mul 7 (Nat.succ x))) (Nat.mul 7 (Nat.succ x))
def cutAt (A C mt m i : ℕ) (sb : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => cond (tb i (Nat.mul 7 x)) [] (pr A C mt m x (above x (clr (row A x) i)) sb) ++ cutAt A C mt m i sb xs

def nth {α : Type} (d : α) : ℕ → List α → α
  | _, [] => d
  | 0, a :: _ => a
  | n + 1, _ :: l => nth d n l

def nth? {α : Type} : ℕ → List α → Option α
  | _, [] => none
  | 0, a :: _ => some a
  | n + 1, _ :: l => nth? n l

/-- `x` is in no triangle. -/
def noTri (A x : ℕ) : Bool := (bits 70 (row A x)).all fun b => Nat.beq (Nat.land (row A x) (row A (Nat.div b 7))) 0
/-- `i` is independent and meets all triangles. -/
def okI (A i : ℕ) : Bool := pts.all fun x => cond (tb i (Nat.mul 7 x)) (Nat.beq (Nat.land (row A x) i) 0)
  ((bits 70 (clr (row A x) i)).all fun b => Nat.beq (Nat.land (clr (row A x) i) (row A (Nat.div b 7))) 0)

def adj (A i j : ℕ) : Bool := and (and (Nat.blt i 10) (Nat.blt j 10)) (tb A (Nat.add (Nat.mul 70 i) (Nat.mul 7 j)))
/-- `x` has the label `h` in all labellings of the state. -/
def has (m x h : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m (Nat.mul 7 x)) 127) (Nat.shiftLeft 1 h)
def adjs (A g : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: es => and (adj A (digit g e.1) (digit g e.2)) (adjs A g es)
def hass (m g : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: es => and (has m (digit g e.1) e.2) (hass m g es)
def ne' (g i j : ℕ) : Bool := not (Nat.beq (digit g i) (digit g j))

def geoTri (A m g : ℕ) : Bool := and (adjs A g [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)])
  (hass m g [(0, 1), (1, 3), (2, 4), (3, 2), (4, 3), (5, 4)])
/-- Three pairs with the labels in the places 6, 7, 8. -/
def geoRing (A m g : ℕ) : Bool := and (adjs A g [(0, 1), (2, 3), (4, 5), (1, 2), (3, 4), (5, 0)])
  (and (hass m g [(0, digit g 6), (1, digit g 6), (2, digit g 7), (3, digit g 7), (4, digit g 8), (5, digit g 8)])
  (and (and (ne' g 2 0) (and (ne' g 4 2) (ne' g 0 4)))
    (and (not (Nat.beq (digit g 6) 0)) (and (not (Nat.beq (digit g 7) 0)) (not (Nat.beq (digit g 8) 0))))))
def geoLast (A m g i j : ℕ) : Bool := and
  (adjs A g [(0, 3), (0, 6), (3, 6), (1, 4), (1, 7), (4, 7), (1, 6), (2, 5), (3, 5), (2, 7)])
  (and (hass m g [(0, 1), (4, 1), (2, 2), (5, 2), (1, i), (6, i), (3, j), (7, j)]) (ne' g 0 4))

/-- What depends on the configuration: the mates, the labels, the family with complements, whether geometry is used,
the state with the labels `0, ..., k` everywhere. -/
structure Par where
  init : ℕ
  mt : ℕ
  labs : List ℕ
  fam : List (List ℕ × List ℕ)
  geo : Bool

/-- What the states of a graph need: common neighbours, sets `I`, places for the geometry, length, commands. -/
structure Cert where
  C : ℕ
  T : List ℕ
  G : List ℕ
  len : ℕ
  prog : ℕ

/-- One command: `none` if it does not apply. -/
def step (P : Par) (A : ℕ) (K : Cert) (c m : ℕ) : Option (List ℕ) :=
  let k := Nat.land c 7
  let a := Nat.shiftRight c 3
  cond (Nat.beq k 0) (cond (Nat.beq (Nat.land (Nat.shiftRight m (Nat.mul 7 (Nat.land a 15))) 127) 0)
      (cond (Nat.blt (Nat.land a 15) 10) (some []) none) none) <|
  cond (Nat.beq k 1) (match nth? (Nat.shiftRight a 3) K.T, nth? (Nat.land a 7) P.fam with
    | some i, some S => some (sing A K.C P.mt m i S.1 ++ cutAt A K.C P.mt m i S.2 pts)
    | _, _ => none) <|
  cond (Nat.beq k 2) (cond (and (Nat.blt a 10) (and (not (Nat.beq (row A a) 0)) (noTri A a))) (some (pr A K.C P.mt m a (row A a) P.labs)) none) <|
  cond P.geo (cond (or (geoTri A m (nth 0 a K.G)) (or (geoRing A m (nth 0 a K.G)) (or (geoLast A m (nth 0 a K.G) 3 4)
    (geoLast A m (nth 0 a K.G) 4 3)))) (some []) none) none

def run (P : Par) (A : ℕ) (K : Cert) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | f + 1, p, m :: st => match step P A K (Nat.land p 65535) m with
    | none => false
    | some l => run P A K f (Nat.shiftRight p 16) (l ++ st)

/-- At most two neighbours. -/
def two (r : ℕ) : Bool :=
  let r1 := Nat.xor r (Nat.shiftLeft 1 (Nat.log2 r))
  or (Nat.beq r 0) (or (Nat.beq r1 0) (Nat.beq (Nat.xor r1 (Nat.shiftLeft 1 (Nat.log2 r1))) 0))
/-- At most one neighbour. -/
def one (r : ℕ) : Bool := or (Nat.beq r 0) (Nat.beq (Nat.xor r (Nat.shiftLeft 1 (Nat.log2 r))) 0)

/-- The first state: a point with two neighbours has not the label 0. -/
def start (A : ℕ) : List ℕ → ℕ → ℕ
  | [], m => m
  | x :: xs, m => start A xs (cond (two (row A x)) (clr m (Nat.shiftLeft 1 (Nat.mul 7 x))) m)

/-- `C` contains only points with a common neighbour. -/
def comm (A x : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => Nat.lor (cond (adj A x d) (row A d) 0) (comm A x ds)
def okC (A C : ℕ) : Bool := pts.all fun x => Nat.beq (clr (row C x) (clr (comm A x pts) (Nat.shiftLeft 1 (Nat.mul 7 x)))) 0

/-- **The check of one graph.** -/
def okG (P : Par) (A : ℕ) (K : Cert) : Bool :=
  and (okC A K.C) (and (K.T.all (okI A)) (run P A K K.len K.prog [start A pts P.init]))

end OneSide.Machine
