import OneSide.Final

/-! # The small side: all boards with at most eight points, run by the kernel

A graph on `n ≤ 8` points is a number `R` with 8 bits for each row.  The labels are not named: an *axis* is a pair of
masks `(P, Q)`, the points with one label and the points with its mate.  Point after point gets no label, an old label,
the mate of an old label, or a new one; so each labelled board is met once, for any number of labels. -/

namespace OnePair.Mach
open OneSide.Machine

def r8 (R x : ℕ) : ℕ := Nat.land (Nat.shiftRight R (Nat.mul 8 x)) 255
def z0 (a : ℕ) : Bool := Nat.beq a 0
def bp (x : ℕ) : ℕ := Nat.shiftLeft 1 x

/-- What is known of a graph: rows, common neighbours, points that may have no label, points in triangles, independent sets
that meet all triangles, triangles, points in no triangle. -/
structure Dat where
  R : ℕ
  C : ℕ
  Z : ℕ
  T : ℕ
  I : List ℕ
  t : List ℕ
  U : List ℕ

abbrev Ax := List (ℕ × ℕ)

/-- The point `x` joins an axis. -/
def ins (nx cx b : ℕ) : Ax → List Ax
  | [] => []
  | a :: as =>
    cond (and (z0 (Nat.land cx a.1)) (z0 (Nat.land nx a.2))) [(Nat.lor a.1 b, a.2) :: as] [] ++
    (cond (and (z0 (Nat.land cx a.2)) (z0 (Nat.land nx a.1))) [(a.1, Nat.lor a.2 b) :: as] [] ++
    (ins nx cx b as).map (fun l => a :: l))

/-- The pairs with `x` as one point. -/
def prs1 (R x M : ℕ) : List ℕ := cond (tb M x)
  ((bits 8 (Nat.land M (r8 R x))).map fun y => Nat.lor (bp x) (bp y)) []
def p8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
def prs (R M : ℕ) : List ℕ := p8.flatMap fun x => prs1 R x M

/-- The set `i` is still possible when the points `p` are 1 and their mates `q` are 0. -/
def fits (R p q i : ℕ) : Bool := and (z0 (Nat.land i p)) ((prs R q).all fun u => not (z0 (Nat.land u i)))
/-- The choices that no set of the list solves, as sets of points. -/
def bad (R : ℕ) : Ax → List ℕ → ℕ → List ℕ
  | [], I, m => match I with | [] => [m] | _ :: _ => []
  | a :: as, I, m => bad R as (I.filter (fits R a.1 a.2)) (Nat.lor a.1 m) ++ bad R as (I.filter (fits R a.2 a.1)) (Nat.lor a.2 m)

def sm (as : Ax) (x y : ℕ) : Bool :=
  as.any fun a => or (and (tb a.1 x) (tb a.1 y)) (and (tb a.2 x) (tb a.2 y))
def mt (as : Ax) (x y : ℕ) : Bool :=
  as.any fun a => or (and (tb a.1 x) (tb a.2 y)) (and (tb a.2 x) (tb a.1 y))
def lb (as : Ax) (x : ℕ) : Bool := as.any fun a => or (tb a.1 x) (tb a.2 x)

/-- `x` and `y` have labels that are different and not mates, and each bad choice contains one of them. -/
def hit (as : Ax) (B : List ℕ) (q : ℕ × ℕ) : Bool :=
  and (B.all fun m => or (tb m q.1) (tb m q.2)) (and (and (lb as q.1) (lb as q.2)) (not (or (sm as q.1 q.2) (mt as q.1 q.2))))
def q8 : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),
  (2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]
/-- Not the same two labels. -/
def dif (as : Ax) (p q : ℕ × ℕ) : Bool :=
  not (or (and (sm as p.1 q.1) (sm as p.2 q.2)) (and (sm as p.1 q.2) (sm as p.2 q.1)))
def apart (as : Ax) : List ℕ → Bool
  | [] => true
  | x :: xs => and (and (lb as x) (xs.all fun y => not (sm as x y))) (apart as xs)
def reps : Ax → List ℕ
  | [] => []
  | a :: as => cond (z0 a.1) (reps as) (cond (z0 a.2) (Nat.log2 a.1 :: reps as) (Nat.log2 a.1 :: Nat.log2 a.2 :: reps as))
def ge6 {α : Type} : List α → Bool
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => true
  | _ => false

/-- Two pairs, or, for `n = 8`, one pair and six labels. -/
def two (n : ℕ) (as : Ax) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: l => or (l.any (dif as p)) (and (Nat.beq n 8) (and (ge6 (reps as)) (apart as (reps as))))

/-- The sign test applies: triangles with the labels `a b' m` and `a' b m`. -/
def sgn (t : List ℕ) (as : Ax) : Bool := as.any fun a => as.any fun b => and (not (z0 a.2)) <|
  and (z0 (Nat.land a.1 b.2)) <| and (z0 (Nat.land a.2 b.1)) <|
  t.any fun q => and (not (z0 (Nat.land q a.1))) <| and (not (z0 (Nat.land q b.2))) <|
    t.any fun r => and (not (z0 (Nat.land r a.2))) <| and (not (z0 (Nat.land r b.1))) <|
      p8.any fun x => and (tb q x) <| and (not (tb a.1 x)) <| and (not (tb b.2 x)) <|
        p8.any fun y => and (tb r y) (and (not (tb a.2 y)) (and (not (tb b.1 y)) (sm as x y)))

def cov (R T : ℕ) (as : Ax) (x : ℕ) : Bool :=
  or (tb T x) (as.any fun a => or (and (tb a.1 x) (not (z0 (Nat.land a.1 (r8 R x)))))
    (and (tb a.2 x) (not (z0 (Nat.land a.2 (r8 R x))))))

def isNil : List ℕ → Bool
  | [] => true
  | _ :: _ => false
def con (n : ℕ) (as : Ax) (B : List ℕ) : Bool :=
  or (p8.any fun x => and (lb as x) (B.all fun m => tb m x)) (or (isNil B) (two n as (q8.filter (hit as B))))

def fin (n : ℕ) (D : Dat) (as : Ax) : Bool :=
  or (not (below n (cov D.R D.T as))) (or (con n as (bad D.R as D.I 0)) (sgn D.t as))

/-- A point in no triangle has all its neighbours before `x`, and none has its label. -/
def lost (D : Dat) (x : ℕ) (as : Ax) : Bool := D.U.any fun y =>
  and (Nat.blt (r8 D.R y) (bp x)) (and (Nat.blt y x) (not (cov D.R D.T as y)))

/-- All labellings of the points `x, x + 1, ...`. -/
def go (n : ℕ) (D : Dat) : ℕ → ℕ → Ax → Bool
  | 0, _, as => fin n D as
  | f + 1, x, as => cond (lost D x as) true <| and (cond (tb D.Z x) (go n D f (Nat.succ x) as) true)
      (and ((ins (r8 D.R x) (r8 D.C x) (bp x) as).all (go n D f (Nat.succ x))) (go n D f (Nat.succ x) ((bp x, 0) :: as)))

/-- The states after `d` steps. -/
def nod (D : Dat) : ℕ → ℕ → Ax → List Ax
  | 0, _, as => [as]
  | d + 1, x, as => cond (lost D x as) [] <| cond (tb D.Z x) (nod D d (Nat.succ x) as) [] ++
      ((ins (r8 D.R x) (r8 D.C x) (bp x) as).flatMap (nod D d (Nat.succ x)) ++ nod D d (Nat.succ x) ((bp x, 0) :: as))

/-! ### The data of a graph -/

def ad8 (R x y : ℕ) : Bool := tb R (Nat.add (Nat.mul 8 x) y)
def bimp (a b : Bool) : Bool := cond a b true
/-- `i` is independent and meets all triangles. -/
def okS (R i : ℕ) : Bool := below 8 fun x => cond (tb i x) (z0 (Nat.land i (r8 R x)))
  (below 8 fun y => bimp (ad8 R x y) (or (tb i y) (below 8 fun z => bimp (and (ad8 R x z) (ad8 R y z)) (tb i z))))
def okT (R q : ℕ) : Bool := below 8 fun x => bimp (tb q x) (below 8 fun y => bimp (tb q y) (or (Nat.beq x y) (ad8 R x y)))
/-- The data belong to the graph `A` of the list. -/
def okD (n A : ℕ) (D : Dat) : Bool :=
  and (below 8 fun x => below 8 fun y => cond (ad8 D.R x y) (adj A x y) (not (adj A x y))) <|
  and (below 8 fun x => below 8 fun y => bimp (ad8 D.C x y) (and (not (Nat.beq x y)) (not (z0 (Nat.land (r8 D.R x) (r8 D.R y)))))) <|
  and (below n fun x => or (tb D.Z x) (or (OneSide.Machine.two (row A x)) (noTri A x))) <|
  and (below n fun x => or (tb D.T x) (noTri A x)) <|
  and (D.I.all (okS D.R)) (D.t.all (okT D.R))

end OnePair.Mach
