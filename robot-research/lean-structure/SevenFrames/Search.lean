import SevenFrames.Statement
import TwelveInterior.Rup
import TwelveInterior.Clauses

/-!
# The finite part as a propositional problem: definitions

Twenty-one rays `0, …, 20`; the rays `3 i, 3 i + 1, 3 i + 2` form base number `i < 7`.  `G x y` is the inner product of the unit
vectors of the rays `x` and `y`; `sl i j < 3` is the slot in base `i` of the contact with base `j`.

Three kinds of statements ("atoms") get numbers below `N`: "`sl i j = a`"; "the entry `G x y` is positive (negative)"; "this
product of two entries is positive (negative)".  A clause is a list of literals.  `Desc` names clauses that hold in every
`World`; `Sound.lean` proves them.
-/

namespace SevenFrames

/-! ### Numbers of rays and atoms -/

/-- The base of a ray, and its slot. -/
def bs (x : ℕ) : ℕ := Nat.div x 3
def st (x : ℕ) : ℕ := Nat.mod x 3
/-- The ray in slot `a` of base `i`. -/
def ry (i a : ℕ) : ℕ := Nat.add (Nat.mul 3 i) a
/-- The next ray of the same base, in cyclic order. -/
def rot (x : ℕ) : ℕ := ry (bs x) (Nat.mod (Nat.succ (st x)) 3)

/-- A quantity whose sign is of interest: an entry `G x y` with `x < y`; a product `G x z * G z y` with `x < y`; one of the two
products of the minor that is complementary to the entry `x, y` (with `x < y`). -/
inductive Qty
  | v (x y : ℕ) | t (x z y : ℕ) | c (x y h : ℕ)
deriving DecidableEq, Repr, Inhabited

/-- `s i j a`: "`sl i j = a`"; `q Q e`: "`Q` is positive" (`e = 0`) or "`Q` is negative" (`e = 1`). -/
inductive Atom
  | s (i j a : ℕ) | q (Q : Qty) (e : ℕ)
deriving DecidableEq, Repr, Inhabited

def blt (a b : ℕ) : Bool := Nat.blt a b
def beq (a b : ℕ) : Bool := Nat.beq a b
def bne (a b : ℕ) : Bool := !Nat.beq a b

/-- The number of the pair `x < y`. -/
def pr (x y : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul y (Nat.pred y)) 2) x

/-- The number of atoms. -/
def N : ℕ := 10227

/-- The number of an atom. -/
def Atom.code : Atom → ℕ
  | .s i j a => Nat.add (Nat.mul 3 (Nat.add (Nat.mul 7 i) j)) a
  | .q (.v x y) e => Nat.add 147 (Nat.add (Nat.mul 2 (pr x y)) e)
  | .q (.c x y h) e => Nat.add 567 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 2 (pr x y)) h)) e)
  | .q (.t x z y) e => Nat.add 1407 (Nat.add (Nat.mul 2 (Nat.add (Nat.mul 21 (pr x y)) z)) e)

/-- All numbers are in range. -/
def Atom.ok : Atom → Bool
  | .s i j a => blt i 7 && blt j 7 && blt a 3
  | .q (.v x y) e => blt x y && blt y 21 && blt e 2
  | .q (.c x y h) e => blt x y && blt y 21 && blt h 2 && blt e 2
  | .q (.t x z y) e => blt x y && blt y 21 && blt z 21 && blt e 2

/-- A literal: `(true, a)` says `a`, `(false, a)` says "not `a`". -/
abbrev Ltl := Bool × Atom
def Ltl.code (l : Ltl) : ℕ := bif l.1 then l.2.code else Nat.add l.2.code N

/-! ### Short names for literals -/

/-- `G x y` and the products, for any order of `x` and `y`. -/
def qv (x y : ℕ) : Qty := bif blt x y then .v x y else .v y x
def qt (x z y : ℕ) : Qty := bif blt x y then .t x z y else .t y z x
def s1 (i j a : ℕ) : Ltl := (true, .s i j a)
def s0 (i j a : ℕ) : Ltl := (false, .s i j a)
def q1 (Q : Qty) (e : ℕ) : Ltl := (true, .q Q e)
def q0 (Q : Qty) (e : ℕ) : Ltl := (false, .q Q e)
/-- The other sign. -/
def fl (e : ℕ) : ℕ := Nat.sub 1 e
/-- The sign of a product. -/
def mu (e f : ℕ) : ℕ := bif beq e f then 0 else 1

/-! ### Problems and worlds -/

/-- One case of the search.  `sh`: the bases 5 and 6 share their rays in slot 0, and all other pairs are disjoint; otherwise all
pairs are disjoint.  `facts`: `(true, i, j, a)` says `sl i j = a`, `(false, i, j, a)` says `sl i j ≠ a`.
`ml`: no ray has more than `ml` contacts. -/
structure Pat where
  sh : Bool
  facts : List (Bool × ℕ × ℕ × ℕ)
  ml : ℕ

/-- The bases `i`, `j` are the pair that shares a ray. -/
def Pat.sp (P : Pat) (i j : ℕ) : Bool := P.sh && ((beq i 5 && beq j 6) || (beq i 6 && beq j 5))
/-- The bases `i`, `j` are different and disjoint. -/
def Pat.dj (P : Pat) (i j : ℕ) : Bool := blt i 7 && blt j 7 && bne i j && !P.sp i j

/-- An entry of a table of slots: row `i`, column `j`, as a digit in base 4. -/
def tab (t i j : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (Nat.mul 2 (Nat.add (Nat.mul 7 i) j))) 4

/-- **Seven bases, all disjoint pairs in contact, in the normal form of the case `P`.** -/
structure World (P : Pat) (excs : List ℕ) (G : ℕ → ℕ → ℝ) (sl : ℕ → ℕ → ℕ) : Prop where
  symm : ∀ x y, G x y = G y x
  one : ∀ i a b, i < 7 → a < 3 → b < 3 → G (ry i a) (ry i b) = if a = b then 1 else 0
  /-- equation (1) of the text, for the middle base `j` -/
  par : ∀ x y j, x < 21 → y < 21 → j < 7 →
    G x (ry j 0) * G (ry j 0) y + G x (ry j 1) * G (ry j 1) y + G x (ry j 2) * G (ry j 2) y = G x y
  /-- all bases have the same orientation: an entry is equal to its complementary minor -/
  cof : ∀ x y, x < 21 → y < 21 → bs x ≠ bs y →
    G x y = G (rot x) (rot y) * G (rot (rot x)) (rot (rot y)) - G (rot x) (rot (rot y)) * G (rot (rot x)) (rot y)
  lt : ∀ i j, sl i j < 3
  zero : ∀ i j a b, P.dj i j = true → a < 3 → b < 3 → (G (ry i a) (ry j b) = 0 ↔ sl i j = a ∧ sl j i = b)
  tri : ∀ i j k, P.dj i j = true → P.dj i k = true → P.dj j k = true → ¬(sl i j = sl i k ∧ sl j i = sl j k)
  quad : ∀ i j k l, P.dj i j = true → P.dj j k = true → P.dj k l = true → P.dj l i = true → P.dj i k = true →
    P.dj j l = true → ¬(sl i j = sl i l ∧ sl j i = sl j k ∧ sl k j = sl k l ∧ sl l k = sl l i)
  sh1 : P.sh = true → G 15 18 = 1 ∧ G 15 19 = 0 ∧ G 15 20 = 0 ∧ G 16 18 = 0 ∧ G 17 18 = 0
  sh2 : P.sh = true → G 16 19 ≠ 0 ∧ G 16 20 ≠ 0 ∧ G 17 19 ≠ 0 ∧ G 17 20 ≠ 0
  /-- the slots of a base (not of the sharing pair) are numbered in the order of first use -/
  use0 : ∀ i, i < 7 → (P.sh = true → i < 5) → sl i (if i = 0 then 1 else 0) = 0
  use : ∀ i j, i < 7 → j < 7 → i ≠ j → (P.sh = true → i < 5) → sl i j = 2 → ∃ h < j, h ≠ i ∧ sl i h = 1
  facts : ∀ f ∈ P.facts, (sl f.2.1 f.2.2.1 = f.2.2.2 ↔ f.1 = true)
  load : ∀ i a, ∀ L : List ℕ, i < 7 → L.Nodup → (∀ j ∈ L, j < 7 ∧ j ≠ i) → P.ml < L.length → ∃ j ∈ L, sl i j ≠ a
  /-- the signs: in the columns 0 and 1 of the matrix for the bases 0 and `j` the first entry that is not 0 is positive -/
  gauge : ∀ j b, 0 < j → j < 7 → b < 2 → 0 < G 0 (ry j b) ∨ (G 0 (ry j b) = 0 ∧ 0 < G 1 (ry j b))
  /-- the patterns in the list `excs` do not occur -/
  exc : ∀ t ∈ excs, ¬∀ i j, P.dj i j = true → sl i j = tab t i j

/-! ### Certificates for the equations of the logarithms -/

/-- The bases of the certificate `V`, the table `t` of slots, equations (`(true, x, y, j)`: equation (1) for the entry `x, y` and
the middle base `j`; `(false, x, y, 0)`: entry and complementary minor) with a direction and a multiplicity, and a list
of pairs of rays (positive unknowns). -/
structure Cert where
  V : List ℕ
  t : ℕ
  eqs : List ((Bool × ℕ × ℕ × ℕ) × Bool × ℕ)
  S : List (ℕ × ℕ)

/-- The entry `x, y` is not 0, for the table `t` (`sh`: the bases 5 and 6 share the ray in slot 0). -/
def nz (sh : Bool) (t x y : ℕ) : Bool :=
  let i := bs x
  let j := bs y
  bif beq i j then beq x y else
    bif sh && ((beq i 5 && beq j 6) || (beq i 6 && beq j 5)) then
      (beq (st x) 0 && beq (st y) 0) || (bne (st x) 0 && bne (st y) 0)
    else !(beq (tab t i j) (st x) && beq (tab t j i) (st y))

/-- The unknown of an entry as a list; empty if the entry is known to be 1. -/
def un (sh : Bool) (x y : ℕ) : List ℕ :=
  bif beq x y || (sh && beq (Nat.min x y) 15 && beq (Nat.max x y) 18) then [] else
    [bif blt x y then pr x y else pr y x]

/-- The products in an equation that are not 0, each as the list of its unknowns. -/
def terms (sh : Bool) (t : ℕ) : Bool × ℕ × ℕ × ℕ → List (List ℕ)
  | (true, x, y, j) =>
    let f := fun c => bif nz sh t x (ry j c) && nz sh t (ry j c) y then [un sh x (ry j c) ++ un sh (ry j c) y] else []
    f 0 ++ (f 1 ++ (f 2 ++ (bif nz sh t x y then [un sh x y] else [])))
  | (false, x, y, _) =>
    let x1 := rot x
    let x2 := rot x1
    let y1 := rot y
    let y2 := rot y1
    (bif nz sh t x1 y1 && nz sh t x2 y2 then [un sh x1 y1 ++ un sh x2 y2] else []) ++
      ((bif nz sh t x1 y2 && nz sh t x2 y1 then [un sh x1 y2 ++ un sh x2 y1] else []) ++
        (bif nz sh t x y then [un sh x y] else []))

/-- A list of unknowns as one number: the sum of `2 ^ (20 u)`.  It determines the list up to the order, if it has fewer than `2 ^ 20`
members (`enc_perm` in `Logs.lean`). -/
def enc : List ℕ → ℕ
  | [] => 0
  | u :: l => Nat.add (Nat.shiftLeft 1 (Nat.mul 20 u)) (enc l)

/-- Left and right sides of all equations as numbers, and their lengths. -/
def sides (sh : Bool) (t : ℕ) : List ((Bool × ℕ × ℕ × ℕ) × Bool × ℕ) → Option ((ℕ × ℕ) × ℕ × ℕ)
  | [] => some ((0, 0), 0, 0)
  | (e, d, k) :: es =>
    match terms sh t e, sides sh t es with
    | [A, B], some ((L, l), R, r) =>
      bif d then some ((Nat.add (Nat.mul k (enc A)) L, Nat.add (Nat.mul k A.length) l), Nat.add (Nat.mul k (enc B)) R, Nat.add (Nat.mul k B.length) r)
      else some ((Nat.add (Nat.mul k (enc B)) L, Nat.add (Nat.mul k B.length) l), Nat.add (Nat.mul k (enc A)) R, Nat.add (Nat.mul k A.length) r)
    | _, _ => none

/-- The unknowns of a list of pairs of rays. -/
def unS (S : List (ℕ × ℕ)) : List ℕ := S.map fun q => bif blt q.1 q.2 then pr q.1 q.2 else pr q.2 q.1

def memB (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => beq a b || memB a l

/-- The entry `x, y` has a cost that is not 0: it is not 0, and another entry of its row is not 0. -/
def posOK (sh : Bool) (V : List ℕ) (t : ℕ) (q : ℕ × ℕ) : Bool :=
  memB (bs q.1) V && memB (bs q.2) V && bne (bs q.1) (bs q.2) && blt q.1 21 && blt q.2 21 && nz sh t q.1 q.2 &&
    (nz sh t q.1 (rot q.2) || nz sh t q.1 (rot (rot q.2)))

def eqOK (V : List ℕ) : Bool × ℕ × ℕ × ℕ → Bool
  | (b, x, y, j) => blt x 21 && blt y 21 && blt j 7 && memB (bs x) V && memB (bs y) V && bif b then memB j V && bne (bs x) j && bne (bs y) j else
      bne (bs x) (bs y)

/-- **The check of a certificate**: the sum of the equations says that a sum of positive unknowns (`S`, not empty) is 0. -/
def Cert.ok (sh : Bool) (c : Cert) : Bool :=
  c.eqs.all (fun e => eqOK c.V e.1) && c.S.all (posOK sh c.V c.t) && c.V.all (fun i => blt i 7) &&
    match sides sh c.t c.eqs, c.S with
    | some ((L, l), R, r), p :: ps => beq L (Nat.add (enc (unS (p :: ps))) R) && blt l 1048576 && blt (Nat.add (unS (p :: ps)).length r) 1048576
    | _, _ => false

/-- The clause of a certificate or of a pattern: one of the slots (within `V`) is not as in the table. -/
def tabRow (P : Pat) (t i : ℕ) : List ℕ → List Ltl
  | [] => []
  | j :: js => bif P.dj i j then s0 i j (tab t i j) :: tabRow P t i js else tabRow P t i js
def tabLits (P : Pat) (t : ℕ) (V : List ℕ) : List ℕ → List Ltl
  | [] => []
  | i :: is => tabRow P t i V ++ tabLits P t V is

/-! ### Clauses -/

inductive Desc
  | sl1 (i j : ℕ) | sl2 (i j a b : ℕ) | pm (x y : ℕ) | nzr (x y : ℕ) | zr (x y e : ℕ)
  | ti (x z y f g : ℕ) | te (x z y e : ℕ) (u w : Bool) | ci (x y h f g : ℕ) | ce (x y h e : ℕ) (u w : Bool)
  | par (x y j k e : ℕ) | cof (x y k e : ℕ)
  | tri (i j k a b : ℕ) | quad (i j k l a b c d : ℕ)
  | shs (i a : ℕ) (d e : Bool) | shv (x e : ℕ) (d : Bool) | sh1 (e : ℕ) | sh0 (x y e : ℕ) | shn (x y : ℕ)
  | use0 (i : ℕ) | use (i j : ℕ) | fact (f : Bool × ℕ × ℕ × ℕ) | load (i a : ℕ) (L : List ℕ)
  | g0 (j b : ℕ) (d : Bool) | g1 (j b : ℕ)
  | exc (t : ℕ) | log (c : Cert)
deriving Inhabited

/-- The two factors of the products of the complementary minor. -/
def cA (x y h : ℕ) : Qty := bif beq h 0 then qv (rot x) (rot y) else qv (rot x) (rot (rot y))
def cB (x y h : ℕ) : Qty := bif beq h 0 then qv (rot (rot x)) (rot (rot y)) else qv (rot (rot x)) (rot y)

/-- `C = A B`, `C` has the sign `e`: then `u` or `w`, where `u` is "`A` positive" or "`B` has sign `e`" and `w` is
"`A` negative" or "`B` has sign `-e`". -/
def elim (A B C : Qty) (e : ℕ) (u w : Bool) : List Ltl :=
  [q0 C e, bif u then q1 A 0 else q1 B e, bif w then q1 A 1 else q1 B (fl e)]
def intro (A B C : Qty) (f g : ℕ) : List Ltl := [q0 A f, q0 B g, q1 C (mu f g)]

/-- A sum of terms is 0; a term is a quantity and a flag (`true`: with a minus sign).  If term number `k` has the sign `e`, some other term
has the other sign. -/
def zeroL (k e : ℕ) : List (Qty × Bool) → List Ltl
  | [] => []
  | (Q, m) :: ts =>
    match k with
    | 0 => q0 Q (bif m then fl e else e) :: zeroL 100 e ts
    | Nat.succ k => q1 Q (bif m then e else fl e) :: zeroL k e ts

def parT (x y j : ℕ) : List (Qty × Bool) :=
  (qt x (ry j 0) y, false) :: (qt x (ry j 1) y, false) :: (qt x (ry j 2) y, false) ::
    (bif beq (bs x) (bs y) then [] else [(qv x y, true)])
def cofT (x y : ℕ) : List (Qty × Bool) := [(.c x y 0, false), (.c x y 1, true), (.v x y, true)]

/-- Slot 1 is used before `j` in row `i`. -/
def before (i : ℕ) : ℕ → List Ltl
  | 0 => []
  | Nat.succ h => bif beq h i then before i h else s1 i h 1 :: before i h

def loadL (i a : ℕ) : List ℕ → List Ltl
  | [] => []
  | j :: js => s0 i j a :: loadL i a js
def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !memB a l && nodupB l

/-- **The clause.** -/
def Desc.lits (P : Pat) : Desc → List Ltl
  | .sl1 i j => [s1 i j 0, s1 i j 1, s1 i j 2]
  | .sl2 i j a b => [s0 i j a, s0 i j b]
  | .pm x y => [q0 (qv x y) 0, q0 (qv x y) 1]
  | .nzr x y => [q1 (qv x y) 0, q1 (qv x y) 1, s1 (bs x) (bs y) (st x)]
  | .zr x y e => [q0 (qv x y) e, s0 (bs x) (bs y) (st x), s0 (bs y) (bs x) (st y)]
  | .ti x z y f g => intro (qv x z) (qv z y) (qt x z y) f g
  | .te x z y e u w => elim (qv x z) (qv z y) (qt x z y) e u w
  | .ci x y h f g => intro (cA x y h) (cB x y h) (.c x y h) f g
  | .ce x y h e u w => elim (cA x y h) (cB x y h) (.c x y h) e u w
  | .par x y j k e => zeroL k e (parT x y j)
  | .cof x y k e => zeroL k e (cofT x y)
  | .tri i j k a b => [s0 i j a, s0 i k a, s0 j i b, s0 j k b]
  | .quad i j k l a b c d => [s0 i j a, s0 i l a, s0 j i b, s0 j k b, s0 k j c, s0 k l c, s0 l k d, s0 l i d]
  | .shs i a d e =>
    let x := bif d then 5 else 6
    let y := bif d then 6 else 5
    [s0 i x a, s0 x i 0, bif e then s1 i y a else s1 y i 0]
  | .shv x e d => bif d then [q0 (qv x 15) e, q1 (qv x 18) e] else [q0 (qv x 18) e, q1 (qv x 15) e]
  | .sh1 e => bif beq e 0 then [q1 (.v 15 18) 0] else [q0 (.v 15 18) 1]
  | .sh0 x y e => [q0 (.v x y) e]
  | .shn x y => [q1 (.v x y) 0, q1 (.v x y) 1]
  | .use0 i => [s1 i (bif beq i 0 then 1 else 0) 0]
  | .use i j => s0 i j 2 :: before i j
  | .fact f => [(f.1, .s f.2.1 f.2.2.1 f.2.2.2)]
  | .load i a L => loadL i a L
  | .g0 j b d => [q1 (.v 0 (ry j b)) 0, bif d then s1 0 j 0 else s1 j 0 b]
  | .g1 j b => [s0 0 j 0, s0 j 0 b, q1 (.v 1 (ry j b)) 0]
  | .exc t => tabLits P t [0, 1, 2, 3, 4, 5, 6] [0, 1, 2, 3, 4, 5, 6]
  | .log c => tabLits P c.t c.V c.V

/-- The conditions under which the clause is meant (the ranges of the numbers in the literals are checked separately). -/
def Desc.good (P : Pat) (excs : List ℕ) : Desc → Bool
  | .sl1 _ _ | .pm _ _ => true
  | .sl2 _ _ a b => bne a b
  | .nzr x y | .zr x y _ => P.dj (bs x) (bs y)
  | .ti _ _ _ f g => blt f 2 && blt g 2
  | .te _ _ _ e _ _ => blt e 2
  | .ci _ _ _ f g => blt f 2 && blt g 2
  | .ce _ _ _ e _ _ => blt e 2
  | .par x y j k e => blt x 21 && blt y 21 && bne x y && blt j 7 && blt k (bif beq (bs x) (bs y) then 3 else 4) && blt e 2
  | .cof x y k e => blt x 21 && blt y 21 && bne (bs x) (bs y) && blt k 3 && blt e 2
  | .tri i j k _ _ => P.dj i j && P.dj i k && P.dj j k
  | .quad i j k l _ _ _ _ => P.dj i j && P.dj j k && P.dj k l && P.dj l i && P.dj i k && P.dj j l
  | .shs i _ _ _ => P.sh && blt i 5
  | .shv x _ _ => P.sh && blt x 15
  | .sh1 e => P.sh && blt e 2
  | .sh0 x y _ => P.sh && ((beq x 15 && (beq y 19 || beq y 20)) || ((beq x 16 || beq x 17) && beq y 18))
  | .shn x y => P.sh && (beq x 16 || beq x 17) && (beq y 19 || beq y 20)
  | .use0 i => blt i (bif P.sh then 5 else 7)
  | .use i j => blt i (bif P.sh then 5 else 7) && blt j 7 && bne i j
  | .fact f => P.facts.any fun g => bif g.1 then f.1 && beq f.2.1 g.2.1 && beq f.2.2.1 g.2.2.1 && beq f.2.2.2 g.2.2.2
      else !f.1 && beq f.2.1 g.2.1 && beq f.2.2.1 g.2.2.1 && beq f.2.2.2 g.2.2.2
  | .load i _ L => blt i 7 && nodupB L && L.all (fun j => blt j 7 && bne j i) && blt P.ml L.length
  | .g0 j b _ | .g1 j b => blt 0 j && blt j 7 && blt b 2
  | .exc t => memB t excs
  | .log c => c.ok P.sh

/-- The clause as a number, with all checks. -/
def mask : List Ltl → ℕ
  | [] => 0
  | l :: ls => Nat.lor (Nat.shiftLeft 1 (Ltl.code l)) (mask ls)
def Desc.check (P : Pat) (excs : List ℕ) (d : Desc) (A : ℕ) : Bool :=
  d.good P excs && ((d.lits P).all fun l => l.2.ok) && beq (mask (d.lits P)) A

end SevenFrames
