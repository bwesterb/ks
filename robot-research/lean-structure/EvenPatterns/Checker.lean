import PathSigns.Checker

/-!
# Certificates with the signs of whole bases (programs only; soundness is in `Sound.lean`)

Nothing here has to be trusted.  Rows, vectors and `go` are those of `PathSigns.Checker` (M401).

For a base `a, b, c` and rays `i, j` the numbers `-(i·j), (i·a)(j·a), (i·b)(j·b), (i·c)(j·c)` have sum
0 (*the clause* of `i, j` over the base; terms 0, 1, 2, 3).  So those that are not zero do not all have
the same sign, and if one of them has the sign opposite to all others, then it has the greatest
absolute value.  A dot product is known to be zero at an edge or by a case distinction (list `Z`),
known not to be zero by a walk with three edges or by a case distinction (list `K`).
-/

namespace EvenPatterns

open PathSigns

/-- A comparison: `m` times "term `t` is at most term `s`".  `c` packs `i, j, a, b, c` (5 digits each),
`w` the seven walks (20 digits each) for `ij, ia, ja, ib, jb, ic, jc` (0: not needed).  `pf`: for every
term but `s`, in their order, a proof that its sign is not that of `s`: hypotheses, number of rows, rows. -/
structure Comp where
  m : ℕ
  c : ℕ
  w : ℕ
  s : ℕ
  t : ℕ
  pf : List (List ℕ × ℕ × ℕ)

/-- `leaf`: hypotheses and rows add up to 1.  `clause c w t₁ t₂ t₃`: the first term has the sign opposite to
the next term, or equal to it and opposite to the one after that, ....  `zero i j s t`: `i·j` is zero
or not.  `bit ps s t`: the sum of these signs is 0 or 1.  `size Q P N S`: comparisons, rows, slack.
`thin e Q P N S`: the same, but no comparison need be strict; the wedge `p, a, q` in `e`, first in the slack, is. -/
inductive Tree where
  | stop : Tree
  | leaf (h : List ℕ) (k c : ℕ) : Tree
  | clause (c w : ℕ) (t₁ t₂ t₃ : Tree) : Tree
  | zero (i j : ℕ) (s t : Tree) : Tree
  | bit (ps : List ℕ) (s t : Tree) : Tree
  | size (Q : List Comp) (P N S : List (ℕ × ℕ)) : Tree
  | thin (e : ℕ) (Q : List Comp) (P N S : List (ℕ × ℕ)) : Tree

/-- Is the number in the list? -/
def mem (k : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => bif Nat.beq k a then true else mem k l

/-- The next five digits. -/
def bk (c n : ℕ) : ℕ := bt (Nat.shiftRight c n)
def rowOf (w n : ℕ) : ℕ := Nat.land (Nat.shiftRight w n) 1048575

/-- 0: the dot product is known to be zero; 1: known not to be zero; 2: neither. -/
def status (len B : ℕ) (Z K : List ℕ) (i j w : ℕ) : ℕ :=
  bif ed len B i j then 0 else bif mem (kD.pk i j) Z then 0 else
    bif mem (kD.pk i j) K then 1 else bif fromTo len B w i j then 1 else 2

/-- Add the term `k` with sign vector `v` to the list, if both factors are not zero. -/
def term (s₁ s₂ k v : ℕ) (r : Option (List (ℕ × ℕ))) : Option (List (ℕ × ℕ)) :=
  bif Nat.beq s₁ 0 then r else bif Nat.beq s₂ 0 then r else
    bif band (Nat.beq s₁ 1) (Nat.beq s₂ 1) then
      (match r with
        | none => none
        | some l => some ((k, v) :: l))
    else none

/-- The terms of a clause that are not zero, with their sign vectors. -/
def terms (len B : ℕ) (Z K : List ℕ) (c w : ℕ) : Option (List (ℕ × ℕ)) :=
  (fun i j a b d =>
    bif ed len B a b && ed len B a d && ed len B b d then
      term (status len B Z K i j (rowOf w 0)) 1 0 (Nat.xor (dt i j 0) 1)
        (term (status len B Z K i a (rowOf w 20)) (status len B Z K j a (rowOf w 40)) 1 (dt i a (dt j a 0))
          (term (status len B Z K i b (rowOf w 60)) (status len B Z K j b (rowOf w 80)) 2 (dt i b (dt j b 0))
            (term (status len B Z K i d (rowOf w 100)) (status len B Z K j d (rowOf w 120)) 3 (dt i d (dt j d 0)) (some []))))
    else none)
  (bk c 0) (bk c 5) (bk c 10) (bk c 15) (bk c 20)

/-! ### Magnitudes -/

/-- The places of the logarithms of term `k`. -/
def logs (m c k : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  bif Nat.beq k 0 then (m, kD.pk (bk c 0) (bk c 5)) :: l
  else (m, kD.pk (bk c 0) (bk c (5 * k + 5))) :: (m, kD.pk (bk c 5) (bk c (5 * k + 5))) :: l

/-- The sum of the multipliers at place `k`. -/
def total (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, r) :: l => Nat.add (bif Nat.beq r k then m else 0) (total k l)

def dots : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (m, r) :: l => (m, kD r) :: dots l
def wedges : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (m, r) :: l => (m, k1 r) :: (m, k2 r) :: wedges l
def less : List Comp → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], l => l
  | q :: Q, l => logs q.m q.c q.t (less Q l)
def more : List Comp → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], l => l
  | q :: Q, l => logs q.m q.c q.s (more Q l)

def isRow (len B r : ℕ) : Bool := walk len B (bt r) (bk r 5) (bk r 10) (bk r 15)

/-- Every term but `s` has the other sign. -/
def opposite (len B : ℕ) (H : List ℕ) (s v : ℕ) : List (ℕ × ℕ) → List (List ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | (k, u) :: l, pf => bif Nat.beq k s then opposite len B H s v l pf else
      match pf with
      | [] => false
      | (h, n, c) :: pf => go len B n isOne c (Nat.xor (Nat.xor v u) (sel H h)) && opposite len B H s v l pf

def find (s : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (k, v) :: l => bif Nat.beq k s then some v else find s l

def okComp (len B : ℕ) (H Z K : List ℕ) (q : Comp) : Bool :=
  match terms len B Z K q.c q.w with
  | none => false
  | some T => match find q.s T with
    | none => false
    | some v => match find q.t T with
      | none => false
      | some _ => !Nat.beq q.s q.t && opposite len B H q.s v T q.pf

/-- A comparison that is strict: there is a third term. -/
def strict (len B : ℕ) (Z K : List ℕ) (q : Comp) : Bool :=
  !Nat.beq q.m 0 && match terms len B Z K q.c q.w with
    | none => false
    | some T => Nat.ble 3 T.length

/-- One number for all multipliers: digit `k` in base `2 ^ 64` belongs to place `k`; only places with `p`. -/
def num (p : ℕ → Bool) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, k) :: l => Nat.add (bif p k then Nat.shiftLeft m (Nat.mul 64 k) else 0) (num p l)
/-- The sum of all multipliers. -/
def all : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: l => Nat.add m (all l)
/-- At every place with `p` the two lists have the same sum. -/
def same (p : ℕ → Bool) (X Y : List (ℕ × ℕ)) : Bool :=
  Nat.blt (all X) 18446744073709551616 && Nat.blt (all Y) 18446744073709551616 && Nat.beq (num p X) (num p Y)

/-- The comparisons plus the rows of `P` minus the rows of `N`: all dot products cancel, and the coefficients of the wedges that are not
in a base are those of `S` with the opposite sign. -/
def weak (len B : ℕ) (H Z K : List ℕ) (Q : List Comp) (P N S : List (ℕ × ℕ)) : Bool :=
  Q.all (okComp len B H Z K) && P.all (fun e => isRow len B e.2) && N.all (fun e => isRow len B e.2) &&
    same (fun k => !Nat.beq k 0) (less Q (dots P)) (more Q (dots N)) &&
    same (fun k => !inBase len B k) (wedges N ++ S) (wedges P)

/-- And one comparison is strict. -/
def sizes (len B : ℕ) (H Z K : List ℕ) (Q : List Comp) (P N S : List (ℕ × ℕ)) : Bool :=
  weak len B H Z K Q P N S && Q.any (strict len B Z K)

/-- Or a wedge has a negative coefficient, and its ends are known not to be orthogonal. `e` packs `a, p, q` (5 digits each) and the walk from `p` to `q`. -/
def sizesThin (len B : ℕ) (H Z K : List ℕ) (e : ℕ) (Q : List Comp) (P N S : List (ℕ × ℕ)) : Bool :=
  weak len B H Z K Q P N S && (fun a p q => ed len B a p && ed len B a q && Nat.beq (status len B Z K p q (rowOf e 15)) 1 &&
    neq p q && (match S with
      | [] => false
      | (m, k) :: _ => !Nat.beq m 0 && Nat.beq k (1024 * (a + 1) + kD.pk p q) && !inBase len B k)) (bk e 0) (bk e 5) (bk e 10)

/-! ### Trees -/

def signsOf : List ℕ → ℕ
  | [] => 0
  | p :: l => dt (Nat.div p 32) (Nat.land p 31) (signsOf l)

/-- Terms `v` and `u` have different signs. -/
def differ (v u : ℕ) (k : ℕ → Bool) : Bool := force (Nat.xor (Nat.xor v u) 1) k
def agree (v u : ℕ) (k : ℕ → Bool) : Bool := force (Nat.xor v u) k

def tree (len B : ℕ) : Tree → List ℕ → List ℕ → List ℕ → Bool
  | .stop, _, _, _ => false
  | .leaf h k c, H, _, _ => go len B k isOne c (sel H h)
  | .clause c w t₁ t₂ t₃, H, Z, K =>
    match terms len B Z K c w with
    | some [_] => true
    | some [v, u₁] => differ v.2 u₁.2 fun d => tree len B t₁ (d :: H) Z K
    | some [v, u₁, u₂] => differ v.2 u₁.2 fun d₁ => agree v.2 u₁.2 fun e₁ => differ v.2 u₂.2 fun d₂ =>
        tree len B t₁ (d₁ :: H) Z K && tree len B t₂ (d₂ :: e₁ :: H) Z K
    | some [v, u₁, u₂, u₃] => differ v.2 u₁.2 fun d₁ => agree v.2 u₁.2 fun e₁ => differ v.2 u₂.2 fun d₂ => agree v.2 u₂.2 fun e₂ => differ v.2 u₃.2 fun d₃ =>
        tree len B t₁ (d₁ :: H) Z K && tree len B t₂ (d₂ :: e₁ :: H) Z K && tree len B t₃ (d₃ :: e₂ :: e₁ :: H) Z K
    | _ => false
  | .zero i j s t, H, Z, K => Nat.blt i 32 && Nat.blt j 32 &&
      tree len B s H (kD.pk i j :: Z) K && tree len B t H Z (kD.pk i j :: K)
  | .bit ps s t, H, Z, K => force (signsOf ps) fun v => tree len B s (v :: H) Z K && tree len B t (Nat.xor v 1 :: H) Z K
  | .size Q P N S, H, Z, K => sizes len B H Z K Q P N S
  | .thin e Q P N S, H, Z, K => sizesThin len B H Z K e Q P N S

/-- The two kinds together. -/
inductive Cert where
  | parity (c : ℕ) : Cert
  | tree (t : Tree) : Cert

def check (n len bits : ℕ) : Cert → Bool
  | .parity c => parity n len bits c
  | .tree t => okPad n len bits && tree len (2 * bits) t [] [] []

def checkAll (n len : ℕ) : List ℕ → List Cert → Bool
  | [], _ => true
  | s :: ss, c :: cs => check n len s c && checkAll n len ss cs
  | _ :: _, [] => false

end EvenPatterns
