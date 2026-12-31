import AlmostAllContacts.Check

/-!
# The check of the search trees for eight bases: definitions

As in `AlmostAllContacts/Check.lean` a *partial table* is a number `t`: its digit in base 8 number `9 i + j` is `0` ("not known"), `a + 1` ("base
`i` has its contact with base `j` in slot `a`") or `4` ("no contact").  New here:

* a fifth kind of certificate, `strictOK`: if one term of an equation has the opposite sign of all the others, it is larger than each of them;
* closed tables are looked up in a tree `BT`, and a table lists only its known digits (`En`);
* the missing contacts are `0, 5`; `1, 6`; and one of `2, 7`; `3, 7`; `4, 7`, which is left open at first (`z = 0`) and fixed later
  (`z = 2, 3, 4`), so that one part of the search serves all three.

Nothing here is trusted: `Sound.lean` proves that a tree that passes `chk` excludes its table.
-/

namespace EightPattern
noncomputable section
open AlmostAllContacts (dg put force eqE Tm three four eqv pgo ego certOK triOK quadOK tr)
open SevenFrames (enc)

local syntax "ifb " term " then " term " else " term : term
local macro_rules | `(ifb $b then $x else $y) => `(@Bool.rec (fun _ => _) $y $x $b)
local syntax:35 term:36 " ⋏ " term:35 : term
local macro_rules | `($a ⋏ $b) => `(@Bool.rec (fun _ => Bool) false $b $a)
local syntax:30 term:31 " ⋎ " term:30 : term
local macro_rules | `($a ⋎ $b) => `(@Bool.rec (fun _ => Bool) $b true $a)
local notation:max "ne' " a:max b:max => (@Bool.rec (fun _ => Bool) true false (Nat.beq a b))

/-! ### Strict certificates -/

/-- `m` steps of signs, as in `AlmostAllContacts.xgo`; then `f` gets the rest of the number and the facts. -/
def fgo (n t N P m : ℕ) : ℕ → List ℕ → (ℕ → List ℕ → Bool) → Bool :=
  Nat.rec (fun w F f => f w F) (fun _ ih w F f =>
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.shiftRight w 14) fun w => force (AlmostAllContacts.opp a b) fun x => ih w (x :: F) f
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        three F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) a b d fun x => force x fun x =>
          force (Nat.shiftRight w (Nat.add 3 N)) fun w => ih w (x :: F) f
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        four F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) (Nat.mod (Nat.shiftRight w (Nat.add 3 N)) P) a b d e fun x => force x fun x =>
          force (Nat.shiftRight w (Nat.add 3 (Nat.mul 2 N))) fun w => ih w (x :: F) f
    | _ => false) m

/-- Term number `c` of three has the opposite sign of the two others; `f` gets it and term number `o`. -/
def lone3 (F : List ℕ) (c k : ℕ) (a b d : Tm) (o : ℕ) (f : Tm → Tm → Bool) : Bool :=
  ifb Nat.beq c 0 then eqv F k b d ⋏ f a (ifb Nat.beq o 1 then b else d) else
  ifb Nat.beq c 1 then eqv F k a d ⋏ f b (ifb Nat.beq o 0 then a else d) else eqv F k a b ⋏ f d (ifb Nat.beq o 0 then a else b)
/-- The same for four terms. -/
def lone4 (F : List ℕ) (c k l : ℕ) (a b d e : Tm) (o : ℕ) (f : Tm → Tm → Bool) : Bool :=
  ifb Nat.beq c 0 then eqv F k b d ⋏ eqv F l b e ⋏ f a (ifb Nat.beq o 1 then b else ifb Nat.beq o 2 then d else e) else
  ifb Nat.beq c 1 then eqv F k a d ⋏ eqv F l a e ⋏ f b (ifb Nat.beq o 0 then a else ifb Nat.beq o 2 then d else e) else
  ifb Nat.beq c 2 then eqv F k a b ⋏ eqv F l a e ⋏ f d (ifb Nat.beq o 0 then a else ifb Nat.beq o 1 then b else e) else
    eqv F k a b ⋏ eqv F l a d ⋏ f e (ifb Nat.beq o 0 then a else ifb Nat.beq o 1 then b else d)

/-- `m` strict inequalities with multiplicities: the costs of the larger terms go to `L`, those of the smaller ones to `R`. -/
def sgo (n t N P W : ℕ) (F : List ℕ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun w L l R r f => f w L l R r) (fun _ ih w L l R r f =>
    match eqE n t (Nat.mod w 16384) with
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        lone3 F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 6) P) a b d (Nat.mod (Nat.shiftRight w 3) 8) fun p q =>
          force (Nat.shiftRight w (Nat.add 6 N)) fun w => force (Nat.mod w (Nat.pow 2 W)) fun k => ne' k 0 ⋏
            force (Nat.add (Nat.mul k (enc p.2)) L) fun L => force (Nat.add (Nat.mul k p.2.length) l) fun l =>
            force (Nat.add (Nat.mul k (enc q.2)) R) fun R => force (Nat.add (Nat.mul k q.2.length) r) fun r =>
              force (Nat.shiftRight w W) fun w => ih w L l R r f
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        lone4 F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 6) P) (Nat.mod (Nat.shiftRight w (Nat.add 6 N)) P) a b d e
            (Nat.mod (Nat.shiftRight w 3) 8) fun p q =>
          force (Nat.shiftRight w (Nat.add 6 (Nat.mul 2 N))) fun w => force (Nat.mod w (Nat.pow 2 W)) fun k => ne' k 0 ⋏
            force (Nat.add (Nat.mul k (enc p.2)) L) fun L => force (Nat.add (Nat.mul k p.2.length) l) fun l =>
            force (Nat.add (Nat.mul k (enc q.2)) R) fun R => force (Nat.add (Nat.mul k q.2.length) r) fun r =>
              force (Nat.shiftRight w W) fun w => ih w L l R r f
    | _ => false) m

/-- **The strict certificate `w`**: signs, then strict inequalities, positive entries and equations with two terms, whose sum is `0 < 0`. -/
def strictOK (n t w : ℕ) : Bool :=
  force (Nat.mod w 256) fun N => force (Nat.pow 2 N) fun P =>
    fgo n t N P N (Nat.shiftRight w 8) [] fun w F =>
      force (Nat.mod (Nat.shiftRight w 24) 256) fun W => force (Nat.mod w 256) fun x =>
      sgo n t N P W F x (Nat.shiftRight w 32) 0 0 0 0 fun v L l R r =>
        pgo n t W (Nat.mod (Nat.shiftRight w 8) 256) v 0 0 fun v S s =>
          ego' n t W (Nat.mod (Nat.shiftRight w 16) 256) v L l R r fun L l R r =>
            Nat.beq L (Nat.add S R) ⋏ (Nat.blt 0 s ⋎ Nat.blt 0 x) ⋏ Nat.blt l 1048576 ⋏ Nat.blt (Nat.add s r) 1048576
where
  /-- `ego` with its arguments. -/
  ego' (n t W m v L l R r : ℕ) (f : ℕ → ℕ → ℕ → ℕ → Bool) : Bool := ego n t W m v L l R r f

/-! ### Closed tables -/

/-- The digit `d` at the place `i, j`. -/
inductive En
  | mk (i j d : ℕ)

/-- A closed table with the number `R` and the known digits `l`.  `u = true`: only for families in which the missing contacts are `0, 5`; `1, 6`
and one of `2, 7`; `3, 7`; `4, 7`.  `u = false`: for all families. -/
structure Root where
  u : Bool
  R : ℕ
  l : List En

/-- A binary tree of closed tables. -/
inductive BT
  | e
  | n (r : Root) (a b : BT)

/-- The table with the number `k`: `0` at the top, then `2 k + 1` and `2 k + 2` below `k`. -/
def BT.get (T : BT) : ℕ → (Root → Bool) → Bool :=
  BT.rec (fun _ _ => false) (fun r _ _ fa fb k f =>
    ifb Nat.beq k 0 then f r else ifb Nat.beq (Nat.mod k 2) 1 then fa (Nat.div k 2) f else fb (Nat.pred (Nat.div k 2)) f) T

/-- Which contacts may be missing. -/
def hz (z : ℕ) : ℕ := ifb Nat.beq z 0 then HA else ifb Nat.beq z 2 then H2 else ifb Nat.beq z 3 then H3 else H4
where
  HA : ℕ := put (put (put (put (put (put (put (put (put (put 0 0 5 4) 5 0 4) 1 6 4) 6 1 4) 2 7 4) 7 2 4) 3 7 4) 7 3 4) 4 7 4) 7 4 4
  H2 : ℕ := put (put (put (put (put (put 0 0 5 4) 5 0 4) 1 6 4) 6 1 4) 2 7 4) 7 2 4
  H3 : ℕ := put (put (put (put (put (put 0 0 5 4) 5 0 4) 1 6 4) 6 1 4) 3 7 4) 7 3 4
  H4 : ℕ := put (put (put (put (put (put 0 0 5 4) 5 0 4) 1 6 4) 6 1 4) 4 7 4) 7 4 4

def all8 (f : ℕ → Bool) : Bool := f 0 ⋏ f 1 ⋏ f 2 ⋏ f 3 ⋏ f 4 ⋏ f 5 ⋏ f 6 ⋏ f 7

def nib (g i : ℕ) : ℕ := Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16
def oct (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 3 i)) 8

/-- The pair `x, y` may be missing in the closed table, whose bases have the numbers `g'`. -/
def pairOK (g' x y : ℕ) : Bool := Nat.beq (dg (hz 0) (nib g' x) (nib g' y)) 4

/-- **The table `t` contains the closed table `r`**, with the bases in the order `g` (`g'`: the inverse order) and the slots in the orders `a`. -/
def refOK (z t g g' a : ℕ) (r : Root) : Bool :=
  all8 (fun x => Nat.blt (nib g x) 8 ⋏ Nat.blt (nib g' x) 8 ⋏ Nat.beq (nib g (nib g' x)) x ⋏ Nat.blt (oct a x) 6) ⋏
  (ifb r.u then pairOK g' 0 5 ⋏ pairOK g' 1 6 ⋏
      (ifb Nat.beq z 0 then pairOK g' 2 7 ⋏ pairOK g' 3 7 ⋏ pairOK g' 4 7 else pairOK g' z 7) else true) ⋏
  List.rec true (fun e _ ih => En.rec (fun i j d => Nat.beq (dg t (nib g i) (nib g j)) (tr (oct a i) d)) e ⋏ ih) r.l

/-! ### Trees -/

/-- A search tree.  `t`, `q`: a triangle, a cycle of four; `c w`, `d w`: certificates; `r k g g' a`: contains the closed table number `k`;
`p k`: this is piece number `k`, whose tree is checked separately; `n i j …`: the nine choices of the slots for the pair `i, j`; `s …`: the
missing contact of base 7 is with base 2, 3 or 4; `z`: a choice covered by another one, because two slots are not yet in use. -/
inductive Tree
  | z
  | t (i j k : ℕ)
  | q (i j k l : ℕ)
  | c (w : ℕ)
  | d (w : ℕ)
  | r (k g g' a : ℕ)
  | p (k : ℕ)
  | n (i j : ℕ) (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Tree)
  | s (a b c : Tree)

/-- One of the nine choices; `x`, `y`: the slots in use of the two bases. -/
def opt (t U i j u v cu cv x y : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  ifb Nat.ble cu x ⋏ Nat.ble cv y then
    force (put (put t i j (Nat.succ u)) j i (Nat.succ v)) fun t =>
      force (Nat.lor (Nat.lor U (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 i) u))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 3 j) v))) fun U => f t U
  else true

/-- Piece number `k`. -/
def piece : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | a :: l, k, z, t => Nat.rec (Nat.beq a.1 z ⋏ Nat.beq a.2 t) (fun m _ => piece l m z t) k

/-- One of the three choices for the missing contact of base 7. -/
def spl (z t : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.beq (dg t z 7) 0 ⋏ Nat.beq (dg t 7 z) 0 ⋏ force (put (put t z 7 4) 7 z 4) f

/-- **The check of a tree.**  `B`: closed tables; `L`: pieces; then the arguments `z`, the table `t`, and the slots in use `U` (bit `3 i + a`). -/
def chk (B : BT) (L : List (ℕ × ℕ)) (T : Tree) : ℕ → ℕ → ℕ → Bool :=
  Tree.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => false) (fun i j k _ t _ => triOK 8 t i j k) (fun i j k l _ t _ => quadOK 8 t i j k l)
    (fun w _ t _ => certOK 8 t w) (fun w _ t _ => strictOK 8 t w)
    (fun k g g' a z t _ => B.get k (refOK z t g g' a)) (fun k z t _ => piece L k z t)
    (fun i j _ _ _ _ _ _ _ _ _ f00 f01 f02 f10 f11 f12 f20 f21 f22 z t U =>
      Nat.blt i 8 ⋏ Nat.blt j 8 ⋏ ne' i j ⋏ Nat.beq (dg t i j) 0 ⋏ Nat.beq (dg t j i) 0 ⋏ ne' (dg (hz z) i j) 4 ⋏
        force (oct U i) fun x => force (oct U j) fun y =>
        opt t U i j 0 0 0 0 x y (f00 z) ⋏ opt t U i j 0 1 0 1 x y (f01 z) ⋏ opt t U i j 0 2 0 3 x y (f02 z) ⋏
        opt t U i j 1 0 1 0 x y (f10 z) ⋏ opt t U i j 1 1 1 1 x y (f11 z) ⋏ opt t U i j 1 2 1 3 x y (f12 z) ⋏
        opt t U i j 2 0 3 0 x y (f20 z) ⋏ opt t U i j 2 1 3 1 x y (f21 z) ⋏ opt t U i j 2 2 3 3 x y (f22 z))
    (fun _ _ _ fa fb fc z t U => Nat.beq z 0 ⋏ Nat.beq (dg t 0 5) 4 ⋏ Nat.beq (dg t 1 6) 4 ⋏
      spl 2 t (fun t => fa 2 t U) ⋏ spl 3 t (fun t => fb 3 t U) ⋏ spl 4 t (fun t => fc 4 t U)) T

/-- The slots in use are among `U`. -/
def useOK (t U : ℕ) : Bool := all8 fun i => all8 fun j => force (dg t i j) fun d =>
  Nat.beq d 0 ⋎ Nat.beq d 4 ⋎ (Nat.blt d 4 ⋏ Nat.beq (Nat.mod (Nat.shiftRight U (Nat.add (Nat.mul 3 i) (Nat.pred d))) 2) 1)

/-- A tree with its first table. -/
def treeOK (B : BT) (L : List (ℕ × ℕ)) (T : Tree) (z t U : ℕ) : Bool :=
  (Nat.beq z 0 ⋎ Nat.beq z 2 ⋎ Nat.beq z 3 ⋎ Nat.beq z 4) ⋏ (all8 fun i => Nat.beq (dg t i 8) 0) ⋏ useOK t U ⋏ chk B L T z t U

/-- The list `r.l` has all known digits of `r.R`, and only digits of the right form. -/
def Root.ok (r : Root) : Bool :=
  (all8 fun i => all8 fun j => force (dg r.R i j) fun d => Nat.beq d 0 ⋎ Nat.beq i j ⋎
    List.rec false (fun e _ ih => En.rec (fun i' j' d' => Nat.beq i i' ⋏ Nat.beq j j' ⋏ Nat.beq d d') e ⋎ ih) r.l) ⋏
  List.rec true (fun e _ ih => En.rec (fun i j d => Nat.blt i 8 ⋏ Nat.blt j 8 ⋏ ne' i j ⋏ ne' d 0 ⋏ Nat.blt d 5) e ⋏ ih) r.l

/-- A table for all families, closed by a certificate: `s = true` a strict one. -/
def rootOK (r : Root) (s : Bool) (w : ℕ) : Bool := (ifb r.u then false else true) ⋏ r.ok ⋏ (ifb s then strictOK 8 r.R w else certOK 8 r.R w)

end
end EightPattern
