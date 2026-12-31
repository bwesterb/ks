import SevenFrames.Search

/-!
# The check of the search trees: definitions

A *partial table* is a number: its digit in base 8 number `9 i + j` is `0` ("not known"), `a + 1` ("base `i` has its contact with
base `j` in slot `a`") or `4` ("no contact").  Nothing here is trusted; `CheckSound.lean` proves that a tree that passes `chk`
excludes its table.  The functions are written for the evaluation by the kernel.
-/

namespace AlmostAllContacts
noncomputable section
open SevenFrames (bs st ry rot enc)

/-! Short forms for the recursor of `Bool`, which the kernel evaluates faster than `cond`, `and`, `or`. -/

local syntax "ifb " term " then " term " else " term : term
local macro_rules | `(ifb $b then $x else $y) => `(@Bool.rec (fun _ => _) $y $x $b)
local syntax:35 term:36 " ⋏ " term:35 : term
local macro_rules | `($a ⋏ $b) => `(@Bool.rec (fun _ => Bool) false $b $a)
local syntax:30 term:31 " ⋎ " term:30 : term
local macro_rules | `($a ⋎ $b) => `(@Bool.rec (fun _ => Bool) $b true $a)
local notation:max "ne' " a:max b:max => (@Bool.rec (fun _ => Bool) true false (Nat.beq a b))

/-- Digit `i, j` of a table. -/
def dg (t i j : ℕ) : ℕ := Nat.mod (Nat.shiftRight t (Nat.mul 3 (Nat.add (Nat.mul 9 i) j))) 8
/-- Add the digit `d` at `i, j`. -/
def put (t i j d : ℕ) : ℕ := Nat.lor t (Nat.shiftLeft d (Nat.mul 3 (Nat.add (Nat.mul 9 i) j)))

/-- `f w`, but `w` is evaluated first. -/
def force {α : Type} (w : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) w

/-- What the digits `p = dg t i j` and `q = dg t j i` say about the entry of the slots `a`, `b` of the bases `i`, `j`:
`A` if it is 0, `B` if it is not 0, `C` if this is not known. -/
def en {α : Type} (p q a b : ℕ) (A B C : α) : α :=
  ifb Nat.beq p 4 then B else
    ifb Nat.beq p 0 then (ifb Nat.beq q 0 then C else ifb Nat.beq q (Nat.succ b) then C else B)
    else ifb Nat.beq p (Nat.succ a) then (ifb Nat.beq q 0 then C else ifb Nat.beq q (Nat.succ b) then A else B) else B

/-- The number of a pair of rays. -/
def idn (x y : ℕ) : ℕ := ifb Nat.blt x y then Nat.add (Nat.mul 27 x) y else Nat.add (Nat.mul 27 y) x

/-- A term of an equation: `true` for a minus sign; the numbers of its factors. -/
abbrev Tm := Bool × List ℕ

/-- Add a term. -/
def cn (s : Bool) (l : List ℕ) : Option (List Tm) → Option (List Tm)
  | none => none
  | some L => some ((s, l) :: L)

/-- The next slot in cyclic order. -/
def nx (a : ℕ) : ℕ := Nat.mod (Nat.succ a) 3

/-- The product through slot `c` of base `j`, of the entries in slot `a` of base `i` and slot `b` of base `k`. -/
def thr (i a k b j c p q p' q' : ℕ) (r : Option (List Tm)) : Option (List Tm) :=
  en p q a c r (en p' q' c b r (cn false [idn (ry i a) (ry j c), idn (ry j c) (ry k b)] r) none) (en p' q' c b r none none)
/-- A product of two entries of the bases `i`, `k`. -/
def two (i a k b a' b' p q : ℕ) (s : Bool) (r : Option (List Tm)) : Option (List Tm) :=
  en p q a b r (en p q a' b' r (cn s [idn (ry i a) (ry k b), idn (ry i a') (ry k b')] r) none) (en p q a' b' r none none)

/-- The terms that are not 0 of an equation with the sum 0; `none` if this is not known.  `j < 9`: the entry of slot `a` of base `i` and
slot `b` of base `k` of the product through base `j`; `j = 9`: entry and complementary minor. -/
def eqT (n t i a k b j : ℕ) : Option (List Tm) :=
  ifb Nat.blt i n ⋏ Nat.blt k n then
    ifb Nat.beq j 9 then
      ifb Nat.beq i k then none else
        force (dg t i k) fun p => force (dg t k i) fun q => force (nx a) fun a1 => force (nx b) fun b1 =>
        force (nx a1) fun a2 => force (nx b1) fun b2 =>
          two i a1 k b1 a2 b2 p q false (two i a1 k b2 a2 b1 p q true
            (en p q a b (some []) (some [(true, [idn (ry i a) (ry k b)])]) none))
    else ifb Nat.blt j n ⋏ ne' j i ⋏ ne' j k then
      force (dg t i j) fun p => force (dg t j i) fun q => force (dg t j k) fun p' => force (dg t k j) fun q' =>
        thr i a k b j 0 p q p' q' (thr i a k b j 1 p q p' q' (thr i a k b j 2 p q p' q'
          (ifb Nat.beq i k then (ifb Nat.beq a b then none else some []) else
            en (dg t i k) (dg t k i) a b (some []) (some [(true, [idn (ry i a) (ry k b)])]) none)))
    else none
  else none
/-- The equation with the number `e`. -/
def eqE (n t e : ℕ) : Option (List Tm) :=
  force (Nat.div (Nat.div e 512) 3) fun i => force (Nat.mod (Nat.div e 512) 3) fun a =>
    force (Nat.div (Nat.mod (Nat.div e 16) 32) 3) fun k => force (Nat.mod (Nat.mod (Nat.div e 16) 32) 3) fun b =>
      force (Nat.mod e 16) fun j => eqT n t i a k b j

/-! ### Signs: a number `m` stands for "bit 0 plus the signs of the entries `d` with bit `d + 1` have an even sum" -/

def mkL : List ℕ → ℕ
  | [] => 0
  | d :: l => Nat.xor (Nat.shiftLeft 1 (Nat.succ d)) (mkL l)
def mk (τ : Tm) : ℕ := Nat.xor (ifb τ.1 then 1 else 0) (mkL τ.2)

/-- The sum of the facts chosen by the bits of `k`. -/
def comb : List ℕ → ℕ → ℕ
  | [], _ => 0
  | f :: F, k => Nat.rec 0 (fun n _ => ifb Nat.beq (Nat.mod (Nat.succ n) 2) 1 then Nat.xor f (comb F (Nat.div (Nat.succ n) 2))
      else comb F (Nat.div (Nat.succ n) 2)) k

/-- `p` and `q` have the same sign by the facts `k`. -/
def eqv (F : List ℕ) (k : ℕ) (p q : Tm) : Bool := Nat.beq (comb F k) (Nat.xor (mk p) (mk q))
/-- "`p` and `q` have different signs". -/
def opp (p q : Tm) : ℕ := Nat.xor (Nat.xor (mk p) (mk q)) 1

/-- The new fact from three terms: number `c` against the two others. -/
def three (F : List ℕ) (c k : ℕ) (a b d : Tm) (f : ℕ → Bool) : Bool :=
  ifb Nat.beq c 0 then eqv F k b d ⋏ f (opp a b) else ifb Nat.beq c 1 then eqv F k a d ⋏ f (opp b a) else eqv F k a b ⋏ f (opp d a)
/-- The new fact from four terms: one against three (`c < 4`) or two against two. -/
def four (F : List ℕ) (c k l : ℕ) (a b d e : Tm) (f : ℕ → Bool) : Bool :=
  ifb Nat.beq c 0 then eqv F k b d ⋏ eqv F l b e ⋏ f (opp a b) else
  ifb Nat.beq c 1 then eqv F k a d ⋏ eqv F l a e ⋏ f (opp b a) else
  ifb Nat.beq c 2 then eqv F k a b ⋏ eqv F l a e ⋏ f (opp d a) else
  ifb Nat.beq c 3 then eqv F k a b ⋏ eqv F l a d ⋏ f (opp e a) else
  ifb Nat.beq c 4 then eqv F k a b ⋏ eqv F l d e ⋏ f (opp a d) else
  ifb Nat.beq c 5 then eqv F k a d ⋏ eqv F l b e ⋏ f (opp a b) else eqv F k a e ⋏ eqv F l b d ⋏ f (opp a b)

/-- **The certificate of signs**: `m` steps, read from the number `w`; `P = 2 ^ N`, `k` the final sum, which must be the contradiction
"1 is even". -/
def xgo (n t N P k m : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ F => Nat.beq (comb F k) 1) (fun _ ih w F =>
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.shiftRight w 14) fun w => force (opp a b) fun f => ih w (f :: F)
    | some [a, b, d] => force (Nat.shiftRight w 14) fun w =>
        three F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) a b d fun f => force f fun f =>
          force (Nat.shiftRight w (Nat.add 3 N)) fun w => ih w (f :: F)
    | some [a, b, d, e] => force (Nat.shiftRight w 14) fun w =>
        four F (Nat.mod w 8) (Nat.mod (Nat.shiftRight w 3) P) (Nat.mod (Nat.shiftRight w (Nat.add 3 N)) P) a b d e fun f => force f fun f =>
          force (Nat.shiftRight w (Nat.add 3 (Nat.mul 2 N))) fun w => ih w (f :: F)
    | _ => false) m

/-! ### Logarithms -/

/-- The entry `x, y` is not 0. -/
def nzB (t x y : ℕ) : Bool := en (dg t (bs x) (bs y)) (dg t (bs y) (bs x)) (st x) (st y) false true false

/-- `m` positive unknowns with multiplicities (`W` bits each), as a number and with their number. -/
def pgo (n t W m : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun w L l f => f w L l) (fun _ ih w L l f =>
    ifb Nat.blt (Nat.mod w 32) (Nat.mul 3 n) ⋏ Nat.blt (Nat.mod (Nat.shiftRight w 5) 32) (Nat.mul 3 n) ⋏
        ne' (bs (Nat.mod w 32)) (bs (Nat.mod (Nat.shiftRight w 5) 32)) ⋏ nzB t (Nat.mod w 32) (Nat.mod (Nat.shiftRight w 5) 32) then
      force (Nat.mod (Nat.shiftRight w 10) (Nat.pow 2 W)) fun k =>
        force (Nat.add (Nat.mul k (Nat.shiftLeft 1 (Nat.mul 20 (idn (Nat.mod w 32) (Nat.mod (Nat.shiftRight w 5) 32))))) L) fun L =>
          force (Nat.add k l) fun l => force (Nat.shiftRight w (Nat.add 10 W)) fun w => ih w L l f
    else false) m

/-- `m` equations with exactly two terms, with direction and multiplicity: the two sides of their sum. -/
def ego (n t W m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ L l R r f => f L l R r) (fun _ ih w L l R r f =>
    match eqE n t (Nat.mod w 16384) with
    | some [a, b] => force (Nat.mod (Nat.shiftRight w 15) (Nat.pow 2 W)) fun k =>
        ifb Nat.beq (Nat.mod (Nat.shiftRight w 14) 2) 1 then
          force (Nat.add (Nat.mul k (enc a.2)) L) fun L => force (Nat.add (Nat.mul k a.2.length) l) fun l =>
          force (Nat.add (Nat.mul k (enc b.2)) R) fun R => force (Nat.add (Nat.mul k b.2.length) r) fun r =>
            force (Nat.shiftRight w (Nat.add 15 W)) fun w => ih w L l R r f
        else
          force (Nat.add (Nat.mul k (enc b.2)) L) fun L => force (Nat.add (Nat.mul k b.2.length) l) fun l =>
          force (Nat.add (Nat.mul k (enc a.2)) R) fun R => force (Nat.add (Nat.mul k a.2.length) r) fun r =>
            force (Nat.shiftRight w (Nat.add 15 W)) fun w => ih w L l R r f
    | _ => false) m

/-! ### Certificates and trees -/

/-- A digit that is a slot. -/
def sld (d : ℕ) : Bool := ne' d 0 ⋏ Nat.blt d 4

def triOK (n t i j k : ℕ) : Bool :=
  Nat.blt i n ⋏ Nat.blt j n ⋏ Nat.blt k n ⋏ ne' i j ⋏ ne' i k ⋏ ne' j k ⋏ sld (dg t i j) ⋏ sld (dg t j k) ⋏
    Nat.beq (dg t i j) (dg t i k) ⋏ Nat.beq (dg t j i) (dg t j k)
def quadOK (n t i j k l : ℕ) : Bool :=
  Nat.blt i n ⋏ Nat.blt j n ⋏ Nat.blt k n ⋏ Nat.blt l n ⋏ ne' i j ⋏ ne' j k ⋏ ne' k l ⋏ ne' l i ⋏ ne' i k ⋏ ne' j l ⋏
    sld (dg t i j) ⋏ sld (dg t j k) ⋏ sld (dg t k l) ⋏ sld (dg t l i) ⋏
    Nat.beq (dg t i j) (dg t i l) ⋏ Nat.beq (dg t j i) (dg t j k) ⋏ Nat.beq (dg t k j) (dg t k l) ⋏ Nat.beq (dg t l k) (dg t l i)

/-- **The certificate `w`** for a table: signs, logarithms, a triangle or a cycle of four. -/
def certOK (n t w : ℕ) : Bool :=
  ifb Nat.beq (Nat.mod w 4) 0 then
    force (Nat.mod (Nat.shiftRight w 2) 256) fun N =>
      xgo n t N (Nat.pow 2 N) (Nat.mod (Nat.shiftRight w 10) (Nat.pow 2 N)) N (Nat.shiftRight w (Nat.add 10 N)) []
  else ifb Nat.beq (Nat.mod w 4) 1 then
    force (Nat.mod (Nat.shiftRight w 18) 256) fun W =>
      pgo n t W (Nat.mod (Nat.shiftRight w 10) 256) (Nat.shiftRight w 26) 0 0 fun v S s =>
        ego n t W (Nat.mod (Nat.shiftRight w 2) 256) v 0 0 0 0 fun L l R r =>
          Nat.beq L (Nat.add S R) ⋏ Nat.blt 0 s ⋏ Nat.blt l 1048576 ⋏ Nat.blt (Nat.add s r) 1048576
  else ifb Nat.beq (Nat.mod w 4) 2 then
    triOK n t (Nat.mod (Nat.shiftRight w 2) 16) (Nat.mod (Nat.shiftRight w 6) 16) (Nat.mod (Nat.shiftRight w 10) 16)
  else quadOK n t (Nat.mod (Nat.shiftRight w 2) 16) (Nat.mod (Nat.shiftRight w 6) 16) (Nat.mod (Nat.shiftRight w 10) 16)
    (Nat.mod (Nat.shiftRight w 14) 16)

/-- A search tree.  `c w`: the certificate `w`; `r i g a`: this is table number `i` of the list of excluded tables, in the order `g` of the
bases and the orders `a` of the slots; `n i j …`: the nine choices of the slots for the pair `i, j`; `z`: a choice that is
covered by another one, because two slots are not yet in use. -/
inductive Tree
  | z
  | c (w : ℕ)
  | r (i g a : ℕ)
  | n (i j : ℕ) (c00 c01 c02 c10 c11 c12 c20 c21 c22 : Tree)

def anyB (k : ℕ) (f : ℕ → Bool) : Bool := Nat.rec false (fun j r => f j ⋎ r) k
def allB (k : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun j r => f j ⋏ r) k

/-- Slot `a` of base `i` is in use. -/
def used (t i a : ℕ) : Bool := anyB 9 fun j => Nat.beq (dg t i j) (Nat.succ a)
/-- Slot `u` is in use, or it is the first one that is not. -/
def can (t i u : ℕ) : Bool :=
  ifb Nat.beq u 0 then true else used t i u ⋎ (ifb Nat.beq u 1 then used t i 0 else used t i 0 ⋏ used t i 1)

/-- The image of slot `a` in the order number `c` of the slots. -/
def pt (c a : ℕ) : ℕ := Nat.mod (Nat.shiftRight 6746936868 (Nat.mul 2 (Nat.add (Nat.mul 3 c) a))) 4
/-- The same for digits. -/
def tr (c d : ℕ) : ℕ := ifb Nat.beq d 4 then 4 else Nat.succ (pt c (Nat.pred d))

/-- The table `R` with the bases in the order `g` and the slots in the orders `a` is contained in `t`; `h`: the pairs without contact. -/
def sameOK (n h t R g a : ℕ) : Bool :=
  allB n fun i => Nat.blt (Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16) n ⋏ Nat.blt (Nat.mod (Nat.shiftRight a (Nat.mul 3 i)) 8) 6 ⋏
    allB n fun j => Nat.beq i j ⋎
      (ne' (Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16) (Nat.mod (Nat.shiftRight g (Nat.mul 4 j)) 16) ⋏
      (ifb Nat.beq (dg h (Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16) (Nat.mod (Nat.shiftRight g (Nat.mul 4 j)) 16)) 4 then Nat.beq (dg h i j) 4 else true) ⋏
      (Nat.beq (dg R i j) 0 ⋎ (Nat.blt (dg R i j) 5 ⋏
        Nat.beq (dg t (Nat.mod (Nat.shiftRight g (Nat.mul 4 i)) 16) (Nat.mod (Nat.shiftRight g (Nat.mul 4 j)) 16))
          (tr (Nat.mod (Nat.shiftRight a (Nat.mul 3 i)) 8) (dg R i j)))))

def nth : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | a :: l, k => Nat.rec (some a) (fun m _ => nth l m) k

/-- One of the nine choices. -/
def opt (t i j u v : ℕ) (f : ℕ → Bool) : Bool :=
  ifb can t i u ⋏ can t j v then force (put (put t i j (Nat.succ u)) j i (Nat.succ v)) f else true

/-- **The check of a tree**: `n` bases, `h` the pairs without contact, `L` the excluded tables. -/
def chk (n h : ℕ) (L : List ℕ) (T : Tree) : ℕ → Bool :=
  Tree.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun w t => certOK n t w)
    (fun i g a t => match nth L i with
      | none => false
      | some R => sameOK n h t R g a)
    (fun i j _ _ _ _ _ _ _ _ _ f00 f01 f02 f10 f11 f12 f20 f21 f22 t =>
      Nat.blt i n ⋏ Nat.blt j n ⋏ ne' i j ⋏ Nat.beq (dg t i j) 0 ⋏ Nat.beq (dg t j i) 0 ⋏ ne' (dg h i j) 4 ⋏ 
        opt t i j 0 0 f00 ⋏ opt t i j 0 1 f01 ⋏ opt t i j 0 2 f02 ⋏ opt t i j 1 0 f10 ⋏ opt t i j 1 1 f11 ⋏ opt t i j 1 2 f12 ⋏
        opt t i j 2 0 f20 ⋏ opt t i j 2 1 f21 ⋏ opt t i j 2 2 f22) T

end
end AlmostAllContacts
