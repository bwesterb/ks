import ThreeSquares.Statement

/-!
# The checker for sign certificates (programs only; soundness is in `Sound.lean`)

Nothing here has to be trusted.  The functions are written with the operations and raw numerals
that the kernel of Lean computes directly.

A *row* is a number `p + 32 a + 1024 b + 32768 q`: the walk `p, a, b, q` with three edges.
A *vector* over the field with two elements is a natural number, read as its set of binary digits,
added by `xor`.  Place 0 is the constant; place `32 p + q` (`p < q`) is the sign of `p · q`; place
`1024 (x + 1) + 32 a + b` (`a < b`) is the sign of the wedge `a, x, b`.
`B` is twice the number whose `len` digits are the graph.
-/

namespace PathSigns

/-- `f x`, but the kernel works out `x` first. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f (nat_lit 0)) (fun k _ => f (Nat.succ k)) x

def band (a b : Bool) : Bool := Bool.rec false b a

/-- Digit `p` from the front. -/
def dig (len B p : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight B (Nat.sub len p)) (nat_lit 1)) (nat_lit 1)
def tri (j i : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul j (Nat.pred j)) (nat_lit 2)) i
def ed1 (len B i j : ℕ) (t : Bool) : Bool := Bool.rec false (dig len B (tri i j)) t
def ed2 (len B i j : ℕ) (t : Bool) : Bool :=
  Bool.rec (ed1 len B i j (Nat.ble (Nat.succ j) i)) (dig len B (tri j i)) t
/-- `i` and `j` are joined. -/
def ed (len B i j : ℕ) : Bool := ed2 len B i j (Nat.ble (Nat.succ i) j)

/-- The vector with one digit. -/
def sh (o i j : ℕ) : ℕ :=
  Nat.shiftLeft (nat_lit 1) (Nat.add o (Nat.add (Nat.mul (nat_lit 32) i) j))

def wd1 (o i j acc : ℕ) (t : Bool) : ℕ :=
  Bool.rec (Nat.xor acc (sh o i j)) (Nat.xor (Nat.xor acc (sh o j i)) (nat_lit 1)) t
/-- Add the wedge `i, x, j`. -/
def wd (x i j acc : ℕ) : ℕ := wd1 (Nat.mul (nat_lit 1024) (Nat.succ x)) i j acc (Nat.ble j i)

def dt1 (i j acc : ℕ) (t : Bool) : ℕ :=
  Bool.rec (Nat.xor acc (sh (nat_lit 0) i j)) (Nat.xor acc (sh (nat_lit 0) j i)) t
def dt2 (i j acc : ℕ) (t : Bool) : ℕ := Bool.rec (dt1 i j acc (Nat.ble j i)) acc t
/-- Add the dot product of `i` and `j`; it is positive if `i = j`. -/
def dt (i j acc : ℕ) : ℕ := dt2 i j acc (Nat.beq i j)

def neq (i j : ℕ) : Bool := Bool.rec true false (Nat.beq i j)

/-- `p, a, b, q` is a walk with three edges and no step back at once. -/
def walk (len B p a b q : ℕ) : Bool :=
  band (ed len B p a) (band (ed len B a b) (band (ed len B b q) (band (neq p b) (neq a q))))

def step (len B p a b q acc : ℕ) (k : ℕ → Bool) : Bool :=
  band (walk len B p a b q) (force (wd b a q (wd a p b (dt p q acc))) k)

/-- The last five binary digits. -/
def bt (c : ℕ) : ℕ := Nat.land c (nat_lit 31)

def row (len B c acc : ℕ) (k : ℕ → Bool) : Bool :=
  step len B (bt c) (bt (Nat.shiftRight c (nat_lit 5))) (bt (Nat.shiftRight c (nat_lit 10)))
    (bt (Nat.shiftRight c (nat_lit 15))) acc k

def next (len B : ℕ) (ih : ℕ → ℕ → Bool) (c acc : ℕ) : Bool :=
  row len B c acc fun acc => force (Nat.shiftRight c (nat_lit 20)) fun c => ih c acc

/-- Add the `k` rows packed in `c` (20 digits each) to `acc`, then ask `fin`. -/
def go (len B k : ℕ) (fin : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ acc => fin acc) (fun _ ih c acc => next len B ih c acc) k

def isOne (acc : ℕ) : Bool := Nat.beq acc (nat_lit 1)

/-- The digits after the last pair are zero. -/
def okPad (n len bits : ℕ) : Bool := Nat.beq (bits % 2 ^ (len - n * (n - 1) / 2)) 0

/-- Parity refutation: `c` is the number of rows (10 digits), then the rows; they add up to
the constant 1. -/
def parity (n len bits c : ℕ) : Bool :=
  band (okPad n len bits) (force (Nat.mul (nat_lit 2) bits) fun B =>
    force (Nat.shiftRight c (nat_lit 10)) fun d =>
      force (Nat.land c (nat_lit 1023)) fun k => go len B k isOne d (nat_lit 0))

/-- The same for a list of graphs with a list of certificates. -/
def parityAll (n len : ℕ) (l : List ℕ) : List ℕ → Bool :=
  List.rec (fun _ => true) (fun s _ ih cs =>
    List.rec false (fun c cs _ => band (parity n len s c) (ih cs)) cs) l

/-! ### Section 3: case distinctions by an edge and a base -/

/-- `leaf h k c`: the hypotheses with numbers `h` and `k` rows add up to 1.  `node`: six walks from
the ends `u, v` of an edge to a base `a, b, c`, in the order `ua, va, ub, vb, uc, vc`.  Left: the
products at `a` and `b` have different signs; right: equal ones there, different ones at `b, c`. -/
inductive Tree where
  | leaf (h : List ℕ) (k c : ℕ) : Tree
  | node (r1 r2 r3 r4 r5 r6 : ℕ) (left right : Tree) : Tree

/-- The row `r` is a walk from `u` to `z`. -/
def fromTo (len B r u z : ℕ) : Bool :=
  Nat.beq (bt r) u && Nat.beq (bt (r >>> 15)) z &&
    walk len B (bt r) (bt (r >>> 5)) (bt (r >>> 10)) (bt (r >>> 15))

def sel (H : List ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: l => Nat.xor (H.getD i 0) (sel H l)

/-- `(u·a)(v·a)(u·b)(v·b)` as a vector. -/
def four (u v a b : ℕ) : ℕ := dt u a (dt v a (dt u b (dt v b 0)))

def tree (len B : ℕ) : Tree → List ℕ → Bool
  | .leaf h k c, H => go len B k isOne c (sel H h)
  | .node r1 r2 r3 r4 r5 r6 s t, H =>
    (fun u v a b c =>
      fromTo len B r1 u a && fromTo len B r2 v a && fromTo len B r3 u b && fromTo len B r4 v b &&
      fromTo len B r5 u c && fromTo len B r6 v c &&
      ed len B u v && ed len B a b && ed len B a c && ed len B b c &&
      tree len B s (Nat.xor (four u v a b) 1 :: H) &&
      tree len B t (Nat.xor (four u v b c) 1 :: four u v a b :: H))
    (bt r1) (bt r2) (bt (r1 >>> 15)) (bt (r3 >>> 15)) (bt (r5 >>> 15))

def signs (n len bits : ℕ) (t : Tree) : Bool := okPad n len bits && tree len (2 * bits) t []

/-! ### Section 4: magnitudes

A certificate is two lists of pairs (multiplier, row).  The rows of `P` minus those of `N`, as
equations between logarithms, leave no dot product and only nonnegative coefficients at wedges that
are not in a base.  As the logarithms are `≤ 0`, those with positive coefficient are 0. -/

def kD (r : ℕ) : ℕ :=
  bif Nat.beq (bt r) (bt (r >>> 15)) then 0 else pk (bt r) (bt (r >>> 15))
where pk (i j : ℕ) : ℕ := bif Nat.ble j i then 32 * j + i else 32 * i + j
/-- The places of the two wedges. -/
def k1 (r : ℕ) : ℕ := 1024 * (bt (r >>> 5) + 1) + kD.pk (bt r) (bt (r >>> 10))
def k2 (r : ℕ) : ℕ := 1024 * (bt (r >>> 10) + 1) + kD.pk (bt (r >>> 5)) (bt (r >>> 15))

def coefD (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, r) :: l => (bif Nat.beq (kD r) k then m else 0) + coefD k l
def coef (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, r) :: l => (bif Nat.beq (k1 r) k then m else 0) + (bif Nat.beq (k2 r) k then m else 0) + coef k l

/-- The wedge at place `k` lies in a base. -/
def inBase (len B k : ℕ) : Bool := ed len B (k % 1024 / 32) (k % 32)
def okPlace (len B : ℕ) (P N : List (ℕ × ℕ)) (k : ℕ) : Bool := inBase len B k || Nat.ble (coef k N) (coef k P)
def okSize (len B : ℕ) (P N : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  walk len B (bt r) (bt (r >>> 5)) (bt (r >>> 10)) (bt (r >>> 15)) &&
  (Nat.beq (kD r) 0 || Nat.beq (coefD (kD r) P) (coefD (kD r) N)) &&
  okPlace len B P N (k1 r) && okPlace len B P N (k2 r)
/-- The magnitude at `a, x, b` is forced to be 1. -/
def forced (len B : ℕ) (P N : List (ℕ × ℕ)) (x a b : ℕ) : Bool :=
  ed len B x a && ed len B x b && neq a b &&
    (ed len B a b || Nat.ble (coef (1024 * (x + 1) + kD.pk a b) N + 1) (coef (1024 * (x + 1) + kD.pk a b) P))
def sizes (n len bits x a b c : ℕ) (P N : List (ℕ × ℕ)) : Bool :=
  okPad n len bits && (P ++ N).all (fun e => okSize len (2 * bits) P N e.2) &&
    neq b c && forced len (2 * bits) P N x a b && forced len (2 * bits) P N x a c

/-- The three kinds together. -/
inductive Cert where
  | parity (c : ℕ) : Cert
  | signs (t : Tree) : Cert
  | sizes (x a b c : ℕ) (P N : List (ℕ × ℕ)) : Cert

def check (n len bits : ℕ) : Cert → Bool
  | .parity c => parity n len bits c
  | .signs t => signs n len bits t
  | .sizes x a b c P N => sizes n len bits x a b c P N

def checkAll (n len : ℕ) : List ℕ → List Cert → Bool
  | [], _ => true
  | s :: ss, c :: cs => check n len s c && checkAll n len ss cs
  | _ :: _, [] => false

end PathSigns
