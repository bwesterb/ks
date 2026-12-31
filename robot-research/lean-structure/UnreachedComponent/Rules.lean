import UnreachedComponent.Statement

/-!
# A checker for search trees on the graphs of section 3

A *state* is a set of known edges on the labels `0, ..., m-1` with a list of words known to be unsuccessful.  A table lists states; each comes with a rule that reduces it to
states earlier in the table, up to a relabelling.  `run`: if every rule is right, the first state is only met by the graphs in the list `pat`.
-/

namespace UnreachedComponent

/-! ### Numbers -/

/-- The digit `i` of `p` in base 16. -/
def nib (p i : ℕ) : ℕ := (p >>> (4 * i)) % 16

/-- The digits of `x` in base `2 ^ s`, until 0. -/
def digs (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => bif Nat.beq x 0 then [] else (x % 2 ^ s) :: digs s f (x >>> s)

/-- The first `n` digits. -/
def digsN (s : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => (x % 2 ^ s) :: digsN s n (x >>> s)

/-- The code of the word "the axis `a` is not available". -/
def axc (a : ℕ) : ℕ := 65536 * (a + 1)

def has (M i j : ℕ) : Bool := Nat.testBit M (16 * i + j)
def ins (M i j : ℕ) : ℕ := (M ||| 2 ^ (16 * i + j)) ||| 2 ^ (16 * j + i)
def row (M i : ℕ) : ℕ := (M >>> (16 * i)) % 65536

/-! ### Tables -/

/-- One configuration.  `mu`: the partners (digits); `bm`: the edges that are always there.  `ax`: axes that are not available.  `com`: labels that can be one.  `ex`: some axis is not
available.  `alt`: of two labels known to be different one can be one. -/
structure Cfg where
  m : ℕ
  mu : ℕ
  bm : ℕ
  ax : List ℕ
  com : List ℕ
  ex : Bool
  alt : Bool
  pat : List (List ℕ)

structure Node where
  ed : ℕ
  ws : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  ch : ℕ

inductive Table where
  | nil : Table
  | node (l : Table) (n : Node) (r : Table) : Table

def Table.get : Table → ℕ → Node
  | .nil, _ => ⟨0, 0, 9, 0, 0, 0⟩
  | .node l n r, i => bif Nat.beq i 0 then n else bif Nat.beq (i % 2) 1 then l.get (i / 2) else r.get (i / 2 - 1)

variable (c : Cfg)

def Cfg.pt (i : ℕ) : ℕ := nib c.mu i
def eds (n : Node) : List ℕ := digs 8 60 n.ed
def wsl (n : Node) : List ℕ := digs 20 20 n.ws
def mask (n : Node) : ℕ := (eds n).foldl (fun M e => ins M (e / 16) (e % 16)) c.bm
def labels : List ℕ := List.range c.m

/-- `p` is a relabelling. -/
def permOK (p : ℕ) : Bool :=
  (labels c).all (fun i => Nat.blt (nib p i) c.m && ((Nat.blt i 3 == Nat.blt (nib p i) 3) && Nat.beq (nib p (c.pt i)) (c.pt (nib p i)))) &&
    (labels c).all fun i => (labels c).any fun j => Nat.beq (nib p j) i

/-- The word `w` for the new labels is `w'` for the old ones. -/
def imgOK (p w w' : ℕ) : Bool :=
  bif Nat.blt w 65536 then Nat.blt w' 65536 && (labels c).all fun i => Nat.testBit w i == Nat.testBit w' (nib p i)
  else Nat.beq w' (axc (nib p (w / 65536 - 1)))

def refOK (t : Table) (own M : ℕ) (W : List ℕ) (e : ℕ) : Bool :=
  let p := (e >>> 2) % 2 ^ 48
  let j := e >>> 50
  Nat.blt j own && (permOK c p && ((eds (t.get j)).all (fun e => Nat.blt (e / 16) c.m && (Nat.blt (e % 16) c.m && has M (nib p (e / 16)) (nib p (e % 16)))) && (wsl (t.get j)).all fun w => W.any fun w' => imgOK c p w w'))

/-- A path of two or three edges from `i` to `j`: they are not joined. -/
def wit (M i j e : ℕ) : Bool :=
  let x := (e >>> 2) % 16
  let y := (e >>> 6) % 16
  has M i x && (has M j y && bif Nat.beq x y then Nat.ble 3 i || Nat.ble 3 j else has M x y && (!Nat.beq i y && !Nat.beq j x))

/-- The same without a witness. -/
def apart (M i j : ℕ) : Bool :=
  ((Nat.ble 3 i || Nat.ble 3 j) && (labels c).any fun x => has M i x && has M j x) ||
    (labels c).any fun x => has M i x && (!Nat.beq j x && (labels c).any fun y => has M x y && (has M j y && (!Nat.beq i y && !Nat.beq x y)))

def kid (t : Table) (own M : ℕ) (W : List ℕ) (i j e : ℕ) : Bool :=
  bif Nat.beq (e % 4) 3 then wit M i j e else Nat.beq (e % 4) 1 && refOK c t own (ins M i j) W e

def prs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ prs l

def kids (t : Table) (own M : ℕ) (W : List ℕ) : List (ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: l, e :: es => kid c t own M W p.1 p.2 e && kids t own M W l es

def members (T : ℕ) : List ℕ := (labels c).filter fun i => Nat.testBit T i

/-- `T` passes the test for the word `w`. -/
def tok (w T : ℕ) : Bool :=
  bif Nat.blt w 65536 then
    (labels c).all (fun i => !(Nat.testBit T i && Nat.testBit w i)) && ((Nat.testBit T 0 || (Nat.testBit T 1 || Nat.testBit T 2)) &&
      (labels c).all fun i => Nat.beq (c.pt i) i || (Nat.testBit w i || (Nat.testBit T i || Nat.testBit T (c.pt i))))
  else Nat.testBit T (w / 65536 - 1) && (Nat.blt (w / 65536 - 1) c.m && (labels c).all fun i => Nat.beq (c.pt i) i || (Nat.testBit T i || Nat.testBit T (c.pt i)))

/-- The word in which exactly the labels of `v` and of the axes in `A` are one. -/
def wcode (v A : ℕ) : ℕ :=
  let one := fun i => 2 ^ i ||| 2 ^ c.pt i
  one v ||| ((bif Nat.testBit A 0 then one 0 else 0) ||| ((bif Nat.testBit A 1 then one 1 else 0) ||| bif Nat.testBit A 2 then one 2 else 0))

def wkid (t : Table) (own M : ℕ) (W : List ℕ) (w e : ℕ) : Bool :=
  bif Nat.beq (e % 4) 2 then tok c w (e >>> 2) && (prs (members c (e >>> 2))).all fun p => apart c M p.1 p.2
  else Nat.beq (e % 4) 1 && refOK c t own M (w :: W) e

def words (t : Table) (own M : ℕ) (W : List ℕ) (v : ℕ) (ch : List ℕ) : Bool :=
  (List.range 7).all fun A => (Nat.blt v 3 && !Nat.testBit A v) || wkid c t own M W (wcode c v A) (ch.getD A 0)

def okNode (t : Table) (own : ℕ) : Bool :=
  let n := t.get own
  let M := mask c n
  let W := wsl n ++ c.ax.map fun a => axc a
  bif Nat.beq n.k 0 then W.any (Nat.beq n.a) && (tok c n.a n.b && kids c t own M W (prs (members c n.b)) (digsN 64 66 n.ch))
  else bif Nat.beq n.k 1 then c.com.any (Nat.beq n.a) && words c t own M W n.a (digsN 64 7 n.ch)
  else bif Nat.beq n.k 2 then
    let v := n.b % 16
    let k := n.b / 16 % 16
    c.alt && ((Nat.ble 3 n.a && Nat.blt n.a c.m) && ((Nat.ble 3 v && Nat.blt v c.m) && ((!Nat.beq n.a v && !Nat.beq (c.pt n.a) v) &&
      ((has M n.a v || (has M n.a k && has M v k)) && (words c t own M W n.a (digsN 64 7 n.ch) && words c t own M W v (digsN 64 7 (n.ch >>> 448)))))))
  else bif Nat.beq n.k 3 then c.ex && (List.range 3).all fun a => refOK c t own M (axc a :: W) ((digsN 64 3 n.ch).getD a 0)
  else bif Nat.beq n.k 4 then Nat.blt n.a c.m && (labels c).all fun u => Nat.beq u n.a || (Nat.beq u n.b || kid c t own M W n.a u ((digsN 64 16 n.ch).getD u 0))
  else Nat.beq n.k 5 && (c.pat.any fun p => p.all fun e => has M (e / 16) (e % 16))

/-- The nodes from `i` on, `n` of them, are right. -/
def okFrom (t : Table) (i n : ℕ) : Bool := (List.range n).all fun j => okNode c t (i + j)

/-- The configuration itself: partners and permanent edges. -/
def okCfg : Bool :=
  Nat.blt c.m 17 && (Nat.blt 2 c.m && ((labels c).all (fun i => Nat.blt (c.pt i) c.m) &&
    (List.range 256).all fun n => !Nat.testBit c.bm n || (Nat.blt (n / 16) c.m && (Nat.blt (n % 16) c.m && (!Nat.beq (n / 16) (n % 16) && ((Nat.blt (n / 16) 3 && Nat.blt (n % 16) 3) || Nat.beq (c.pt (n / 16)) (n % 16))))))) &&
    Nat.beq (c.bm >>> 256) 0

end UnreachedComponent
