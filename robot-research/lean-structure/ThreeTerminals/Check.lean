import ThreeTerminals.Table

/-! # A checker for the enumeration of the graphs of section 3

`K` codes a graph on the labels `0, ..., n-1` (`n ≤ 16`): bit `16 i + j` says that `i` and `j` are joined.  The representatives are
the leaves of a tree, in the order of the number of edges.  For every representative the data give

* `ws`: for every edge that can be added without a 4-cycle (if every vertex is in a triangle), or for every triangle that can be
  added at the first vertex outside all triangles (otherwise), a later representative (with a number below `N`) and a relabelling that embeds it in the
  enlarged graph;
* `T`: the triangles;
* `W`: colourings such that every three vertices, no two joined, are avoided by one of them, except for
* `E`: the exceptional triples, each with a reason.

Everything here is computation; the meaning is proved in `Sound.lean`. -/

namespace ThreeTerminals

/-- Bit `k` of `x`. -/
def tb (x k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1

/-- `i` and `j` are joined. -/
def aj (K i j : ℕ) : Bool := tb K (Nat.add (Nat.mul 16 i) j)

/-- The neighbours of `i`. -/
def nb (K i : ℕ) : ℕ := Nat.mod (Nat.shiftRight K (Nat.mul 16 i)) 65536

/-- `p` holds for all numbers below `n`. -/
def allB (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allB p k

/-- The union of the sets `f k`, `k < n`. -/
def orB (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.lor (f k) (orB f k)

/-- `f x`; the match makes the kernel evaluate `x` first. -/
def force {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k + 1 => f (Nat.succ k)

/-- The union of the rows of the members of `x`. -/
def stp (K n x : ℕ) : ℕ := orB (fun a => bif tb x a then nb K a else 0) n

/-- The edges `e = 16 i + j`, `j < i`, are the digits of `x` in base 256, up to the first digit 0; at most `k` of them. -/
def edges (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => bif Nat.beq (Nat.mod x 256) 0 then true else p (Nat.mod x 256) && force (edges p k) (Nat.div x 256)

/-- The edge `ij` as a code. -/
def ed (i j : ℕ) : ℕ := Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 i) j)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 16 j) i))

/-- The code of the graph with the edges `x`. -/
def graphOf : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => bif Nat.beq (Nat.mod x 256) 0 then 0 else
      Nat.lor (ed (Nat.div (Nat.mod x 256) 16) (Nat.mod (Nat.mod x 256) 16)) (force (graphOf k) (Nat.div x 256))

inductive Tree
  | leaf (k : ℕ)
  | node (a b : Tree)

/-- The leaf with the number `i` in a tree of depth `d`. -/
def Tree.get : Tree → ℕ → ℕ → ℕ
  | .leaf k, _, _ => k
  | .node _ _, 0, _ => 0
  | .node a b, d + 1, i => bif tb i d then b.get d i else a.get d i

/-- Hex digit `a` of `w`. -/
def dg (w a : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 4 a)) 16

/-- The entry `w`: a later representative (with a number below `N`) and a relabelling `a ↦` hex digit `a`, which embeds it in `H`. -/
def chk (t : Tree) (d N n q H w : ℕ) : Bool :=
  Nat.blt q (Nat.shiftRight w 64) && Nat.blt (Nat.shiftRight w 64) N && Nat.beq (orB (fun a => Nat.shiftLeft 1 (dg w a)) n) (Nat.sub (Nat.shiftLeft 1 n) 1) &&
  force (fun H => force (edges (fun e => aj H (dg w (Nat.div e 16)) (dg w (Nat.mod e 16))) 64) (t.get d (Nat.shiftRight w 64))) H

/-- For the pairs `j < i` outside `bad` the enlarged graphs `H i j` have the entries of the list. -/
def goJ (c : ℕ → ℕ → Bool) (bad : ℕ) (cont : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, ws => cont ws
  | j + 1, ws => bif tb bad j then goJ c bad cont j ws else
      match ws with
      | [] => false
      | w :: ws => c j w && goJ c bad cont j ws

def goI (c : ℕ → ℕ → ℕ → Bool) (bad : ℕ → ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | i + 1, ws => force (fun b => goJ (c i) b (goI c bad i) i ws) (bad i)

/-- The list `T` contains the triangles of `K` (edges `x`): for every edge `ij` with common neighbours the set of `i`, `j` and these. -/
def triOK (K x n : ℕ) (T : List ℕ) : Bool :=
  edges (fun e => Nat.blt (Nat.div e 16) n && Nat.blt (Nat.mod e 16) n && (Nat.beq (Nat.land (nb K (Nat.div e 16)) (nb K (Nat.mod e 16))) 0 || T.any fun t => Nat.beq t
    (Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.div e 16)) (Nat.shiftLeft 1 (Nat.mod e 16)))
      (Nat.land (nb K (Nat.div e 16)) (nb K (Nat.mod e 16)))))) 64 x

/-- `c` is a colouring. -/
def colOK (K n : ℕ) (T : List ℕ) (c : ℕ) : Bool :=
  allB (fun i => !tb c i || Nat.beq (Nat.land (nb K i) c) 0) n && T.all fun t => !Nat.beq (Nat.land t c) 0

/-- What the masks that avoid `i` and `j` have in common. -/
def meetW (i j : ℕ) : List ℕ → ℕ
  | [] => 65535
  | c :: W => bif tb c i || tb c j then meetW i j W else Nat.land c (meetW i j W)

/-- The rows as a list, for `enum` of `Table.lean`. -/
def rowsOf (K n : ℕ) : List ℕ := (List.range n).map (nb K)

/-- `e` embeds the table `rows` with `k` labels in `K`. -/
def patOK (K n k : ℕ) (rows : List ℕ) (e : ℕ) : Bool :=
  allB (fun a => Nat.blt (dg e a) n && allB (fun b => (Nat.beq a b || !Nat.beq (dg e a) (dg e b)) &&
    (!bit rows a b || aj K (dg e a) (dg e b))) k) k

/-- An exceptional triple `i, j, k` with a reason: `r = 0, 1, 2`: the graph contains `g13a`, `g13b`, `g13c`; 3: it contains `g14`
(and `n = 14`); 4: the colouring `e` contains the triple (and `n = 14`); 5: two of the three have a pair of values that no colouring has. -/
def excOK (K n : ℕ) (T : List ℕ) (i j k r e : ℕ) : Bool :=
  match r with
  | 0 => patOK K n 13 g13a e
  | 1 => patOK K n 13 g13b e
  | 2 => patOK K n 13 g13c e
  | 3 => Nat.beq n 14 && patOK K n 14 g14 e
  | 4 => Nat.beq n 14 && colOK K n T e && tb e i && tb e j && tb e k
  | _ => -- e = a + 16 b + 256 p + 512 q
      let a := e % 16; let b := e / 16 % 16
      (Nat.beq a i || Nat.beq a j || Nat.beq a k) && (Nat.beq b i || Nat.beq b j || Nat.beq b k) && !Nat.beq a b &&
      (enum (rowsOf K n) n).all fun O => !(tb O a == tb e 8 && tb O b == tb e 9)

/-- Every three labels `k < j < i`, no two joined, are avoided by a mask or listed. -/
def leafOK (K x n : ℕ) (T W : List ℕ) (E : List (ℕ × ℕ × ℕ)) : Bool :=
  triOK K x n T && W.all (colOK K n T) && allB (fun i => allB (fun j => aj K i j ||
    (Nat.beq (Nat.land (Nat.land (meetW i j W) (Nat.sub (Nat.shiftLeft 1 j) 1)) (Nat.xor 65535 (Nat.lor (nb K i) (nb K j)))) 0 ||
    allB (fun k => !tb (meetW i j W) k || aj K i k || aj K j k ||
    E.any fun e => Nat.beq e.1 (Nat.add (Nat.mul 256 i) (Nat.add (Nat.mul 16 j) k)) && excOK K n T i j k e.2.1 e.2.2) j)) i) n

/-- The first label outside all edges, or `n`. -/
def firstFree (K n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => bif Nat.beq (nb K (n - (k + 1))) 0 then n - (k + 1) else firstFree K n k

/-- The check of the representative with the edges `x` and the number `q`. -/
def repOK (t : Tree) (d N n q x : ℕ) (D : List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  force (fun K => force (fun v => bif Nat.blt v n then
      Nat.beq (nb K v) 0 && edges (fun e => Nat.blt (Nat.div e 16) n && Nat.blt (Nat.mod e 16) n &&
        !Nat.beq (Nat.land (nb K (Nat.div e 16)) (nb K (Nat.mod e 16))) 0) 64 x &&
      goI (fun i j w => chk t d N n q (Nat.lor K (Nat.lor (ed i j) (Nat.lor (ed i v) (ed j v)))) w)
        (fun i => bif Nat.beq i v then 65535 else
          Nat.lor (force (fun N => Nat.lor N (stp K n N)) (stp K n (nb K i))) (Nat.shiftLeft 1 v)) n D.1
    else goI (fun i j w => chk t d N n q (Nat.lor K (ed i j)) w) (fun i => force (stp K n) (stp K n (nb K i))) n D.1 &&
      leafOK K x n D.2.1 D.2.2.1 D.2.2.2) (firstFree K n n)) (graphOf 64 x)

/-- The check of a list of representatives from the number `q` on. -/
def listOK (t : Tree) (d N n : ℕ) : ℕ → List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) → Bool
  | _, [] => true
  | q, D :: L => force (fun x => repOK t d N n q x D) (t.get d q) && listOK t d N n (q + 1) L

end ThreeTerminals
