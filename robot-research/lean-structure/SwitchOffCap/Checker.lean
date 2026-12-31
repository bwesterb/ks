import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic

/-!
# The finite check: programs run by the kernel

A graph on `0, …, n-1`, `n ≤ 10`, is one number `g`: `row g i` are its 16 bits from place `16 i`, and bit `j` of `row g i` says that `i` and `j` are
joined.
* `fits`, `lvl`: every extension of a graph by a new vertex of least degree, without closing a four-cycle, is isomorphic to a graph of the next
  list; the isomorphisms are given.
* `core`: every vertex has two neighbours that are not joined.
* `run`: walks through a refutation tree for one graph.  The state is a list of groups of marked edges, one group per normal.
* `force`: makes the kernel compute a number before it is used several times; it has no other meaning (`force_eq`).
Soundness: `Grow.lean`, `Tree.lean`.
-/

namespace SwitchOffCap

def force {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {β : Type} (n : ℕ) (k : ℕ → β) : force n k = k n := by cases n <;> rfl

/-- Forces all members of a list. -/
def forceL {β : Type} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | x :: l, k => force x fun x => forceL l fun l => k (x :: l)

theorem forceL_eq {β : Type} (l : List ℕ) (k : List ℕ → β) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rw [forceL, force_eq, ih]

/-- Bit `i` of `m`. -/
def tb (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

def row (g i : ℕ) : ℕ := Nat.land (Nat.shiftRight g (Nat.mul 16 i)) 65535

def bit (i : ℕ) : ℕ := Nat.pow 2 i

/-- `p i` for all `i < n`. -/
def all : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => bif p n then all n p else false

def any : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => bif p n then true else any n p

/-- Disjoint sets of bits. -/
def dis (a b : ℕ) : Bool := Nat.beq (Nat.land a b) 0

/-! ### Extensions of graphs -/

/-- One step: the new vertex may or may not be joined to `i`.  A number `M + 2^16 N` is a set `M` with the union `N` of its neighbourhoods. -/
def grow1 (g i : ℕ) : List ℕ → List ℕ
  | [] => []
  | m :: l => bif dis (row g i) (Nat.shiftRight m 16) then
      force (Nat.lor m (Nat.lor (bit i) (Nat.shiftLeft (row g i) 16))) fun m' => m :: m' :: grow1 g i l
    else m :: grow1 g i l

/-- The sets of vertices below `n` of which no two have a common neighbour. -/
def masks (g : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => grow1 g n (masks g n)

/-- The bits `2^n` in the rows of the members of `M`. -/
def col (n M : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => bif tb M i then Nat.lor (col n M i) (bit (Nat.add (Nat.mul 16 i) n)) else col n M i

/-- The graph `g` with the new vertex `n`, joined to the members of `M`. -/
def ext (n g M : ℕ) : ℕ := Nat.lor (Nat.mod g (Nat.pow 2 (Nat.mul 16 n))) (Nat.lor (Nat.shiftLeft M (Nat.mul 16 n)) (col n M n))

/-- The number of bits of `m` below `n`. -/
def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => bif tb m n then Nat.succ (pc n m) else pc n m

/-- The number of bits of `x < 1024`, from a table for four bits. -/
def cnt (x : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.mul 4 (Nat.land x 15))) 15)
    (Nat.add (Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.mul 4 (Nat.land (Nat.shiftRight x 4) 15))) 15)
      (Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.mul 4 (Nat.land (Nat.shiftRight x 8) 15))) 15))

/-- The bits `0, 16, …, 240`. -/
def comb : ℕ := 0x1000100010001000100010001000100010001000100010001000100010001

/-- Row `d` of `low g n` is the set of the vertices with fewer than `d` neighbours. -/
def low (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => force (cnt (row g i)) fun d => Nat.lor (low g i) (Nat.shiftLeft comb (Nat.add (Nat.mul 16 (Nat.succ d)) i))

/-- The extensions to be looked at: those in which the new vertex has the least degree. -/
def candsOf (n g T : ℕ) : List ℕ → List ℕ
  | [] => []
  | m :: l => force (Nat.land m 65535) fun M => force (cnt M) fun d => force (row T d) fun t =>
      bif Nat.beq (row T (Nat.pred d)) 0 then
        bif Nat.beq (Nat.land t M) t then force (ext n g M) fun e => e :: candsOf n g T l else candsOf n g T l
      else candsOf n g T l

def cands (n g : ℕ) : List ℕ := force (low g n) fun T => candsOf n g T (masks g n)

/-- Digit `i` of a packed list of small numbers. -/
def dig (c i : ℕ) : ℕ := Nat.land (Nat.shiftRight c (Nat.mul 4 i)) 15

/-- `k` is `e` with the vertices renamed: vertex `i` of `k` is vertex `dig c i` of `e`. -/
def isoOk (n e k c : ℕ) : Bool :=
  all n fun i => force (dig c i) fun p => force (row k i) fun r => force (row e p) fun r' =>
    bif Nat.blt p n then bif Nat.blt r (bit n) then
      all n fun j => force (dig c j) fun q => bif Nat.beq i j then (bif tb r j then false else true) else bif Nat.beq p q then false else
        bif tb r j then tb r' q else bif tb r' q then false else true
    else false else false

/-- The member number `i` of the list, `0` if there is none. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => nth l i

def nthL : List (List ℕ) → ℕ → List ℕ
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthL l i

/-- Certificates of one graph (`N`: the length of `L'`): the number of the target graph times `16^n`, plus the permutation. -/
def fits (n N : ℕ) (L' : List ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: es, c :: cs => force (Nat.shiftRight c (Nat.mul 4 n)) fun i => bif Nat.blt i N then
      force (nth L' i) fun k => bif isoOk n e k c then fits n N L' es cs else false
    else false

/-- The graphs number `a, …, a + m - 1` of the list `L` of graphs of order `n`. -/
def lvl (n N : ℕ) (L' L : List ℕ) (C : List (List ℕ)) (a m : ℕ) : Bool :=
  all m fun i => fits (n + 1) N L' (cands n (nth L (Nat.add a i))) (nthL C (Nat.add a i))

/-! ### Cores and trees.  An edge `ab`, `b < a`, is the number `16 a + b`. -/

/-- Every vertex has two neighbours that are not joined. -/
def core (n e : ℕ) : Bool := all n fun i => force (row e i) fun r => any n fun a =>
  bif tb r a then bif Nat.beq (Nat.land r (Nat.lor (row e a) (bit a))) r then false else true else false

def fst (d : ℕ) : ℕ := Nat.shiftRight d 4
def snd (d : ℕ) : ℕ := Nat.land d 15

/-- The common neighbours of the two ends. -/
def com (e d : ℕ) : ℕ := Nat.land (row e (fst d)) (row e (snd d))

/-- The numbers `16 a + b`, `b < k`, with `a`, `b` joined, before the list `l`. -/
def pairs1 (e a : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | b + 1, l => bif tb (row e a) b then force (Nat.add (Nat.mul 16 a) b) fun d => pairs1 e a b (d :: l) else pairs1 e a b l

def pairs (e : ℕ) : ℕ → List ℕ → List ℕ
  | 0, l => l
  | a + 1, l => pairs e a (pairs1 e a a l)

/-- The edges in no triangle. -/
def free (e : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: l => bif Nat.beq (com e d) 0 then d :: free e l else free e l

/-- The triangles as sets, each three times. -/
def tris (e : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: l => bif Nat.beq (com e d) 0 then tris e l else Nat.lor (com e d) (Nat.lor (bit (fst d)) (bit (snd d))) :: tris e l

def hits (s d : ℕ) : Bool := bif tb s (fst d) then true else tb s (snd d)

/-- The neighbourhood of an edge. -/
def nb (e d : ℕ) : ℕ := Nat.lor (row e (fst d)) (row e (snd d))

def allL : List ℕ → (ℕ → Bool) → Bool
  | [], _ => true
  | x :: l, p => bif p x then allL l p else false

abbrev State := List (List ℕ)

/-- An edge may have the same normal as the members of the group `g`. -/
def compat (e d : ℕ) (g : List ℕ) : Bool := allL g fun d' => dis (nb e d) (nb e d')

/-- Put the edge into one of the groups (`pre`: the groups before, turned round). -/
def adds (e d : ℕ) (pre : State) : State → List State → List State
  | [], acc => acc
  | g :: gs, acc => bif compat e d g then (pre.reverseAux ((d :: g) :: gs)) :: adds e d (g :: pre) gs acc else adds e d (g :: pre) gs acc

def allG : State → (ℕ → Bool) → Bool
  | [], _ => true
  | g :: gs, p => bif allL g p then allG gs p else false

/-- The selection `s` is independent, meets the triangles and the known marked edges. -/
def good (n e : ℕ) (T : List ℕ) (gs : State) (s : ℕ) : Bool :=
  bif all n fun i => bif tb s i then dis (row e i) s else true then
    bif allL T fun t => bif dis t s then false else true then allG gs (hits s) else false else false

def len : State → ℕ
  | [] => 0
  | _ :: l => Nat.succ (len l)

/-- `s` fails, so some edge that it misses is marked: all ways to add it. -/
def kids (e L : ℕ) (gs : State) (s : ℕ) : List ℕ → List State
  | [] => []
  | d :: F => bif hits s d then kids e L gs s F else
      adds e d [] gs (bif Nat.blt (len gs) L then ([d] :: gs) :: kids e L gs s F else kids e L gs s F)

def adjB (e a b : ℕ) : Bool := tb (row e a) b

/-- The edge `ab` (in any order) is in the group. -/
def inG : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | d :: g, a, b => bif Nat.beq d (Nat.add (Nat.mul 16 a) b) then true else bif Nat.beq d (Nat.add (Nat.mul 16 b) a) then true else inG g a b

def marked : State → ℕ → ℕ → Bool
  | [], _, _ => false
  | g :: gs, a, b => bif inG g a b then true else marked gs a b

/-- A ring of five with three marked edges that are not consecutive. -/
def pentOk (e : ℕ) (gs : State) (k : ℕ) : Bool :=
  let a := dig k 0; let b := dig k 1; let c := dig k 2; let d := dig k 3; let f := dig k 4
  adjB e a b && adjB e b c && adjB e c d && adjB e d f && adjB e f a &&
  !Nat.beq a c && !Nat.beq a d && !Nat.beq b d && !Nat.beq b f && !Nat.beq c f && marked gs a b && marked gs b c && marked gs d f

/-- The pattern of 056bt, section 2. -/
def secOk (e : ℕ) (gs : State) (k : ℕ) : Bool :=
  let v := dig k 0; let p := dig k 1; let a := dig k 2; let a' := dig k 3; let w := dig k 4; let q := dig k 5; let b := dig k 6; let b' := dig k 7
  let g := nthL gs (dig k 8); let g' := nthL gs (dig k 9)
  !Nat.beq (dig k 8) (dig k 9) && inG g v p && inG g a a' && inG g' w q && inG g' b b' &&
  adjB e v w && adjB e a' q && adjB e b' p && adjB e a b && !Nat.beq p w && !Nat.beq q v

/-- A second edge for the group `g` between the groups `pre` (turned round) and `gs`. -/
def second1 (e : ℕ) (pre : State) (g : List ℕ) (gs : State) : List ℕ → List State
  | [] => []
  | d :: F => bif compat e d g then (pre.reverseAux ((d :: g) :: gs)) :: second1 e pre g gs F else second1 e pre g gs F

/-- The group number `k`, which has one edge, gets a second one; `none` if it has not exactly one. -/
def seconds (e : ℕ) (F : List ℕ) : State → State → ℕ → Option (List State)
  | _, [], _ => none
  | pre, g :: gs, k + 1 => seconds e F (g :: pre) gs k
  | pre, [d] :: gs, 0 => some (second1 e pre [d] gs F)
  | _, _ :: _, 0 => none

/-- Runs `r` on all states, one after the other, reading from one stream. -/
def thr (r : State → List ℕ → Option (List ℕ)) : List State → List ℕ → Option (List ℕ)
  | [], cs => some cs
  | g :: gs, cs => match r g cs with
    | none => none
    | some cs' => thr r gs cs'

/-- Walks through the tree given by the numbers of the stream; `none` if anything is wrong. -/
def run (n L e : ℕ) (F T : List ℕ) : ℕ → State → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, gs, c :: cs => force (Nat.div c 4) fun s => match Nat.mod c 4 with
    | 0 => bif good n e T gs s then thr (run n L e F T f) (kids e L gs s F) cs else none
    | 1 => bif pentOk e gs s then some cs else none
    | 2 => bif secOk e gs s then some cs else none
    | _ => bif T.isEmpty && Nat.beq L 3 then
        match seconds e F [] gs s with
        | none => none
        | some l => thr (run n L e F T f) l cs
      else none

/-- All cores in the list are refuted. -/
def refC (n L : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | e :: es, cs => bif core n e then
      match (forceL (pairs e n []) fun P => forceL (free e P) fun F => forceL (tris e P) fun T => run n L e F T 30 [] cs) with
      | none => false
      | some cs' => refC n L es cs'
    else refC n L es cs

/-- The extensions of the graphs number `a, …, a + m - 1` of the list `L` of graphs of order `n`, with at most `b` normals. -/
def ref (n b : ℕ) (L : List ℕ) (C : List (List ℕ)) (a m : ℕ) : Bool :=
  all m fun i => refC (n + 1) b (cands n (nth L (Nat.add a i))) (nthL C (Nat.add a i))

end SwitchOffCap
