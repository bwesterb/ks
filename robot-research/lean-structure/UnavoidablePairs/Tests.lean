import UnavoidablePairs.Checker

/-!
# The tests at the ends of the case trees (definitions; their meaning is proved in `Goals.lean`)

`ex` is a set (number) of vertices whose supports are never selected; 0 if nothing is assumed.
-/

namespace UnavoidablePairs

open EightOutsiders (tb force)

def nine : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

def pw (i : ℕ) : ℕ := Nat.shiftLeft 1 i

/-- The members of `S` outside `ex`. -/
def els (ex S : ℕ) : List ℕ := nine.filter fun i => tb S i && !tb ex i

/-- Some safe set has at most `r` members outside `ex`. -/
def small (ex r : ℕ) (SL : List ℕ) : Bool := SL.any fun S => Nat.ble (els ex S).length r

/-- `i` and its partner. -/
def part (vs : List ℕ) (M i : ℕ) : List ℕ := i :: vs.filter (bit M i)

/-- The supports of `i` and `j` are different if both exist: some pair is joined and not matched, or has a common neighbour. -/
def conf (vs : List ℕ) (A M i j : ℕ) : Bool :=
  (part vs M i).any fun a => (part vs M j).any fun b => !a.beq b && ((bit A a b && !bit M a b) || meet (row A a) (row A b))

/-- Table of `conf` for the listed pairs. -/
def table (cf : ℕ → ℕ → Bool) : List (ℕ × ℕ) → ℕ → ℕ
  | [], t => t
  | p :: l, t => bif cf p.1 p.2 then force (Nat.lor t (pw (Nat.add (Nat.mul 16 p.1) p.2))) fun t' => table cf l t' else table cf l t

def confT (vs : List ℕ) (A M : ℕ) : ℕ := table (conf vs A M) (vs.flatMap fun i => (vs.filter fun j => !i.beq j).map fun j => (i, j)) 0

/-- `k n`, but the kernel first evaluates `n`. -/
def forceB (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- The safe sets with two members outside `ex`. -/
def pairs (ex : ℕ) (SL : List ℕ) : List (ℕ × ℕ) :=
  SL.filterMap fun S => match els ex S with
    | [i, j] => some (i, j)
    | _ => none

/-- Adds the pairs of a list to a table. -/
def addP : List (ℕ × ℕ) → ℕ → ℕ
  | [], C => C
  | p :: l, C => force (add C p.1 p.2) fun C' => addP l C'

def dif (d : ℕ → ℕ → Bool) (p q : ℕ × ℕ) : Bool := (d p.1 q.1 || d p.2 q.2) && (d p.1 q.2 || d p.2 q.1)

/-- `n` members of the list that are pairwise related by `r`, and related to those of `acc`. -/
def pick {α : Type} (r : α → α → Bool) : ℕ → List α → List α → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | n + 1, p :: l, acc => (acc.all (r p) && pick r n l (p :: acc)) || pick r (n + 1) l acc

/-- Two disjoint pairs; the second form uses that the supports of `p.2`, `q.2` and `q'.2` cannot all be equal. -/
def disj (d : ℕ → ℕ → Bool) (Ps : List (ℕ × ℕ)) : Bool :=
  (Ps.any fun p => Ps.any fun q => d p.1 q.1 && d p.1 q.2 && d p.2 q.1 && d p.2 q.2) ||
    let Qs := Ps ++ Ps.map Prod.swap
    Qs.any fun p => Qs.any fun q => d p.1 q.1 && d p.1 q.2 && d p.2 q.1 &&
      Qs.any fun q' => q'.1.beq q.1 && d p.1 q'.2 && d q.2 q'.2

def enough (d : ℕ → ℕ → Bool) (n : ℕ) (Ps : List (ℕ × ℕ)) : Bool := pick (dif d) n Ps []

def full (vs : List ℕ) (A N : ℕ) : Bool := vs.all fun i => vs.all fun j => i.beq j || bit A i j || bit N i j

/-- The exceptional shape: triangles `0 1 2`, `0 3 4`, `5 6 7` and the matched edges `1 5` and `3 6`. -/
def shapeA : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (5, 6), (5, 7), (6, 7), (1, 5), (3, 6)]

/-- The possible names of its vertices. -/
def names : List (List ℕ) :=
  [[1, 2], [2, 1]].flatMap fun p => [[3, 4], [4, 3]].flatMap fun q =>
    [[5, 6, 7], [5, 7, 6], [6, 5, 7], [6, 7, 5], [7, 5, 6], [7, 6, 5]].map fun s => 0 :: (p ++ q ++ s)

def inShape (i j : ℕ) : Bool := shapeA.any fun p => (p.1.beq i && p.2.beq j) || (p.1.beq j && p.2.beq i)

def shape (vs : List ℕ) (A M : ℕ) : Bool :=
  names.any fun s => bit M (s.getD 1 0) (s.getD 5 0) && bit M (s.getD 3 0) (s.getD 6 0) &&
    vs.all fun i => vs.all fun j => (bit A (s.getD i 0) (s.getD j 0)).xor (!inShape i j)

/-! ### Placing the vertices one after another -/

/-- One round of cross products; `w` = vertices without support, `K` = placed vertices. -/
def grow (A w : ℕ) : List ℕ → ℕ → ℕ
  | [], K => K
  | i :: l, K => grow A w l (bif meet (row A i) K && (!tb w i || meet (Nat.land (row A i) K) (Nat.pred (Nat.land (row A i) K))) then Nat.lor K (pw i) else K)

def close (vs : List ℕ) (A w : ℕ) : ℕ → ℕ → ℕ
  | 0, K => K
  | n + 1, K => close vs A w n (grow A w vs K)

/-- `a` is not placed and has a label: its support or a placed neighbour. -/
def ready (A w K a : ℕ) : Bool := !tb K a && (!tb w a || meet (row A a) K)

/-- `n` triangle steps are enough. -/
def steps (vs : List ℕ) (A w : ℕ) : ℕ → ℕ → Bool
  | 0, K => vs.all (tb K)
  | n + 1, K => vs.all (tb K) || vs.any fun a => ready A w K a && vs.any fun b => bit A a b && ready A w K b &&
      vs.any fun c => bit A a c && bit A b c && ready A w K c && steps vs A w n (close vs A w 4 (Nat.lor K (Nat.lor (pw a) (Nat.lor (pw b) (pw c)))))

/-! ### At most eight vertices, one omission -/

/-- `C` is the table `confT`; the members of a pair have different supports too. -/
def withD (C ex : ℕ) (SL : List ℕ) (k : (ℕ → ℕ → Bool) → Bool) : Bool := forceB (addP (pairs ex SL) C) fun C' => k (bit C')

def base (h : ℕ) (vs : List ℕ) (A M C : ℕ) (SL : List ℕ) : Bool :=
  match h with
  | 6 => withD C 0 SL fun d => enough d 8 (pairs 0 SL) && disj d (pairs 0 SL)
  | 7 => withD C 0 SL fun d => enough d 4 (pairs 0 SL) && disj d (pairs 0 SL)
  | _ => (withD C 0 SL fun d => enough d 2 (pairs 0 SL)) || (Nat.ble 1 (pairs 0 SL).length && shape vs A M)

/-- The support of a matched edge is never selected: impossible, or eight vertices, five pairs, two of them disjoint. -/
def strong (h C ex : ℕ) (SL : List ℕ) : Bool :=
  small ex 1 SL || (h.beq 8 && withD C ex SL fun d => enough d 5 (pairs ex SL) && disj d (pairs ex SL))

/-- `f (2^i + 2^j)` for all matched edges. -/
def allM (vs : List ℕ) (M : ℕ) (f : ℕ → Bool) : Bool := vs.all fun i => vs.all fun j => !bit M i j || Nat.ble j i || f (Nat.lor (pw i) (pw j))

/-- `v` may have no support. -/
def free (vs : List ℕ) (A M v : ℕ) : Bool := (vs.all fun j => !bit M v j) && Nat.ble 3 (vs.filter (bit A v)).length

def goal (h : ℕ) (vs : List ℕ) (A N M : ℕ) (SL : List ℕ) : Bool :=
  small 0 1 SL || (full vs A N && (forceB (confT vs A M) fun C => base h vs A M C SL && allM vs M fun ex => strong h C ex SL) &&
    allM vs M (fun ex => allM vs M fun ex' => ex.beq ex' || small (Nat.lor ex ex') 1 SL) &&
    (vs.all fun v => !free vs A M v || small (pw v) 1 SL ||
      (h.beq 8 && steps vs A (pw v) 2 0 && vs.all fun u => Nat.ble v u || !free vs A M u || small (Nat.lor (pw u) (pw v)) 1 SL)) &&
    steps vs A 0 (bif h.beq 7 then 1 else 2) 0)

/-! ### Nine vertices, two omissions -/

def tris (vs : List ℕ) (A : ℕ) : List (ℕ × ℕ × ℕ) :=
  vs.flatMap fun i => vs.flatMap fun j => bif Nat.ble j i || !bit A i j then [] else
    vs.filterMap fun k => bif Nat.ble k j || !bit A i k || !bit A j k then none else some (i, j, k)

/-- Some safe set of the list has members with the supports of `i` and `j`; `C` is the table `confT`. -/
def D9 (vs : List ℕ) (M C : ℕ) (SL : List ℕ) (i j : ℕ) : Bool :=
  bit C i j || (part vs M i).any fun a => (part vs M j).any fun b => !a.beq b && SL.any fun S => tb S a && tb S b

def goal9 (vs : List ℕ) (A N M : ℕ) (SL : List ℕ) : Bool :=
  small 0 2 SL || (full vs A N && (SL.all fun S => Nat.ble (els 0 S).length 3) && Nat.ble 3 (tris vs A).length && Nat.ble (tris vs A).length 4 &&
    (vs.all fun i => (part vs M i).any fun a => SL.any fun S => tb S a) &&
    (vs.all fun i => vs.all fun j => !bit M i j || (part vs M i).any fun a => (tris vs A).any fun t => t.1.beq a || t.2.1.beq a || t.2.2.beq a) &&
    forceB (confT vs A M) fun C => pick (D9 vs M C SL) 6 vs [] &&
      (Nat.ble 4 (tris vs A).length || vs.all fun i => vs.all fun j => Nat.ble j i || bit M i j || D9 vs M C SL i j))

end UnavoidablePairs
