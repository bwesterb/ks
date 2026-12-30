import FiveStarts.Main

namespace FourStarts

/-! ### The test: graphs as binary numbers -/

/-- Row `i`: bits `16 i, …, 16 i + 15`. -/
def rw' (B i : ℕ) : ℕ := (B >>> (16 * i)) % 65536
/-- All places `16 i + j`, `i, j < k`. -/
def plc (k : ℕ) : List ℕ := (List.range k).flatMap fun i => (List.range k).map fun j => 16 * i + j
/-- The places of the ones of `B`. -/
def el (k B : ℕ) : List ℕ := (plc k).filter B.testBit
def dgr (k B i : ℕ) : ℕ := (List.range k).countP (rw' B i).testBit
/-- No common neighbour with the members of `l`. -/
def cmp (B x : ℕ) (l : List ℕ) : Bool := l.all fun y => (rw' B x &&& rw' B y) == 0
def cmpAll (B : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => cmp B x l && cmpAll B l
/-- All ways to add `r` members of `o` to `l`, no two with a common neighbour. -/
def ext (B : ℕ) : List ℕ → ℕ → List ℕ → List (List ℕ)
  | _, 0, l => [l]
  | [], _ + 1, _ => []
  | x :: o, r + 1, l => (if cmp B x l then ext B o r (x :: l) else []) ++ ext B o (r + 1) l
/-- The sets of `c` old vertices to which a new vertex of least degree `c` can be joined. -/
def kidc (k e B c : ℕ) : List (List ℕ) :=
  if 2 * e ≤ B >>> 240 + 2 * c ∧ c * (k + 1) ≤ B >>> 240 + 2 * c ∧ (List.range k).all (fun i => c ≤ dgr k B i + 1) then
    let l := (List.range k).filter fun i => dgr k B i + 1 == c
    if cmpAll B l && Nat.ble l.length c then ext B ((List.range k).filter fun i => Nat.ble c (dgr k B i)) (c - l.length) l else []
  else []
def kids (k e B : ℕ) : List (List ℕ) := (List.range (k + 1)).flatMap (kidc k e B)
def nib (q i : ℕ) : ℕ := (q >>> (4 * i)) % 16
/-- `B'` is `B` with the new vertex `k` joined to `l`, names changed by `q` (inverse `q'`). -/
def fit (k B : ℕ) (E l : List ℕ) (B' q q' : ℕ) : Bool :=
  (List.range (k + 1)).all (fun i => Nat.blt (nib q i) (k + 1) && nib q' (nib q i) == i) &&
  (E.all fun x => B'.testBit (16 * nib q (x / 16) + nib q (x % 16))) &&
  (l.all fun j => B'.testBit (16 * nib q k + nib q j) && B'.testBit (16 * nib q j + nib q k)) &&
  (B' >>> 240 == B >>> 240 + 2 * l.length)
/-- Graph number `i` of a list, 32 graphs of 256 bits in one number. -/
def gr (N : List ℕ) (i : ℕ) : ℕ := (N.getD (i / 32) 0 >>> (256 * (i % 32))) % 2 ^ 256
/-- A certificate: 12 bits number of the graph, 60 bits `q`, 60 bits `q'`. -/
def fits (k B : ℕ) (E : List ℕ) (m : ℕ) (N : List ℕ) : List (List ℕ) → ℕ → Bool
  | [], _ => true
  | l :: ls, z => Nat.blt (z % 4096) m &&
      fit k B E l (gr N (z % 4096)) ((z >>> 12) % 2 ^ 60) ((z >>> 72) % 2 ^ 60) && fits k B E m N ls (z >>> 132)
def chk (k e : ℕ) (N : List ℕ) (m' : ℕ) (N' : List ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, z :: Z => fits k (gr N i) (el k (gr N i)) m' N' (kids k e (gr N i)) z && chk k e N m' N' (i + 1) Z
/-- The number of ones is right, and there are no others. -/
def tot (k B : ℕ) : Bool := (el k B).length == B >>> 240 && (List.range k).all fun j => Nat.blt (rw' B j) (2 ^ k)
/-- This for the graphs `i, …, i + n - 1`. -/
def tots (k : ℕ) (N : List ℕ) (i n : ℕ) : Bool := (List.range n).all fun j => tot k (gr N (i + j))

end FourStarts
