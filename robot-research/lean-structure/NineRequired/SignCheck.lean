import NineRequired.SignTables

/-!
# The sign test of 027c as a search in natural numbers: definitions

Signs are digits: 0 for zero, 1 for plus, 2 for minus.  A row of three signs is a number below 27 (base 3).

* `ent arr i j`: the matrix between the pairs `i` and `j`: `0 … 3` a contact with the zero at `(s, t)`, `s + 2 t`, all others plus;
  `4 … 7` no contact, with a minus at `(s, t)`; `8` no contact, all plus.
* a *profile* is the list of matrices between the pairs and one full triple (members of `L23`);
* a matrix between two full triples is a number below 126 (`T33`).
-/

namespace NineRequired

def mulD (a b : Nat) : Nat := (a * b) % 3

/-- The signs that occur among the three products of the entries of two rows (bit 0: a plus, bit 1: a minus). -/
def orD (a c : Nat) : Nat := mulD (a % 3) (c % 3) ||| (mulD (a / 3 % 3) (c / 3 % 3) ||| mulD (a / 9) (c / 9))

/-- Can the sum have the sign `x`? -/
def bal (x o : Nat) : Bool := Nat.beq o 3 || Nat.beq x o

def dgt (r t : Nat) : Nat := r / 3 ^ t % 3

def row33 (k s : Nat) : Nat := (T33 >>> (32 * k + 5 * s)) % 32
def col33 (k t : Nat) : Nat := (T33 >>> (32 * k + 15 + 5 * t)) % 32

def r0 (x : Nat) : Nat := x % 32
def r1 (x : Nat) : Nat := x / 32 % 32
def slot (x : Nat) : Nat := x / 1024 % 2
def colm (x : Nat) : Nat := x / 2048 % 4
def idx (x : Nat) : Nat := x / 8192

/-- The matrices between two full triples that fit a ray with sign rows `a`, `c`. -/
def TRm (a c : Nat) : Nat := (TR >>> (128 * (27 * a + c))) % 2 ^ 128
def TZm (s t : Nat) : Nat := (TZ >>> (128 * (3 * s + t))) % 2 ^ 128
def tpb (m x y : Nat) : Bool := Nat.testBit TP (24 * (24 * m + idx x) + idx y)

/-! ### Pairs -/

def ent (arr : List (List Nat)) (i j : Nat) : Nat := (arr.getD i []).getD j 0

/-- The sign at `(s, t)`. -/
def dig (m s t : Nat) : Nat := cond (Nat.beq m (s + 2 * t)) 0 (cond (Nat.beq m (4 + (s + 2 * t))) 2 1)

/-- The rays `(i, s)` and `(j, t)` of the pairs are orthogonal (in one pair, or by a contact). -/
def adjE (arr : List (List Nat)) (i s j t : Nat) : Bool :=
  cond (Nat.beq i j) (!Nat.beq s t) (Nat.beq (ent arr i j) (s + 2 * t))

/-- Two rays of the pairs have a common orthogonal ray in the pairs. -/
def common (arr : List (List Nat)) (b i s j t : Nat) : Bool :=
  (List.range b).any fun k => (adjE arr i s k 0 && adjE arr j t k 0) || (adjE arr i s k 1 && adjE arr j t k 1)

/-! ### Profiles -/

/-- May `y` be the matrix for pair number `i`, when `xs` are those before? -/
def stepOK (arr : List (List Nat)) (b i : Nat) (xs : List Nat) (y : Nat) : Bool :=
  (Nat.beq (colm y) 0 || xs.any fun x => Nat.ble (colm y) (colm x + 1)) &&
    (List.range i).all fun j => tpb (ent arr j i) (xs.getD j 0) y &&
      (!Nat.beq (colm (xs.getD j 0)) (colm y) || !common arr b j (slot (xs.getD j 0)) i (slot y))

/-- All profiles: `n` more matrices are to be chosen, `xs` are chosen. -/
def profs (arr : List (List Nat)) (b : Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0, _, xs => [xs]
  | n + 1, i, xs => (L23.filter (stepOK arr b i xs)).flatMap fun y => profs arr b n (i + 1) (xs ++ [y])

/-! ### Two full triples -/

def optA : List Nat → List Nat → Nat → Nat
  | p :: ps, q :: qs, m => cond (Nat.beq m 0) 0 (optA ps qs (Nat.land (Nat.land m (TRm (r0 p) (r0 q))) (TRm (r1 p) (r1 q))))
  | _, _, m => m

def optB (arr : List (List Nat)) (b : Nat) (p q : List Nat) : List Nat → Nat → Nat
  | [], m => m
  | e :: es, m => optB arr b p q es
      (cond (adjE arr (e / b) (slot (p.getD (e / b) 0)) (e % b) (slot (q.getD (e % b) 0)))
        (Nat.land m (TZm (colm (p.getD (e / b) 0)) (colm (q.getD (e % b) 0)))) m)

/-- No two pairs have the same two orthogonal rays in the two full triples. -/
def noQuad (b : Nat) (p q : List Nat) : Bool :=
  (List.range b).all fun i => (List.range i).all fun j =>
    !(Nat.beq (slot (p.getD i 0)) (slot (q.getD i 0)) && Nat.beq (slot (p.getD j 0)) (slot (q.getD j 0)) &&
      Nat.beq (colm (p.getD i 0)) (colm (p.getD j 0)) && Nat.beq (colm (q.getD i 0)) (colm (q.getD j 0)))

def optC (arr : List (List Nat)) (b : Nat) (p q : List Nat) (m : Nat) : Nat :=
  cond (Nat.beq m 0) 0 (cond (noQuad b p q) (optB arr b p q (List.range (b * b)) m) 0)

/-- The set of possible matrices between two full triples with the profiles `p`, `q`. -/
def opt (arr : List (List Nat)) (b : Nat) (p q : List Nat) : Nat := optC arr b p q (optA p q (2 ^ 128 - 1))

/-- Three full triples: the three matrices fit together. -/
def tri3 (k₁₂ k₁₃ k₂₃ : Nat) : Bool :=
  ((List.range 3).all fun s => Nat.testBit (TRm (row33 k₁₂ s) (row33 k₁₃ s)) k₂₃) &&
    (List.range 3).all fun s => Nat.testBit (TRm (col33 k₁₂ s) (row33 k₂₃ s)) k₁₃

/-! ### The search -/

section
variable (o : List Nat → List Nat → Nat) (T : Nat → Nat → Nat → Bool)

/-- `f` holds for all members of the set `m`; at most `n` members are looked at. -/
def bitsAll : Nat → Nat → (Nat → Bool) → Bool
  | 0, m, _ => Nat.beq m 0
  | n + 1, m, f => cond (Nat.beq m 0) true (f (Nat.log2 m) && bitsAll n (Nat.xor m (2 ^ Nat.log2 m)) f)

def zipOK (k : Nat) : List Nat → List Nat → Bool
  | a :: as, c :: cs => T a c k && zipOK k as cs
  | _, _ => true

/-- Choose the matrices between the chosen triples (each with its matrices to the ones before) and a new one. -/
def go (w : List Nat) (F : List Nat → Bool) : List (List Nat × List Nat) → List Nat → Bool
  | [], ks => F ks
  | c :: cs, ks => bitsAll 126 (o c.1 w) fun k => !zipOK T k c.2 ks || go w F cs (ks ++ [k])

/-- `f w l` for every member `w` of a list, `l` being the rest of the list from `w` on. -/
def each (f : List Nat → List (List Nat) → Bool) : List (List Nat) → Bool
  | [] => true
  | w :: rest => f w (w :: rest) && each f rest

/-- `true`: there are no `n` more full triples with profiles in the list. -/
def srch : Nat → List (List Nat × List Nat) → List (List Nat) → Bool
  | 0, _, _ => false
  | n + 1, ch, cand => each (fun w l => go o T w (fun ks =>
      srch n (ch ++ [(w, ks)]) (l.filter fun u => !Nat.beq (o w u) 0)) ch []) cand

end

/-- No `f` full triples fit the matrices `arr` between `b` pairs. -/
def refute (b f : Nat) (arr : List (List Nat)) : Bool := srch (opt arr b) tri3 f [] (profs arr b b 0 [])

/-- The other side of a matrix between pairs. -/
def swp (m : Nat) : Nat := cond (Nat.beq m 1) 2 (cond (Nat.beq m 2) 1 (cond (Nat.beq m 5) 6 (cond (Nat.beq m 6) 5 m)))

def arr3 (a b c : Nat) : List (List Nat) := [[0, a, b], [swp a, 0, c], [swp b, swp c, 0]]
def arr4 (a b c d e f : Nat) : List (List Nat) :=
  [[0, a, b, c], [swp a, 0, d, e], [swp b, swp d, 0, f], [swp c, swp e, swp f, 0]]

/-- Contact; contact with the zero in row 0; in column 0; no contact. -/
def con : List Nat := [0, 1, 2, 3]
def con0 : List Nat := [0, 2]
def con1 : List Nat := [0, 1]
def non : List Nat := [4, 5, 6, 7, 8]

def rowA : Bool := con1.all fun b => con.all fun c => refute 3 4 (arr3 0 b c)
def rowB (a : Nat) : Bool := con0.all fun c => refute 3 5 (arr3 a 0 c)
/-- The first contact of 0, 1 is with 2; that of 2, 3 with 0. -/
def rowC (a b d : Nat) : Bool := con.all fun e => con.all fun f => refute 4 3 (arr4 a 0 b d e f)
def rowD (a f b d : Nat) : Bool := con.all fun e => refute 4 4 (arr4 a 0 b d e f)

end NineRequired
