import NineRequired.SignCheck
import EightMargin.SignTables

/-!
# The sign test of 027d as a search in natural numbers: definitions

As `NineRequired.SignCheck` (027c), but the planes of the pairs may be tilted, so condition 3 is dropped and two pairs have
8 matrices with a contact and 7 without.  The matrices between a pair and a full triple (`L23`) and between two full
triples (`T33`) and the search `srch` are those of `NineRequired`.

Matrices between two pairs, `e = s + 2 t` being a place:
`0 … 3`: zero at `e`, the others plus; `4 … 7`: minus at `e - 4`, the others plus; `8`: all plus;
`9 … 12`: zero at `e - 9`, minus in the opposite corner; `13`, `14`: minus in both places of a diagonal.
-/

open NineRequired (ent TZm row33 col33 srch)

namespace EightMargin

/-- The sign at `(s, t)`. -/
def dig (m s t : Nat) : Nat := (DG >>> (8 * m + 2 * (s + 2 * t))) % 4

/-- The places of the zeros in row `s`, as a set of two bits. -/
def zp (m s : Nat) : Nat := cond (Nat.beq (dig m s 0) 0) 1 (cond (Nat.beq (dig m s 1) 0) 2 0)

/-- The rays (bit `2 j + t`) at a right angle to the ray `(i, s)`, among the first `n` pairs. -/
def nbr (arr : List (List Nat)) (i s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => nbr arr i s j + 2 ^ (2 * j) * cond (Nat.beq j i) (2 - s) (zp (ent arr i j) s)

/-- All these sets for `b` pairs. -/
def nbs (arr : List (List Nat)) (b : Nat) : List Nat := (List.range (2 * b)).map fun r => nbr arr (r / 2) (r % 2) b

def msk (N : List Nat) (i s : Nat) : Nat := N.getD (2 * i + s) 0

/-- No two rays of the pairs have two common neighbours. -/
def quadFree : List Nat → Bool
  | [] => true
  | m :: ms => (ms.all fun m' => Nat.beq (Nat.land (Nat.land m m') (Nat.land m m' - 1)) 0) && quadFree ms

/-! A matrix between a pair and a full triple is a number below 24, its place in `NineRequired.L23`. -/

/-- Row and column of the zero. -/
def sl (x : Nat) : Nat := (SLT >>> x) % 2
def co (x : Nat) : Nat := (COT >>> (2 * x)) % 4

/-- The matrices for the next pair that fit `x`, a set of 24 bits. -/
def tq (m x : Nat) : Nat := (TQ >>> (24 * (24 * m + x))) % 2 ^ 24
/-- All matrices except those with the zero in row `s` and column `c`. -/
def nsc (s c : Nat) : Nat := (NSC >>> (24 * (2 * c + s))) % 2 ^ 24
/-- The matrices with the zero in a column up to `c`. -/
def cmx (c : Nat) : Nat := (CMX >>> (24 * c)) % 2 ^ 24

/-- A common neighbour of the zero rows of `x` (pair with neighbours `r`) and of row `s` (neighbours `r'`) excludes the same column. -/
def exq (r r' s x m : Nat) : Nat := cond (Nat.beq (Nat.land r r') 0) m (Nat.land m (nsc s (co x)))

/-- The matrices for pair `i` that fit the list `xs` of those for the pairs `j, j + 1, …`; `t` is the last column used, plus 1. -/
def cmask (arr : List (List Nat)) (N : List Nat) (i : Nat) : Nat → Nat → List Nat → Nat
  | _, t, [] => cmx t
  | j, t, x :: xs => exq (msk N j (sl x)) (msk N i 0) 0 x (exq (msk N j (sl x)) (msk N i 1) 1 x
      (Nat.land (tq (ent arr j i) x) (cmask arr N i (j + 1) (cond (Nat.ble t (co x)) (co x + 1) t) xs)))

/-- The members of a set; at most `n`. -/
def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m => cond (Nat.beq m 0) [] (Nat.log2 m :: bits n (Nat.xor m (2 ^ Nat.log2 m)))

/-- A profile as one number: five bits for each pair. -/
def pk : List Nat → Nat
  | [] => 0
  | x :: xs => x + 32 * pk xs
/-- Its member for the pair `i`. -/
def dw (w i : Nat) : Nat := (w >>> (5 * i)) % 32

/-- All profiles (each a list with one member, for `NineRequired.srch`): `n` more matrices are to be chosen, `xs` are chosen. -/
def profs (arr : List (List Nat)) (N : List Nat) : Nat → Nat → List Nat → List (List Nat)
  | 0, _, xs => [[pk xs]]
  | n + 1, i, xs => (bits 24 (cmask arr N i 0 0 xs)).flatMap fun y => profs arr N n (i + 1) (xs ++ [y])

/-- The matrices between two full triples that fit the matrices `x`, `y` of one pair. -/
def txm (x y : Nat) : Nat := (TXt.get x >>> (128 * y)) % 2 ^ 128
/-- `NineRequired.TRm`. -/
def trm (a c : Nat) : Nat := (TRt.get a >>> (128 * c)) % 2 ^ 128

/-- Intersection; the second set is not computed if the first is empty. -/
def cap (m m' : Nat) : Nat := cond (Nat.beq m 0) 0 (Nat.land m m')

/-- The matrices between two full triples that fit all rays of the pairs. -/
def optA (b w u : Nat) : Nat := cap (cap (cap (txm (dw w 0) (dw u 0)) (txm (dw w 2) (dw u 2))) (txm (dw w 1) (dw u 1)))
  (cond (Nat.beq b 3) (2 ^ 128 - 1) (txm (dw w 3) (dw u 3)))

/-- The places of the zeros in a profile, as a set of bits. -/
def places (u : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => places u j + 2 ^ (2 * j + sl (dw u j))

/-- A contact between two pairs excludes a zero. -/
def optB1 (r c u : Nat) : Nat → Nat → Nat
  | 0, m => m
  | j + 1, m => optB1 r c u j (cond (Nat.testBit r (2 * j + sl (dw u j))) (Nat.land m (TZm c (co (dw u j)))) m)

def optB (N : List Nat) (b w u : Nat) : Nat → Nat → Nat
  | 0, m => m
  | i + 1, m => optB N b w u i (cond (Nat.beq (Nat.land (msk N i (sl (dw w i))) (places u b)) 0) m
      (optB1 (msk N i (sl (dw w i))) (co (dw w i)) u b m))

/-- No two pairs have the same two orthogonal rays in the two full triples. -/
def noQuad (b w u : Nat) : Bool :=
  (List.range b).all fun i => (List.range i).all fun j =>
    !(Nat.beq (sl (dw w i)) (sl (dw u i)) && Nat.beq (sl (dw w j)) (sl (dw u j)) &&
      Nat.beq (co (dw w i)) (co (dw w j)) && Nat.beq (co (dw u i)) (co (dw u j)))

def optC (N : List Nat) (b w u m : Nat) : Nat := cond (Nat.beq m 0) 0 (cond (noQuad b w u) (optB N b w u b m) 0)

/-- The set of possible matrices between two full triples with the profiles `p`, `q`. -/
def opt (N : List Nat) (b : Nat) (p q : List Nat) : Nat := optC N b (p.headD 0) (q.headD 0) (optA b (p.headD 0) (q.headD 0))

/-- Three full triples: the three matrices fit together (`NineRequired.tri3`). -/
def tri3 (k₁₂ k₁₃ k₂₃ : Nat) : Bool :=
  ((List.range 3).all fun s => Nat.testBit (trm (row33 k₁₂ s) (row33 k₁₃ s)) k₂₃) &&
    (List.range 3).all fun s => Nat.testBit (trm (col33 k₁₂ s) (row33 k₂₃ s)) k₁₃

/-- No `f` full triples fit the matrices `arr` between `b` pairs. -/
def refute (b f : Nat) (arr : List (List Nat)) : Bool :=
  !quadFree (nbs arr b) || srch (opt (nbs arr b) b) tri3 f [] (profs arr (nbs arr b) b 0 [])

/-- The other side of a matrix between pairs. -/
def swp (m : Nat) : Nat := cond (Nat.beq m 1) 2 (cond (Nat.beq m 2) 1 (cond (Nat.beq m 5) 6 (cond (Nat.beq m 6) 5
  (cond (Nat.beq m 10) 11 (cond (Nat.beq m 11) 10 m)))))

def arr3 (a b c : Nat) : List (List Nat) := [[0, a, b], [swp a, 0, c], [swp b, swp c, 0]]
def arr4 (a b c d e f : Nat) : List (List Nat) :=
  [[0, a, b, c], [swp a, 0, d, e], [swp b, swp d, 0, f], [swp c, swp e, swp f, 0]]

/-- Contact; contact with the zero in place 0, in row 0, in column 0; no contact. -/
def con : List Nat := [0, 1, 2, 3, 9, 10, 11, 12]
def con00 : List Nat := [0, 9]
def con0 : List Nat := [0, 2, 9, 11]
def con1 : List Nat := [0, 1, 9, 10]
def non : List Nat := [4, 5, 6, 7, 8, 13, 14]

def rowA (a : Nat) : Bool := con1.all fun b => con.all fun c => refute 3 4 (arr3 a b c)
def rowB (a : Nat) : Bool := con00.all fun b => con0.all fun c => refute 3 5 (arr3 a b c)
/-- Four pairs: the first contact of 0, 1 is with 2; that of 2, 3 with 0. -/
def row4 (n : Nat) (L : List Nat) (a b c d : Nat) : Bool := con.all fun e => L.all fun f => refute 4 n (arr4 a b c d e f)
/-- The same when all four contacts of 0, 1 with 2, 3 are of the kind `0 … 3`. -/
def row4p (n : Nat) (L : List Nat) (a c d : Nat) : Bool :=
  [0, 1, 2, 3].all fun e => L.all fun f => refute 4 n (arr4 a 0 c d e f)

end EightMargin
