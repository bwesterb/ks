import SixResidual.Statement
import TwelveInterior.Sound

/-!
# The finite check of section 4 as a propositional problem: definitions

At most fifteen interior rays `p 0, …, p 14` (each a pair `(s, t)`: the ray of `(1, s, t)`), with known octants.
Four kinds of statements about them get numbers below `N`; clauses of these statements are lists of literals
(`v`: statement `v` holds, `v + N`: it does not).  `Desc` names clauses that hold in every `World`; `Sound.lean` proves
them.  From `TwelveInterior`: `lg i` (`lᵢ`), `val i` (`vᵢ`), `oct`, `pos` (`σᵢ`), `Perp`, `oc`, `cyc`, `Lit`, `maskOf`.

A signed ray is a number `X < 30`: `X = 2 x` stands for `lᵢ(x)`, `X = 2 x + 1` for `-lᵢ(x)`.
-/

namespace SixSearch
open TwelveInterior

/-- The number of statements. -/
def N : ℕ := 3825

/-- `lᵢ` of a signed ray. -/
noncomputable def slg (p : ℕ → ℝ × ℝ) (i X : ℕ) : ℝ := if X % 2 = 0 then lg i (p (X / 2)) else -lg i (p (X / 2))

/-- **What the number `v` says**: a comparison of two signed log ratios; `vᵢ(x) = vᵢ(y)`; `x ⟂ y`; `x = y`. -/
def Hold (p : ℕ → ℝ × ℝ) (v : ℕ) : Prop :=
  if v < 2700 then slg p (v / 900 + 1) (v % 900 / 30) ≤ slg p (v / 900 + 1) (v % 900 % 30)
  else if v < 3375 then Eqv p ((v - 2700) / 225 + 1) ((v - 2700) % 225 / 15) ((v - 2700) % 225 % 15)
  else if v < 3600 then Perp p ((v - 3375) / 15) ((v - 3375) % 15)
  else p ((v - 3600) / 15) = p ((v - 3600) % 15)

def flip (X : ℕ) : ℕ := Nat.xor X 1

/-- `lᵢ(X) ≤ lᵢ(Y)`; the same as `lᵢ(-Y) ≤ lᵢ(-X)`, and both get the same number. -/
def aL (i X Y : ℕ) : ℕ :=
  let u := Nat.add (Nat.mul 30 X) Y
  let w := Nat.add (Nat.mul 30 (flip Y)) (flip X)
  Nat.add (Nat.mul 900 (Nat.sub i 1)) (bif Nat.ble u w then u else w)
def srt (x y : ℕ) : ℕ := bif Nat.ble x y then Nat.add (Nat.mul 15 x) y else Nat.add (Nat.mul 15 y) x
def aQ (i x y : ℕ) : ℕ := Nat.add (Nat.add 2700 (Nat.mul 225 (Nat.sub i 1))) (srt x y)
def aP (x y : ℕ) : ℕ := Nat.add 3375 (srt x y)
def aE (x y : ℕ) : ℕ := Nat.add 3600 (srt x y)
/-- The negation. -/
def neg (v : ℕ) : ℕ := Nat.add v 3825

def beqB (a b : Bool) : Bool := bif a then b else !b
/-- Same sign `σᵢ`. -/
def sy (C i x y : ℕ) : Bool := beqB (TwelveInterior.pos (oc C x) i) (TwelveInterior.pos (oc C y) i)
/-- The signed ray whose `lᵢ` equals `lᵢ(x)` if `vᵢ(x) = vᵢ(y)`. -/
def par (C i x y : ℕ) : ℕ := bif sy C i x y then Nat.mul 2 y else Nat.add (Nat.mul 2 y) 1
/-- "`x = y`", left out if the octants differ. -/
def optE (C x y : ℕ) : List ℕ := bif Nat.beq (oc C x) (oc C y) then [aE x y] else []

/-! ### The rows: a choice of one ray in every base -/

/-- What can prevent that `x` and `y` are both chosen, for the axis `a`. -/
def blk (C a x y : ℕ) : List ℕ :=
  (bif ne' (oc C x) (oc C y) then [aP x y] else []) ++
    (bif ne' 1 a && !sy C 1 x y then [aQ 1 x y] else []) ++ (bif ne' 2 a && !sy C 2 x y then [aQ 2 x y] else []) ++
    (bif ne' 3 a && !sy C 3 x y then [aQ 3 x y] else [])

def app : List ℕ → List ℕ → List ℕ
  | [], m => m
  | a :: l, m => a :: app l m
def blks (C a x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => app (blk C a x y) (blks C a x ys)
def rowPairs (C a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => app (blks C a x xs) (rowPairs C a xs)
/-- What can prevent that `x` is chosen together with the plane ray of the side base (rays 12 and 13). -/
def blkH (C : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => app (bif sy C 1 x 12 then [aQ 1 x 12] else []) (blkH C xs)
/-- **The row** of the axis `a` and the chosen interior rays `xs`; `h`: the plane ray of the side base is chosen too. -/
def rowLits (C a : ℕ) (xs : List ℕ) (h : Bool) : List ℕ := app (rowPairs C a xs) (bif h then blkH C xs else [])

/-! ### Patterns and worlds -/

/-- The data of a pattern: the octants (two bits each), the number of rays, a side base (rays 12, 13) or not. -/
structure Pat where
  C : ℕ
  n : ℕ
  sd : Bool

/-- Different rays of one base: rays `3 k, 3 k + 1, 3 k + 2` form base number `k`. -/
def Pat.un (P : Pat) (x y : ℕ) : Bool := ne' x y && Nat.beq (Nat.div x 3) (Nat.div y 3) && Nat.blt x P.n && Nat.blt y P.n

/-- One ray of each base number `k, …, m - 1`. -/
def chk (n m : ℕ) : List ℕ → ℕ → Bool
  | [], k => Nat.beq k m
  | x :: xs, k => Nat.beq (Nat.div x 3) k && Nat.blt x n && chk n m xs (Nat.succ k)

/-- The rows that are allowed. -/
def Pat.ok (P : Pat) (a : ℕ) (xs : List ℕ) (h : Bool) : Bool :=
  is3 a && (bif h then P.sd && ne' a 1 && chk P.n 4 xs 0 else chk P.n 5 xs 0)

/-- **Rays for which every choice is prevented.** -/
structure World (P : Pat) (p : ℕ → ℝ × ℝ) : Prop where
  ne : ∀ k, Nz (p k)
  oct : ∀ k, oct (p k) = oc P.C k
  unit : ∀ x y, P.un x y = true → Perp p x y
  side : P.sd = true → Eqv p 1 12 13
  row : ∀ a xs h, P.ok a xs h = true → ∃ l ∈ rowLits P.C a xs h, Lit N (Hold p) l

/-! ### Clauses -/

/-- The number of the exceptional coordinate of two rays. -/
def dl (C x y : ℕ) : ℕ := lab C x y

/-- For two orthogonal rays with the exceptional coordinate `d` the sums `± (lᵢ(x) + lᵢ(y))` with sign `+` for `i = d`
and `-` otherwise compare in the same way for `i = 1, 2, 3`.  The signed ray for `x`: -/
def sr (d i x : ℕ) : ℕ := bif Nat.beq i d then Nat.mul 2 x else Nat.add (Nat.mul 2 x) 1

inductive Desc
  | tot (i X Y : ℕ) | tr (i X Y Z : ℕ) | sum (i X Y : ℕ) | sum0 (i X Y : ℕ)
  | g1a (x y : ℕ) | g1b (x y : ℕ) | unit (x y : ℕ) | side
  | q1 (i x y : ℕ) | q2 (i x y : ℕ) | q3 (i x y : ℕ)
  | e1 (i x y : ℕ) | e2 (x y : ℕ) | esub (x y z : ℕ) | g4 (i x y z : ℕ) | g2 (x y u w : ℕ)
  | mono (x y z w i m : ℕ) (s : Bool) (h : ℕ)
  | row (a : ℕ) (xs : List ℕ) (h : Bool)

def lt15 (x : ℕ) : Bool := Nat.blt x 15
def lt30 (x : ℕ) : Bool := Nat.blt x 30

/-- The conditions under which the clause is meant. -/
def Desc.good (P : Pat) : Desc → Bool
  | .tot i X Y => is3 i && lt30 X && lt30 Y
  | .tr i X Y Z => is3 i && lt30 X && lt30 Y && lt30 Z
  | .sum i X Y => is3 i && lt30 X && lt30 Y
  | .sum0 i X Y => is3 i && lt30 X && lt30 Y
  | .g1a x y | .g1b x y => lt15 x && lt15 y && ne' (oc P.C x) (oc P.C y)
  | .unit x y => P.un x y && lt15 x && lt15 y
  | .side => P.sd
  | .q1 i x y | .q2 i x y | .q3 i x y => is3 i && lt15 x && lt15 y
  | .e1 i x y => is3 i && lt15 x && lt15 y
  | .e2 x y => lt15 x && lt15 y && Nat.beq (oc P.C x) (oc P.C y)
  | .esub x y z => lt15 x && lt15 y && lt15 z
  | .g4 i x y z => is3 i && lt15 x && lt15 y && lt15 z && sy P.C i x y
  | .g2 x y u w => lt15 x && lt15 y && lt15 u && lt15 w
  | .mono x y z w i m _ _ => lt15 x && lt15 y && lt15 z && lt15 w && is3 i && is3 m && ne' (oc P.C x) (oc P.C y) &&
      ne' (oc P.C z) (oc P.C w) && Nat.beq (dl P.C x y) (dl P.C z w)
  | .row a xs h => P.ok a xs h

/-- **The clause.** -/
def Desc.lits (C : ℕ) : Desc → List ℕ
  | .tot i X Y => [aL i X Y, aL i Y X]
  | .tr i X Y Z => [neg (aL i X Y), neg (aL i Y Z), aL i X Z]
  | .sum i X Y => [neg (aL i X Y), neg (aL (cyc i) X Y), aL (cyc (cyc i)) Y X]
  | .sum0 i X Y => [neg (aL 1 X Y), neg (aL 2 X Y), neg (aL 3 X Y), aL i Y X]
  | .g1a x y => [neg (aP x y), neg (aL (cyc (dl C x y)) (Nat.add (Nat.mul 2 y) 1) (Nat.mul 2 x))]
  | .g1b x y => [neg (aP x y), neg (aL (cyc (cyc (dl C x y))) (Nat.mul 2 x) (Nat.add (Nat.mul 2 y) 1))]
  | .unit x y => [aP x y]
  | .side => [aQ 1 12 13]
  | .q1 i x y => [neg (aQ i x y), aL i (Nat.mul 2 x) (par C i x y)]
  | .q2 i x y => [neg (aQ i x y), aL i (par C i x y) (Nat.mul 2 x)]
  | .q3 i x y => [aQ i x y, neg (aL i (Nat.mul 2 x) (par C i x y)), neg (aL i (par C i x y) (Nat.mul 2 x))]
  | .e1 i x y => [neg (aE x y), aQ i x y]
  | .e2 x y => [aE x y, neg (aQ 1 x y), neg (aQ 2 x y)]
  | .esub x y z => [neg (aE x y), neg (aP x z), aP y z]
  | .g4 i x y z => neg (aQ i x y) :: neg (aP x z) :: neg (aP y z) :: optE C x y
  | .g2 x y u w => neg (aP x u) :: neg (aP x w) :: neg (aP y u) :: neg (aP y w) :: app (optE C x y) (optE C u w)
  | .mono x y z w i m s h =>
    let d := dl C x y
    let z' := bif s then w else z
    let w' := bif s then z else w
    [neg (aP x y), neg (aP z w), neg (aL i (sr d i x) (sr d i z)), neg (aL i (sr d i y) (sr d i w)),
      neg (aL m (sr d m z') (sr d m x)), neg (aL m (sr d m w') (sr d m y)),
      bif Nat.beq h 0 then aL i (sr d i z) (sr d i x) else bif Nat.beq h 1 then aL i (sr d i w) (sr d i y) else
        bif Nat.beq h 2 then aL m (sr d m x) (sr d m z') else aL m (sr d m y) (sr d m w')]
  | .row a xs h => rowLits C a xs h

end SixSearch
