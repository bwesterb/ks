import PentagonCut.Statement
import PentagonCut.Budget

/-!
# The table of 055, section 4: a checker for the kernel

`typeTable : TypeTable`.  The vertices are taken in the order `0, 2, 4, 1, 3`, so that the pair rows are the edges of a cycle: `y j = t (2 j)` is the
squared `|cos|` between the vertices `2 j` and `2 j + 2`, and relation (1) is `y j = (1 - y (j - 1)) (1 - y (j + 1))`.
Of the conditions of the text the checker uses neither the edges in bases nor the count of the bases that meet the pentagon.
Scale `10^7`; an interval is a pair of natural numbers.
-/

namespace PentagonCut
namespace Tab

/-- `f n`; the kernel computes the number `n` first. -/
def fc {α : Type} (n : ℕ) (f : ℕ → α) : α := match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

@[simp] theorem fc_eq {α : Type} (n : ℕ) (f : ℕ → α) : fc n f = f n := by cases n <;> rfl

/-- The scale. -/
def S : ℕ := 10000000

/-- `cap` times the scale, rounded up. -/
def U : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1111112
  | 3 => 2000000
  | 4 => 3113640
  | 5 => 4761000
  | 6 => 7656250
  | 7 => 8824610
  | 8 => 9987504
  | _ => 10000000

/-- A row: on the first side (1), on the second side (2), on neither (0). -/
def hi (ka kb st : ℕ) : ℕ := Nat.min (bif Nat.beq st 1 then S else U ka) (bif Nat.beq st 2 then S else U kb)

/-- Lower bound if the two other rows (statuses `p`, `q`) are missing on a side; `ka`, `kb` the numbers of bases that count. -/
def lo (ka kb p q : ℕ) : ℕ :=
  Nat.max (bif Nat.beq p 1 || Nat.beq q 1 then 0 else S - U ka) (bif Nat.beq p 2 || Nat.beq q 2 then 0 else S - U kb)

/-- The rules for one side (number `v = 1` or `2`) at a vertex that are not inequalities: `l`, `s`, `r` the statuses of the left pair row, the
singleton row and the right pair row; `k` the bases that avoid the vertex, `ml`, `mr` the bases through the two opposite vertices. -/
def side (v k l s r ml mr : ℕ) : Bool :=
  (Nat.beq s v || !((Nat.beq l v && Nat.beq ml 0) || (Nat.beq r v && Nat.beq mr 0))) && (Nat.beq l v || Nat.beq s v || Nat.beq r v || Nat.ble 9 k)

/-- The bounds at a vertex: `lo`, `hi` for the left pair, the singleton and the right pair. -/
structure Box where
  (a A b B c C : ℕ)

/-- Go on with the box at a vertex, or stop (`true`) if the rules are contradictory there. -/
def box (n m : ℕ) (vl v vr : ℕ × ℕ) (l s r : ℕ) (f : Box → Bool) : Bool :=
  fc (n - v.1) fun ka => fc (m - v.2) fun kb =>
  bif side 1 ka l s r vl.1 vr.1 && side 2 kb l s r vl.2 vr.2 then
    fc (hi ka kb l) fun A => fc (hi ka kb s) fun B => fc (hi ka kb r) fun C =>
    bif Nat.beq A 0 || Nat.beq B 0 || Nat.beq C 0 then true else
    fc (lo ka kb s r) fun a => fc (lo (ka + 1) (kb + 1) l r) fun b => fc (lo ka kb l s) fun c => f ⟨a, A, b, B, c, C⟩
  else true

/-- An interval, given by its ends. -/
structure Iv where
  (l u : ℕ)

/-- An interval with computed ends. -/
def mk (l u : ℕ) (f : Iv → Bool) : Bool := fc l fun l => fc u fun u => bif Nat.ble l u then f ⟨l, u⟩ else false

/-- A vertex step: tighten the intervals of the two pairs. -/
def vstep (X : Box) (I J : Iv) (f : Iv → Iv → Bool) : Bool :=
  mk (Nat.max I.l X.a) (Nat.min I.u X.A) fun I => mk (Nat.max J.l X.c) (Nat.min J.u X.C) fun J =>
  mk (Nat.max I.l (S - J.u - X.B)) I.u fun I' => mk (Nat.max J.l (S - I.u - X.B)) J.u fun J' =>
  mk I'.l (Nat.min I'.u (S - J'.l - X.b)) fun K => mk J'.l (Nat.min J'.u (S - I'.l - X.b)) fun L => f K L

/-- Relation (1): tighten the interval of a pair from its two neighbours. -/
def rstep (I J K : Iv) (f : Iv → Bool) : Bool :=
  mk (Nat.max J.l ((S - I.u) * (S - K.u) / S)) (Nat.min J.u ((S - I.l) * (S - K.l) / S + 1)) f

/-- `possible n`: after `n` rounds no interval is empty.  `X j` is the box at the vertex between the pairs `j - 1` and `j`. -/
def possible (X0 X1 X2 X3 X4 : Box) : ℕ → Iv → Iv → Iv → Iv → Iv → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, y0, y1, y2, y3, y4 =>
    vstep X0 y4 y0 fun y4 y0 => vstep X1 y0 y1 fun y0 y1 => vstep X2 y1 y2 fun y1 y2 => vstep X3 y2 y3 fun y2 y3 => vstep X4 y3 y4 fun y3 y4 =>
    rstep y4 y0 y1 fun y0 => rstep y0 y1 y2 fun y1 => rstep y1 y2 y3 fun y2 => rstep y2 y3 y4 fun y3 => rstep y3 y4 y0 fun y4 =>
    possible X0 X1 X2 X3 X4 n y0 y1 y2 y3 y4

/-- The bases through a vertex, on the first and on the second side: lower bounds, with the same zeros.  (More bases through a vertex make all rules
stronger.) -/
def T : List (ℕ × ℕ) := [(0, 1), (1, 0), (1, 1)]

def St : List ℕ := [1, 2, 0]

def full : Iv := ⟨0, S⟩

/-- The conclusion for the side `v` with `n` bases. -/
def good (v n : ℕ) (p s r : List ℕ) : Bool := Nat.ble n 6 && p.all (Nat.beq v) && s.all (fun q => !Nat.beq v q) && r.all (Nat.ble 1)

/-- The conclusion for eleven bases. -/
def eleven (n m : ℕ) (p s : List ℕ) (v : List (ℕ × ℕ)) : Bool := good 1 n p s (v.map Prod.fst) || good 2 m p s (v.map Prod.snd)

/-- The conclusion for six and six bases: one side has no singleton row. -/
def notBoth (_ s : List ℕ) (_ : List (ℕ × ℕ)) : Bool := s.all (fun q => !Nat.beq 1 q) || s.all (fun q => !Nat.beq 2 q)

/-- All cases with `n` bases on the first and `m` on the second side, for given `v4`, `v0`; `g` is the conclusion, a condition on the statuses of the
pair rows, of the singleton rows, and on the entries of `T`. -/
def check (g : List ℕ → List ℕ → List (ℕ × ℕ) → Bool) (n m : ℕ) (v4 v0 : ℕ × ℕ) : Bool :=
  St.all fun p4 => St.all fun p0 => St.all fun s0 => T.all fun v1 =>
  box n m v4 v0 v1 p4 s0 p0 fun X0 =>
  St.all fun p1 => St.all fun s1 => T.all fun v2 =>
  box n m v0 v1 v2 p0 s1 p1 fun X1 =>
  St.all fun p2 => St.all fun s2 => T.all fun v3 =>
  box n m v1 v2 v3 p1 s2 p2 fun X2 =>
  St.all fun p3 => St.all fun s3 =>
  box n m v2 v3 v4 p2 s3 p3 fun X3 =>
  St.all fun s4 =>
  box n m v3 v4 v0 p3 s4 p4 fun X4 =>
  !possible X0 X1 X2 X3 X4 4 full full full full full ||
  g [p0, p1, p2, p3, p4] [s0, s1, s2, s3, s4] [v0, v1, v2, v3, v4]

end Tab
end PentagonCut
