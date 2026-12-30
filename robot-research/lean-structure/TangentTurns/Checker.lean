import TangentTurns.Giant

/-!
# The checker

It proves an upper bound for `mass + 384 · penalties` at all grid points of a box, by *prices*: for any `v ≥ 0`
`max x_k - M ≤ v + ∑ (x_k - M - v)₊`, so the sum over the grid is at most `∑ v + ∑_k S(e_k)` with a function `S` of one
position each.  The program splits boxes; at a box it makes a new price, or uses an old one.  What it does is read from a
stream of bytes; nothing about the stream or about the choice of the prices has to be trusted.

Adapted from `TurnsHarmonic.Checker`.  Changed: the reward of a pair is `18000 = 6912000/384`; a box of width 1 can be finished by
looking at its corners one by one, with one matching for all; the exponent `e` of a width stands for `2 ^ e / 2`, so that `0` is a
single point; the 384 sums of a price are made at once (`Giant.lean`) and not one by one; a run can start in any box.
-/

namespace TangentTurns

open TurnsHarmonic

/-- One coordinate of a box: the class of the blocker, the lower end, the exponent of the width. -/
abbrev Box := List (ℕ × ℕ × ℕ)

/-- The width with the code `e`: `0, 1, 2, 4, …`. -/
def wd (e : ℕ) : ℕ := 2 ^ e / 2

/-- The single values and the maxima over all windows of the widths `1, 2, …, 64`. -/
def lev8 (H A : ℕ) (K : List ℕ → Bool) : Bool := force A fun A => allLevels H 7 A fun l => K (A :: l)

/-- What the program works with: packed tables. -/
structure Dat where
  cen : Bool
  z : Bool
  H1 : ℕ
  H2 : ℕ
  R : ℕ
  K23 : ℕ
  TZ : ℕ
  LT : ℕ
  FT : ℕ
  JT : ℕ
  JS : ℕ
  XL : List ℕ
  /-- the table, the multiplicity, the rows of the table -/
  cls : List (ℕ × ℕ × ℕ)
  gc : Gc
  opts : List (List (ℕ × ℕ))
  cap : ℕ

/-- The table with the period 384, moved by `a`. -/
def rot (R TT a : ℕ) : ℕ := (TT >>> (32 * (384 - a))) % R

/-- Largest and second largest. -/
def foldv (H : ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], a, b, K => K a b
  | x :: l, a, b, K => force x fun x => force (pmin H a x) fun t => force (pmax H b t) fun b' =>
      force (pmax H a x) fun a' => foldv H l a' b' K

def constN (D : Dat) (d : ℕ) : ℕ :=
  if D.cen then 384 * (lane D.JS d + if D.z then lane D.FT d + lane D.JT d else 0) else 0

def gTab (D : Dat) (mul d : ℕ) (br : Bool) : ℕ :=
  if D.cen then (if br then rot D.R D.FT d else D.FT % D.R) + mul * (D.JT % D.R + rot D.R D.JT d)
  else D.FT % D.R + mul * (D.JT % D.R)

abbrev DE := ℕ × List (List ℕ × List ℕ)

def clsLoop (D : Dat) (d MV : ℕ) : List (ℕ × ℕ × ℕ) → (List (List ℕ × List ℕ) → Bool) → Bool
  | [], K => K []
  | (_, mul, TH) :: r, K => force (gsum D.gc TH MV) fun S => Nat.beq (Nat.land S D.gc.top) 0 &&
      lev8 D.H2 ((S + 384 * gTab D mul d false) * (D.R + 1)) fun l0 =>
        if D.cen then lev8 D.H2 ((S + 384 * gTab D mul d true) * (D.R + 1)) fun l1 =>
          clsLoop D d MV r fun W => K ((l0, l1) :: W)
        else clsLoop D d MV r fun W => K ((l0, l0) :: W)

def mTab (D : Dat) (d : ℕ) : ℕ := if D.cen then pmin D.H1 (D.LT % D.R) (rot D.R D.LT d) else D.LT % D.R

/-- The lanes from which the price is made (no property of them is used). -/
def tops (D : Dat) (M mode : ℕ) (b : Box) : List ℕ :=
  (if D.z then [psub D.H1 (D.TZ % D.R) M] else []) ++ b.map fun x =>
    let TT := (D.cls.getD x.1 (0, 0, 0)).1
    let f := fun i => rot D.R TT ((x.2.1 + i * wd x.2.2 / 4) % 384)
    psub D.H1 (if Nat.ble mode 1 then rot D.R TT ((x.2.1 + wd x.2.2 / 2) % 384)
      else pmax D.H1 (f 0) (pmax D.H1 (f 1) (pmax D.H1 (f 2) (pmax D.H1 (f 3) (f 4))))) M

def mkDE (D : Dat) (b : Box) (mode d : ℕ) (K : DE → Bool) : Bool :=
  force (mTab D d) fun M => foldv D.H1 (tops D M mode b) 0 0 fun p q =>
    force ((if Nat.beq mode 1 then (p + q) >>> 1 else q) &&& D.K23) fun v => force (M + v) fun MV =>
      force (v % 4294967295 + (if D.z then psub D.H1 (D.TZ % D.R) MV % 4294967295 else 0) + constN D d) fun V =>
        clsLoop D d MV D.cls fun W => K (V, W)

def mkAll (D : Dat) (b : Box) (mode : ℕ) : List ℕ → (List DE → Bool) → Bool
  | [], K => K []
  | d :: ds, K => mkDE D b mode d fun x => mkAll D b mode ds fun l => K (x :: l)

def lk (l : List ℕ) (e lo : ℕ) : ℕ := lane (l.getD e 0) lo

def boxOK (b : Box) : Bool := b.all fun x => Nat.blt x.2.2 8 && Nat.blt (x.2.1 + wd x.2.2) 512

def bits (es : List DE) : Box → ℕ
  | [] => 0
  | (c, lo, e) :: b =>
      (if Nat.ble ((es.map fun x => lk (x.2.getD c ([], [])).1 e lo).sum) ((es.map fun x => lk (x.2.getD c ([], [])).2 e lo).sum)
        then 0 else 1) + 2 * bits es b

def sumW (x : DE) : Box → ℕ → ℕ
  | [], _ => 0
  | (c, lo, e) :: b, bt =>
      (if Nat.beq (bt % 2) 0 then lk (x.2.getD c ([], [])).1 e lo else lk (x.2.getD c ([], [])).2 e lo) + sumW x b (bt / 2)

def maxL : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (maxL l)

def pts (z : Bool) (b : Box) : List (ℕ × ℕ × ℕ) :=
  (if z then [(0, 0, 0)] else []) ++ b.map fun x => (x.2.1, x.2.1 + wd x.2.2, x.2.2)

def xval (XL : List ℕ) (p q : ℕ × ℕ × ℕ) : ℕ :=
  let e := max p.2.2 q.2.2
  max (lk XL e (768 + p.1 - q.2.1)) (lk XL e (768 + p.2.1 - q.1 - wd e))

def xsum (XL : List ℕ) (P : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => xval XL (P.getD i (0, 0, 0)) (P.getD j (0, 0, 0)) + xsum XL P o

def leafOK (D : Dat) (es : List DE) (b : Box) : Bool :=
  boxOK b && force (bits es b) fun bt => force (maxL (es.map fun x => x.1 + sumW x b bt)) fun ub =>
    D.opts.any fun o => Nat.ble (ub + 384 * xsum D.XL (pts D.z b) o) (D.cap + 6912000 * o.length)

/-- The corners of a box of width 1. -/
def boxCorners : Box → List Box
  | [] => [[]]
  | (c, lo, _) :: b => force lo fun lo => (boxCorners b).flatMap fun r => [(c, lo, 0) :: r, (c, lo + 1, 0) :: r]

/-- One matching and one choice of branches for all corners. -/
def cornOK (D : Dat) (es : List DE) (b : Box) : Bool :=
  (b.all fun x => Nat.beq x.2.2 1) && force (bits es b) fun bt =>
    D.opts.any fun o => (boxCorners b).all fun p =>
      boxOK p && Nat.ble (maxL (es.map fun x => x.1 + sumW x p bt) + 384 * xsum D.XL (pts D.z p) o) (D.cap + 6912000 * o.length)

/-- Boxes without a sorted position. -/
def bad : Box → Bool
  | [] => false
  | [x] => Nat.ble 384 x.2.1
  | x :: y :: b => Nat.ble 384 x.2.1 || (Nat.beq x.1 y.1 && Nat.blt (y.2.1 + wd y.2.2) x.2.1) || bad (y :: b)

def half (up : Bool) : ℕ → Box → Box
  | _, [] => []
  | 0, (c, lo, e) :: b => if Nat.ble e 1 then (c, lo, e) :: b else (c, (if up then lo + wd (e - 1) else lo), e - 1) :: b
  | k + 1, x :: b => x :: half up k b

def run (D : Dat) (ds : List ℕ) : ℕ → ℕ → List (List DE) → Box → (ℕ → List (List DE) → Bool) → Bool
  | 0, _, _, _, _ => false
  | f + 1, s, ps, b, K =>
      if bad b then K s ps else
      force (s % 256) fun t => force (s / 256) fun s =>
        if Nat.blt t 5 then
          run D ds f s ps (half false t b) fun s ps => run D ds f s ps (half true t b) K
        else if Nat.blt t 8 then
          mkAll D b (t - 5) ds fun e => run D ds f s (e :: ps) b K
        else if Nat.blt t 132 then
          match ps.drop (t - 8) with
          | [] => false
          | e :: _ => leafOK D e b && K s ps
        else match ps.drop (t - 132) with
          | [] => false
          | e :: _ => cornOK D e b && K s ps

/-! ### The start -/

def ofL : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 4294967296 * ofL l

/-- One period of an even function, from half a period. -/
def period (H : List ℕ) : List ℕ := H ++ (H.reverse.drop 1).dropLast

/-- The row `j` is the table moved by `j`. -/
def rowsOf (g : Gc) (R TT : ℕ) : ℕ := giant g R fun j => rot R TT j

def startCls (g : Gc) (R : ℕ) : List (List ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (l, m) :: r, K => force (ofL l) fun TT => force (rowsOf g R TT) fun TH => startCls g R r fun C => K ((TT, m, TH) :: C)

/-- The tables: `TZ`, `LT`, `FT`, `JT`, `JS`, `X` as lists of two periods, and those of the classes. -/
def start (cen z : Bool) (l0 lL lF lJ lS lX : List ℕ) (cls : List (List ℕ × ℕ)) (opts : List (List (ℕ × ℕ))) (cap : ℕ)
    (K : Dat → Bool) : Bool :=
  force (hi31 384) fun H1 => force (hi31 768) fun H2 => force (4294967296 ^ 384) fun R =>
  force (pk 384 fun _ => 8388607) fun K23 => force (ofL l0) fun TZ => force (ofL lL) fun LT =>
  force (ofL lF) fun FT => force (ofL lJ) fun JT => force (ofL lS) fun JS =>
  force (hi31 1536) fun H4 => lev8 H4 (ofL (lX ++ lX)) fun XL => mkGc R fun g => startCls g R cls fun c =>
    K ⟨cen, z, H1, H2, R, K23, TZ, LT, FT, JT, JS, XL, c, g, opts, cap⟩

def box0 (cs : List ℕ) : Box := cs.map fun c => (c, 0, 10)

/-- One block of second bases, a box, and the stream. -/
def job (D : Dat) (j : List ℕ × Box × ℕ) : Bool := run D j.1 60 j.2.2 [] j.2.1 fun _ _ => true

/-! ### What it means -/

/-- The tables behind the packed ones. -/
structure Sem where
  T : ℕ → ℤ → ℕ
  mu : ℕ → ℕ
  T0 : ℤ → ℕ
  L : ℤ → ℕ
  F : ℤ → ℕ
  J : ℤ → ℕ
  Js : ℤ → ℕ
  X : ℤ → ℕ

structure Tame (T : ℤ → ℕ) (B : ℕ) : Prop where
  per : ∀ k, T (k + 384) = T k
  even : ∀ k, T (-k) = T k
  lt : ∀ k, T k < B

/-- `l` holds the maxima of `f` over the windows of the widths `0, 1, 2, 4, …`. -/
def Lev8 (N : ℕ) (f : ℕ → ℕ) (l : List ℕ) : Prop :=
  ∀ e < l.length, ∀ a, a + wd e < N → ∀ i ≤ wd e, f (a + i) ≤ lane (l.getD e 0) a

def pk2 (T : ℤ → ℕ) : ℕ := pk 768 fun i => T i

structure DatOK (D : Dat) (S : Sem) : Prop where
  H1 : D.H1 = hi31 384
  H2 : D.H2 = hi31 768
  R : D.R = BB ^ 384
  K23 : D.K23 = pk 384 fun _ => 8388607
  TZ : D.TZ = pk2 S.T0
  LT : D.LT = pk2 S.L
  FT : D.FT = pk2 S.F
  JT : D.JT = pk2 S.J
  JS : D.JS = pk2 S.Js
  XL : Lev8 1536 (fun i => S.X i) D.XL
  XLl : D.XL.length = 8
  cls : ∀ c < D.cls.length, D.cls.getD c (0, 0, 0) = (pk2 (S.T c), S.mu c, rowsOf D.gc D.R (pk2 (S.T c)))
  gc : GcOK D.gc
  tT : ∀ c < D.cls.length, Tame (S.T c) 8388608
  mu : ∀ c < D.cls.length, S.mu c ≤ 2
  tT0 : Tame S.T0 8388608
  tL : Tame S.L 8388608
  tF : Tame S.F 65536
  tJ : Tame S.J 65536
  tJs : Tame S.Js 65536
  tX : Tame S.X 65536

namespace Sem
variable (D : Dat) (S : Sem)

/-- The heights to beat. -/
def M (d : ℕ) (j : ℕ) : ℕ := if D.cen then min (S.L j) (S.L (j - d)) else S.L j

def G (c d : ℕ) (br : Bool) (a : ℤ) : ℕ :=
  if D.cen then (if br then S.F (a - d) else S.F a) + S.mu c * (S.J a + S.J (a - d)) else S.F a + S.mu c * S.J a

def cst (d : ℕ) : ℕ := if D.cen then 384 * (S.Js d + if D.z then S.F d + S.J d else 0) else 0

/-- The strongest of the blockers. -/
def mxl : List ℕ → (ℕ → ℤ) → ℤ → ℕ
  | [], _, _ => 0
  | c :: cs, e, j => max (S.T c (j - e 0)) (mxl cs (fun i => e (i + 1)) j)

def massL (cs : List ℕ) (d : ℕ) (e : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range 384, (max (if D.z then S.T0 j else 0) (mxl S cs e j) - S.M D d j)

def Gsum : List ℕ → ℕ → (ℕ → ℤ) → ℕ → ℕ
  | [], _, _, _ => 0
  | c :: cs, bt, e, d => S.G D c d (!Nat.beq (bt % 2) 0) (e 0) + Gsum cs (bt / 2) (fun i => e (i + 1)) d

/-- The positions with the centre mate at 0 in front. -/
def pe (z : Bool) (e : ℕ → ℤ) : ℕ → ℤ := if z then fun i => match i with | 0 => 0 | i + 1 => e i else e

def Xs (z : Bool) (e : ℕ → ℤ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => S.X (pe z e i - pe z e j) + Xs z e o

/-- The bound at all grid points next to `δ`, with one matching and one choice of the branches. -/
def Concl (ds cs : List ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ o ∈ D.opts, ∃ bt : ℕ, ∀ d ∈ ds, ∀ e : ℕ → ℤ, (∀ k < cs.length, |(e k : ℝ) - δ k| < 1) →
    S.massL D cs d e + 384 * (Gsum D S cs bt e d + Xs S D.z e o) + S.cst D d ≤ D.cap + 6912000 * o.length

end Sem

end TangentTurns
