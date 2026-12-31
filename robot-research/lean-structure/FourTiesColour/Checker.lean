import FourTiesColour.Pack

/-!
# The checker

It proves an upper bound for `mass + 384 · penalties` at all grid points of a box, by *prices*: for any `v ≥ 0`
`max x_k - M ≤ v + ∑ (x_k - M - v)₊`, so the sum over the grid is at most `∑ v + ∑_k S(e_k)` with a function `S` of one
position each.  The program splits boxes; at a box it makes a new price, or uses an old one.  What it does is read from a
stream of bytes; nothing about the stream or about the choice of the prices has to be trusted.
-/

namespace FourTiesColour

/-- One coordinate of a box: the class of the blocker, the lower end, the exponent of the width. -/
abbrev Box := List (ℕ × ℕ × ℕ)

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
  XT : ℕ
  cls : List (ℕ × ℕ)
  opts : List (List (ℕ × ℕ))
  cap : ℕ
  lim : ℕ
  ex : ℕ

/-- The table with the period 384, moved by `a`. -/
def rot (R TT a : ℕ) : ℕ := (TT >>> (32 * (384 - a))) % R

/-- Largest and second largest. -/
def foldv (H : ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], a, b, K => K a b
  | x :: l, a, b, K => force x fun x => force (pmin H a x) fun t => force (pmax H b t) fun b' =>
      force (pmax H a x) fun a' => foldv H l a' b' K

/-- The sums `S(a)`, `a < k`, packed. -/
def sfold (H R TT MV : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, acc, K => K acc
  | a + 1, acc, K =>
      force (Nat.mod (psub H (Nat.mod (Nat.shiftRight TT (Nat.mul 32 (Nat.sub 384 a))) R) MV) 4294967295) fun s =>
      and (Nat.blt s 1073741824) (force (Nat.add s (Nat.mul acc 4294967296)) fun acc' => sfold H R TT MV a acc' K)

def constN (D : Dat) (d : ℕ) : ℕ :=
  if D.cen then 384 * (lane D.JS d + if D.z then lane D.FT d + lane D.JT d else 0) else 0

def gTab (D : Dat) (mul d : ℕ) (br : Bool) : ℕ :=
  if D.cen then (if br then rot D.R D.FT d else D.FT % D.R) + mul * (D.JT % D.R + rot D.R D.JT d)
  else D.FT % D.R + mul * (D.JT % D.R)

/-- For every class and both choices: the values at the single positions, and the maxima over the windows. -/
abbrev Ent := (ℕ × List ℕ) × (ℕ × List ℕ)
def e0 : Ent := ((0, []), (0, []))
abbrev DE := ℕ × List Ent

def clsLoop (D : Dat) (d MV : ℕ) : List (ℕ × ℕ) → (List Ent → Bool) → Bool
  | [], K => K []
  | (TT, mul) :: r, K => force D.H1 fun H => force D.R fun R => sfold H R TT MV 384 0 fun S =>
      force ((S + 384 * gTab D mul d false) * (D.R + 1)) fun A0 => allLevels D.H2 7 A0 fun l0 =>
        if D.cen then force ((S + 384 * gTab D mul d true) * (D.R + 1)) fun A1 => allLevels D.H2 7 A1 fun l1 =>
          clsLoop D d MV r fun W => K (((A0, l0), (A1, l1)) :: W)
        else clsLoop D d MV r fun W => K (((A0, l0), (A0, l0)) :: W)

def mTab (D : Dat) (d : ℕ) : ℕ := if D.cen then pmin D.H1 (D.LT % D.R) (rot D.R D.LT d) else D.LT % D.R

/-- The lanes from which the price is made (no property of them is used). -/
def tops (D : Dat) (M mode : ℕ) (b : Box) : List ℕ :=
  (if D.z then [psub D.H1 (D.TZ % D.R) M] else []) ++ b.map fun x =>
    let TT := (D.cls.getD x.1 (0, 0)).1
    let f := fun i => rot D.R TT ((x.2.1 + i * 2 ^ x.2.2 / 4) % 384)
    psub D.H1 (if Nat.ble mode 1 then rot D.R TT ((x.2.1 + 2 ^ x.2.2 / 2) % 384)
      else if Nat.ble 3 mode then ((rot D.R TT ((x.2.1 + 2 ^ x.2.2 / 2) % 384) + rot D.R TT ((x.2.1 + (2 ^ x.2.2 + 1) / 2) % 384)) >>> 1) &&& D.K23
      else pmax D.H1 (f 0) (pmax D.H1 (f 1) (pmax D.H1 (f 2) (pmax D.H1 (f 3) (f 4))))) M

def mkDE (D : Dat) (b : Box) (mode d : ℕ) (K : DE → Bool) : Bool :=
  force (mTab D d) fun M => foldv D.H1 (tops D M mode b) 0 0 fun p q =>
    force ((if Nat.beq (mode % 2) 1 then (p + q) >>> 1 else if Nat.beq mode 4 then (p + 3 * q) >>> 2 else q) &&& D.K23) fun v => force (M + v) fun MV =>
      force (v % 4294967295 + (if D.z then psub D.H1 (D.TZ % D.R) MV % 4294967295 else 0) + constN D d) fun V =>
        clsLoop D d MV D.cls fun W => K (V, W)

def mkAll (D : Dat) (b : Box) (mode : ℕ) : List ℕ → (List DE → Bool) → Bool
  | [], K => K []
  | d :: ds, K => mkDE D b mode d fun x => mkAll D b mode ds fun l => K (x :: l)

def lk (l : List ℕ) (e lo : ℕ) : ℕ := lane (l.getD e 0) lo

def boxOK (b : Box) : Bool := b.all fun x => Nat.blt x.2.2 7 && Nat.blt (x.2.1 + 2 ^ x.2.2) 512

def bits (es : List DE) : Box → ℕ
  | [] => 0
  | (c, lo, e) :: b =>
      (if Nat.ble ((es.map fun x => lk (x.2.getD c e0).1.2 e lo).sum) ((es.map fun x => lk (x.2.getD c e0).2.2 e lo).sum)
        then 0 else 1) + 2 * bits es b

def sumW (x : DE) : Box → ℕ → ℕ
  | [], _ => 0
  | (c, lo, e) :: b, bt =>
      (if Nat.beq (bt % 2) 0 then lk (x.2.getD c e0).1.2 e lo else lk (x.2.getD c e0).2.2 e lo) + sumW x b (bt / 2)

def maxL : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (maxL l)

def pts (z : Bool) (b : Box) : List (ℕ × ℕ × ℕ) :=
  (if z then [(0, 0, 0)] else []) ++ b.map fun x => (x.2.1, x.2.1 + 2 ^ x.2.2, x.2.2)

def xval (XL : List ℕ) (p q : ℕ × ℕ × ℕ) : ℕ :=
  let e := max p.2.2 q.2.2
  max (lk XL e (768 + p.1 - q.2.1)) (lk XL e (768 + p.2.1 - q.1 - 2 ^ e))

def xsum (XL : List ℕ) (P : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => xval XL (P.getD i (0, 0, 0)) (P.getD j (0, 0, 0)) + xsum XL P o

/-- `f` holds at `0, …, n`. -/
def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n + 1, f => f (n + 1) && allTo n f

/-- The sum of the table `X` at single positions. -/
def xraw (XT : ℕ) (ps : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => lane XT (768 + ps.getD i 0 - ps.getD j 0) + xraw XT ps o

/-- All points of a small box one by one. -/
def exGo (XT : ℕ) (x : DE) (o : List (ℕ × ℕ)) (cap : ℕ) : Box → ℕ → List ℕ → ℕ → Bool
  | [], _, ps, acc => Nat.ble (acc + 384 * xraw XT ps o) cap
  | (c, lo, e) :: b, bt, ps, acc =>
      allTo (2 ^ e) fun i => force (lo + i) fun p =>
        force (acc + lane (if Nat.beq (bt % 2) 0 then (x.2.getD c e0).1.1 else (x.2.getD c e0).2.1) p) fun acc =>
          exGo XT x o cap b (bt / 2) (ps ++ [p]) acc

def exactOK (D : Dat) (es : List DE) (b : Box) (bt : ℕ) : Bool :=
  !D.z && b.all (fun x => Nat.ble x.2.2 2) && D.opts.any fun o =>
    es.all fun x => exGo D.XT x o (D.cap + 4644864 * o.length) b bt [] x.1

def leafOK (D : Dat) (es : List DE) (b : Box) : Bool :=
  boxOK b && force (bits es b) fun bt => (force (maxL (es.map fun x => x.1 + sumW x b bt)) fun ub =>
    D.opts.any fun o => Nat.ble (ub + 384 * xsum D.XL (pts D.z b) o) (D.cap + 4644864 * o.length)) || exactOK D es b bt

/-- Boxes without a sorted position below `n`. -/
def bad (n : ℕ) : Box → Bool
  | [] => false
  | [x] => Nat.ble n x.2.1
  | x :: y :: b => Nat.ble n x.2.1 || (Nat.beq x.1 y.1 && Nat.blt (y.2.1 + 2 ^ y.2.2) x.2.1) || bad n (y :: b)

def half (up : Bool) : ℕ → Box → Box
  | _, [] => []
  | 0, (c, lo, e) :: b => (c, (if up then lo + 2 ^ (e - 1) else lo), e - 1) :: b
  | k + 1, x :: b => x :: half up k b

def run (D : Dat) (ds : List ℕ) : ℕ → ℕ → List (List DE) → Box → (ℕ → List (List DE) → Bool) → Bool
  | 0, _, _, _, _ => false
  | f + 1, s, ps, b, K =>
      if bad D.lim b then K s ps else
      force (s % 256) fun t => force (s / 256) fun s =>
        if Nat.blt t 5 then
          run D ds f s ps (half false t b) fun s ps => run D ds f s ps (half true t b) K
        else if Nat.blt t 10 then
          mkAll D b (t - 5) ds fun e => leafOK D e b && K s (e :: ps)
        else match ps.drop (t - 10) with
          | [] => false
          | e :: _ => leafOK D e b && K s ps

/-! ### The start -/

def ofL : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 4294967296 * ofL l

/-- One period of an even function, from half a period. -/
def period (H : List ℕ) : List ℕ := H ++ (H.reverse.drop 1).dropLast

def startCls : List (List ℕ × ℕ) → (List (ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (l, m) :: r, K => force (ofL l) fun TT => startCls r fun R => K ((TT, m) :: R)

/-- The tables: `TZ`, `LT`, `FT`, `JT`, `JS`, `X` as lists of two periods, and those of the classes. -/
def start (cen z : Bool) (l0 lL lF lJ lS lX : List ℕ) (cls : List (List ℕ × ℕ)) (opts : List (List (ℕ × ℕ))) (cap lim ex : ℕ)
    (K : Dat → Bool) : Bool :=
  force (hi31 384) fun H1 => force (hi31 768) fun H2 => force (4294967296 ^ 384) fun R =>
  force (pk 384 fun _ => 8388607) fun K23 => force (ofL l0) fun TZ => force (ofL lL) fun LT =>
  force (ofL lF) fun FT => force (ofL lJ) fun JT => force (ofL lS) fun JS =>
  force (hi31 1536) fun H4 => force (ofL (lX ++ lX)) fun XT => allLevels H4 7 XT fun XL => startCls cls fun c =>
    K ⟨cen, z, H1, H2, R, K23, TZ, LT, FT, JT, JS, XL, XT, c, opts, cap, lim, ex⟩

def box0 (ex : ℕ) (cs : List ℕ) : Box := cs.map fun c => (c, 0, ex)

/-- One block of second bases with its stream. -/
def job (D : Dat) (cs : List ℕ) (j : List ℕ × ℕ) : Bool := run D j.1 60 j.2 [] (box0 D.ex cs) fun _ _ => true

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
  XL : Lev 1536 (fun i => S.X i) D.XL
  XLl : D.XL.length = 7
  XT : D.XT = pk 1536 fun i => S.X i
  cls : ∀ c < D.cls.length, D.cls.getD c (0, 0) = (pk2 (S.T c), S.mu c)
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
    S.massL D cs d e + 384 * (Gsum D S cs bt e d + Xs S D.z e o) + S.cst D d ≤ D.cap + 4644864 * o.length

end Sem

end FourTiesColour
