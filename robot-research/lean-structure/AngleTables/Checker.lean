import AngleTables.Pack

/-!
# The checker

It proves an upper bound for `mass + 768 · penalties` at all grid points of a box, by *prices*: for any `v ≥ 0`
`max x_k - M ≤ v + ∑ (x_k - M - v)₊`, so the sum over the grid is at most `∑ v + ∑_k S(e_k)` with a function `S` of one
position each.  The program splits boxes; at a box it makes a new price, or uses an old one.  What it does is read from a
stream of bytes; nothing about the stream or about the choice of the prices has to be trusted.
-/

namespace AngleTables

/-- One coordinate of a box: the class of the blocker, the lower end, the exponent of the width. -/
abbrev Box := List (ℕ × ℕ × ℕ)

/-- What the program works with: packed tables.  `cls`: for each class the table of its strength, of its penalty, and the
multiplicity.  `mats`: the matchings, each with its bonus. -/
structure Dat where
  cen : Bool
  z : Bool
  H1 : ℕ
  H2 : ℕ
  R : ℕ
  K22 : ℕ
  TZ : ℕ
  LT : ℕ
  FT : ℕ
  JT : ℕ
  JS : ℕ
  XL : List ℕ
  cls : List (ℕ × ℕ × ℕ)
  mats : List (List (ℕ × ℕ) × ℕ)
  cap : ℕ
  /-- for each blocker the window `lo ≤ position ≤ hi`, inside the first box `[0, 2 ^ ex]` -/
  win : List (ℕ × ℕ × ℕ)

/-- The table with the period 768, moved by `a`. -/
def rot (R TT a : ℕ) : ℕ := (TT >>> (32 * (768 - a))) % R

/-- Largest and second largest. -/
def foldv (H : ℕ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool
  | [], a, b, K => K a b
  | x :: l, a, b, K => force x fun x => force (pmin H a x) fun t => force (pmax H b t) fun b' =>
      force (pmax H a x) fun a' => foldv H l a' b' K

/-- Upper bounds for the sums `S(a)`, `a < k`, packed: the sum itself if the bit `a / 8` of `mask` is set, else a large number. -/
def sfold (H R TT MV mask k : ℕ) : ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (fun acc K => K acc) (fun a ih acc K =>
    cond (Nat.beq (Nat.mod (Nat.shiftRight mask (Nat.div a 8)) 2) 0)
      (force (Nat.add 1799999999 (Nat.mul acc 4294967296)) fun acc' => ih acc' K)
      (force (Nat.add (Nat.mod (psub H (Nat.land (Nat.shiftRight TT (Nat.mul 32 (Nat.sub 768 a))) (Nat.sub R 1)) MV) 4294967295)
        (Nat.mul acc 4294967296)) fun acc' => ih acc' K)) k

def constN (D : Dat) (d : ℕ) : ℕ :=
  if D.cen then 768 * (lane D.JS d + if D.z then lane D.FT d + lane D.JT d else 0) else 0

def gTab (D : Dat) (FF mul d : ℕ) (br : Bool) : ℕ :=
  if D.cen then (if br then rot D.R FF d else FF % D.R) + mul * (D.JT % D.R + rot D.R D.JT d)
  else FF % D.R + mul * (D.JT % D.R)

abbrev DE := ℕ × List (List ℕ × List ℕ)

def clsLoop (D : Dat) (mask d MV : ℕ) : List (ℕ × ℕ × ℕ) → (List (List ℕ × List ℕ) → Bool) → Bool
  | [], K => K []
  | (TT, FF, mul) :: r, K => force D.H1 fun H => force D.R fun R => sfold H R TT MV mask 768 0 fun S =>
      allLevels D.H2 8 ((S + 768 * gTab D FF mul d false) * (D.R + 1)) fun l0 =>
        if D.cen then allLevels D.H2 8 ((S + 768 * gTab D FF mul d true) * (D.R + 1)) fun l1 =>
          clsLoop D mask d MV r fun W => K ((l0, l1) :: W)
        else clsLoop D mask d MV r fun W => K ((l0, l0) :: W)

def mTab (D : Dat) (d : ℕ) : ℕ := if D.cen then pmin D.H1 (D.LT % D.R) (rot D.R D.LT d) else D.LT % D.R

/-- The lanes from which the price is made (no property of them is used). -/
def tops (D : Dat) (M mode : ℕ) (b : Box) : List ℕ :=
  (if D.z then [psub D.H1 (D.TZ % D.R) M] else []) ++ b.map fun x =>
    let TT := (D.cls.getD x.1 (0, 0, 0)).1
    let f := fun i => rot D.R TT ((x.2.1 + i * 2 ^ x.2.2 / 4) % 768)
    psub D.H1 (if Nat.ble mode 1 then rot D.R TT ((x.2.1 + 2 ^ x.2.2 / 2) % 768)
      else pmax D.H1 (f 0) (pmax D.H1 (f 1) (pmax D.H1 (f 2) (pmax D.H1 (f 3) (f 4))))) M

def mkDE (D : Dat) (b : Box) (mode mask d : ℕ) (K : DE → Bool) : Bool :=
  force (mTab D d) fun M => foldv D.H1 (tops D M mode b) 0 0 fun p q =>
    force ((if Nat.beq mode 1 then (p + q) >>> 1 else q) &&& D.K22) fun v => force (M + v) fun MV =>
      force (v % 4294967295 + (if D.z then psub D.H1 (D.TZ % D.R) MV % 4294967295 else 0) + constN D d) fun V =>
        clsLoop D mask d MV D.cls fun W => K (V, W)

def mkAll (D : Dat) (b : Box) (mode mask : ℕ) : List ℕ → (List DE → Bool) → Bool
  | [], K => K []
  | d :: ds, K => mkDE D b mode mask d fun x => mkAll D b mode mask ds fun l => K (x :: l)

def lk (l : List ℕ) (e lo : ℕ) : ℕ := Nat.mod (Nat.shiftRight (l.getD e 0) (Nat.mul 32 lo)) 4294967296

def boxOK (b : Box) : Bool := b.all fun x => Nat.blt x.2.2 8 && Nat.blt (x.2.1 + 2 ^ x.2.2) 1024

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
  (if z then [(0, 0, 0)] else []) ++ b.map fun x => (x.2.1, x.2.1 + 2 ^ x.2.2, x.2.2)

def xval (XL : List ℕ) (p q : ℕ × ℕ × ℕ) : ℕ :=
  let e := max p.2.2 q.2.2
  max (lk XL e (1536 + p.1 - q.2.1)) (lk XL e (1536 + p.2.1 - q.1 - 2 ^ e))

def xsum (XL : List ℕ) (P : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => xval XL (P.getD i (0, 0, 0)) (P.getD j (0, 0, 0)) + xsum XL P o

/-- A leaf decided by the maxima over the windows; the reward is the mixture of the matchings `mi` (weight `w/4`) and `mj`. -/
def coarse (D : Dat) (es : List DE) (b : Box) (bt w : ℕ) (mi mj : List (ℕ × ℕ) × ℕ) : Bool :=
  force (maxL (es.map fun x => x.1 + sumW x b bt)) fun ub =>
    Nat.ble (4 * ub + 768 * (w * xsum D.XL (pts D.z b) mi.1 + (4 - w) * xsum D.XL (pts D.z b) mj.1))
      (4 * D.cap + (w * mi.2 + (4 - w) * mj.2))

/-- The reward at one grid point. -/
def xpt (XL : List ℕ) (P : List ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => force (1536 + P.getD i 0 - P.getD j 0) (fun k => lk XL 8 k) + xpt XL P o

/-- All grid points of a small box, one by one. -/
def fine (D : Dat) (x : DE) (w : ℕ) (mi mj : List (ℕ × ℕ) × ℕ) : Box → ℕ → ℕ → List ℕ → Bool
  | [], _, acc, P => Nat.ble (4 * acc + 768 * (w * xpt D.XL P mi.1 + (4 - w) * xpt D.XL P mj.1))
      (4 * D.cap + (w * mi.2 + (4 - w) * mj.2))
  | (c, lo, e) :: b, bt, acc, P => (List.range (2 ^ e + 1)).all fun i => force (lo + i) fun p =>
      force (acc + (if Nat.beq (bt % 2) 0 then lk (x.2.getD c ([], [])).1 8 p else lk (x.2.getD c ([], [])).2 8 p)) fun a =>
        fine D x w mi mj b (bt / 2) a (P ++ [p])

def small (b : Box) : Bool := b.all fun x => Nat.ble x.2.2 1

/-- A leaf.  `o`: the two matchings and the weight, `(8 i + w) + 256 j`. -/
def leafOK (D : Dat) (es : List DE) (b : Box) (o : ℕ) : Bool :=
  boxOK b && force (bits es b) fun bt => force (o % 8) fun w =>
    match D.mats.drop (o % 256 / 8), D.mats.drop (o / 256) with
    | mi :: _, mj :: _ => Nat.ble w 4 && (coarse D es b bt w mi mj ||
        (small b && es.all fun x => fine D x w mi mj b bt x.1 (if D.z then [0] else [])))
    | _, _ => false

/-- Boxes outside the windows, or not sorted.  (A box with the lower end `lo > 0` only counts for positions `> lo`.) -/
def bad : List (ℕ × ℕ × ℕ) → Box → Bool
  | v :: vs, x :: b => (Nat.ble v.2.1 x.2.1 && Nat.blt 0 x.2.1) || Nat.blt (x.2.1 + 2 ^ x.2.2) v.1 ||
      (match b with
        | [] => false
        | y :: _ => Nat.beq x.1 y.1 && Nat.blt (y.2.1 + 2 ^ y.2.2) x.2.1) || bad vs b
  | _, _ => false

def half (up : Bool) : ℕ → Box → Box
  | _, [] => []
  | 0, (c, lo, e) :: b => (c, (if up then lo + 2 ^ (e - 1) else lo), e - 1) :: b
  | k + 1, x :: b => x :: half up k b

def run (D : Dat) (ds : List ℕ) : ℕ → ℕ → List (List DE) → Box → (ℕ → List (List DE) → Bool) → Bool
  | 0, _, _, _, _ => false
  | f + 1, s, ps, b, K =>
      if bad D.win b then K s ps else
      force (s % 256) fun t => force (s / 256) fun s =>
        if Nat.blt t 5 then
          run D ds f s ps (half false t b) fun s ps => run D ds f s ps (half true t b) K
        else if Nat.blt t 8 then
          force (s % 65536) fun o => force (s / 65536) fun s =>
            force (s % 79228162514264337593543950336) fun mask => force (s / 79228162514264337593543950336) fun s =>
            mkAll D b (t - 5) mask ds fun e => leafOK D e b o && K s (e :: ps)
        else match ps.drop (t - 8) with
          | [] => false
          | e :: _ => force (s % 65536) fun o => force (s / 65536) fun s => leafOK D e b o && K s ps

/-! ### The start -/

def ofL : List ℕ → ℕ
  | [] => 0
  | x :: l => x + 4294967296 * ofL l

/-- One period of an even function, from half a period. -/
def period (H : List ℕ) : List ℕ := H ++ (H.reverse.drop 1).dropLast

def startCls : List (List ℕ × List ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → Bool) → Bool
  | [], K => K []
  | (l, l', m) :: r, K => force (ofL l) fun TT => force (ofL l') fun FF => startCls r fun R => K ((TT, FF, m) :: R)

/-- The tables: `TZ`, `LT`, `FT`, `JT`, `JS`, `X` as lists of two periods, and those of the classes. -/
def start (cen z : Bool) (l0 lL lF lJ lS lX : List ℕ) (cls : List (List ℕ × List ℕ × ℕ)) (mats : List (List (ℕ × ℕ) × ℕ))
    (cap : ℕ) (win : List (ℕ × ℕ × ℕ)) (K : Dat → Bool) : Bool :=
  force (hi31 768) fun H1 => force (hi31 1536) fun H2 => force (4294967296 ^ 768) fun R =>
  force (pk 768 fun _ => 4194303) fun K22 => force (ofL l0) fun TZ => force (ofL lL) fun LT =>
  force (ofL lF) fun FT => force (ofL lJ) fun JT => force (ofL lS) fun JS =>
  force (hi31 3072) fun H4 => allLevels H4 8 (ofL (lX ++ lX)) fun XL => startCls cls fun c =>
    K ⟨cen, z, H1, H2, R, K22, TZ, LT, FT, JT, JS, XL, c, mats, cap, win⟩

def box0 : List (ℕ × ℕ × ℕ) → List ℕ → Box
  | v :: vs, c :: cs => (c, 0, v.2.2) :: box0 vs cs
  | _, _ => []

/-- The number of the first widest side: position and exponent. -/
def widest : Box → ℕ × ℕ
  | [] => (0, 0)
  | x :: b => let r := widest b; if Nat.ble r.2 x.2.2 then (0, x.2.2) else (r.1 + 1, r.2)

/-- `b` is covered by the boxes `Bs`. -/
def cov (win : List (ℕ × ℕ × ℕ)) (Bs : List Box) : ℕ → Box → Bool
  | f, b => Bs.elem b || bad win b || match f with
    | 0 => false
    | f + 1 => cov win Bs f (half false (widest b).1 b) && cov win Bs f (half true (widest b).1 b)

/-! ### What it means -/

/-- The tables behind the packed ones. -/
structure Sem where
  T : ℕ → ℤ → ℕ
  mu : ℕ → ℕ
  T0 : ℤ → ℕ
  L : ℤ → ℕ
  F : ℕ → ℤ → ℕ
  F0 : ℤ → ℕ
  J : ℤ → ℕ
  Js : ℤ → ℕ
  X : ℤ → ℕ

structure Tame (T : ℤ → ℕ) (B : ℕ) : Prop where
  per : ∀ k, T (k + 768) = T k
  even : ∀ k, T (-k) = T k
  lt : ∀ k, T k < B

def pk2 (T : ℤ → ℕ) : ℕ := pk 1536 fun i => T i

structure DatOK (D : Dat) (S : Sem) : Prop where
  H1 : D.H1 = hi31 768
  H2 : D.H2 = hi31 1536
  R : D.R = BB ^ 768
  K22 : D.K22 = pk 768 fun _ => 4194303
  TZ : D.TZ = pk2 S.T0
  LT : D.LT = pk2 S.L
  FT : D.FT = pk2 S.F0
  JT : D.JT = pk2 S.J
  JS : D.JS = pk2 S.Js
  XL : Lev 3072 (fun i => S.X i) D.XL
  XLl : D.XL.length = 9
  cls : ∀ c < D.cls.length, D.cls.getD c (0, 0, 0) = (pk2 (S.T c), pk2 (S.F c), S.mu c)
  tT : ∀ c < D.cls.length, Tame (S.T c) 8388608
  sT : ∀ c < D.cls.length, ∑ j ∈ Finset.range 768, (S.T c j - 4194304) < 1800000000
  mu : ∀ c < D.cls.length, S.mu c ≤ 2
  tT0 : Tame S.T0 8388608
  tL : Tame S.L 8388608
  Ll : ∀ k, 4194304 ≤ S.L k
  tF : ∀ c < D.cls.length, Tame (S.F c) 65536
  tF0 : Tame S.F0 65536
  tJ : Tame S.J 65536
  tJs : Tame S.Js 65536
  tX : Tame S.X 65536

namespace Sem
variable (D : Dat) (S : Sem)

/-- The heights to beat. -/
def M (d : ℕ) (j : ℕ) : ℕ := if D.cen then min (S.L j) (S.L (j - d)) else S.L j

def G (c d : ℕ) (br : Bool) (a : ℤ) : ℕ :=
  if D.cen then (if br then S.F c (a - d) else S.F c a) + S.mu c * (S.J a + S.J (a - d)) else S.F c a + S.mu c * S.J a

def cst (d : ℕ) : ℕ := if D.cen then 768 * (S.Js d + if D.z then S.F0 d + S.J d else 0) else 0

/-- The strongest of the blockers. -/
def mxl : List ℕ → (ℕ → ℤ) → ℤ → ℕ
  | [], _, _ => 0
  | c :: cs, e, j => max (S.T c (j - e 0)) (mxl cs (fun i => e (i + 1)) j)

def massL (cs : List ℕ) (d : ℕ) (e : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range 768, (max (if D.z then S.T0 j else 0) (mxl S cs e j) - S.M D d j)

def Gsum : List ℕ → ℕ → (ℕ → ℤ) → ℕ → ℕ
  | [], _, _, _ => 0
  | c :: cs, bt, e, d => S.G D c d (!Nat.beq (bt % 2) 0) (e 0) + Gsum cs (bt / 2) (fun i => e (i + 1)) d

/-- The positions with the centre mate at 0 in front. -/
def pe (z : Bool) (e : ℕ → ℤ) : ℕ → ℤ := if z then fun i => match i with | 0 => 0 | i + 1 => e i else e

def Xs (z : Bool) (e : ℕ → ℤ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => S.X (pe z e i - pe z e j) + Xs z e o

/-- The bound at all grid points next to `δ`, with one mixture of two matchings and one choice of the branches. -/
def Concl (ds cs : List ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ mi ∈ D.mats, ∃ mj ∈ D.mats, ∃ w ≤ 4, ∃ bt : ℕ, ∀ d ∈ ds, ∀ e : ℕ → ℤ, (∀ k < cs.length, |(e k : ℝ) - δ k| < 1) →
    4 * (S.massL D cs d e + 768 * Gsum D S cs bt e d + S.cst D d) + 768 * (w * Xs S D.z e mi.1 + (4 - w) * Xs S D.z e mj.1) ≤
      4 * D.cap + (w * mi.2 + (4 - w) * mj.2)

end Sem

end AngleTables
