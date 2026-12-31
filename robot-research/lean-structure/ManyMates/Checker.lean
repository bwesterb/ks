import TangentTurns.Sound
import TurnsHarmonic.Round

/-!
# The checker for the centres with several fixed blockers

Adapted from `TangentTurns.Checker` (M43), from which everything that does not depend on the problem is taken: boxes, packed
tables, the 384 sums at once.  Changed: any list of fixed blockers, one of them moving with the second base; for each blocker
four branches of the penalty in place of two, the new ones with the tangents of the deductions of 040d; only centres; the
stream names the matching and the branches at a leaf.  Nothing about the stream is assumed.
-/

namespace ManyMates

open TurnsHarmonic
open TangentTurns (Gc gsum giant mkGc rot lev8 Lev8 Box wd foldv boxOK lk xsum xval boxCorners bad half ofL rowsOf startCls box0 pk2 Tame GcOK
  InB Good Srt cover period)

/-- Positions of the fixed blockers: `0`, `π/2` in the first base, and one at a mate of the second base `d`. -/
def fpt (a sd d : ℕ) : List ℕ :=
  (if 1 ≤ a then [0] else []) ++ (if 2 ≤ a then [192] else []) ++ if sd = 0 then [] else [d + 192 * (sd - 1)]

/-- The number of the fixed blockers. -/
def nf (a sd : ℕ) : ℕ := (if 1 ≤ a then 1 else 0) + (if 2 ≤ a then 1 else 0) + if sd = 0 then 0 else 1

theorem fpt_length (a sd d : ℕ) : (fpt a sd d).length = nf a sd := by
  unfold fpt nf; split_ifs <;> simp

/-- What the program works with: packed tables. -/
structure Dat where
  a : ℕ
  sd : ℕ
  ded : Bool
  H1 : ℕ
  H2 : ℕ
  R : ℕ
  K23 : ℕ
  TZ : ℕ
  LT : ℕ
  FT : ℕ
  JT : ℕ
  JS : ℕ
  JP : ℕ
  JQ : ℕ
  XL : List ℕ
  cls : List (ℕ × ℕ × ℕ)
  gc : Gc
  opts : List (List (ℕ × ℕ))
  cap : ℕ

def constN (D : Dat) (d : ℕ) : ℕ := 384 * (lane D.JS d + nf D.a D.sd * (lane D.FT d + lane D.JT d))

/-- The strongest fixed blocker. -/
def fixP (D : Dat) (l : List ℕ) : ℕ := l.foldr (fun p x => pmax D.H1 (rot D.R D.TZ p) x) 0

/-- The four branches: penalty from the first or the second base, without or with the deductions. -/
def gTab (D : Dat) (mul d v : ℕ) : ℕ :=
  if D.ded && Nat.beq mul 1 && Nat.ble 2 v then
    if Nat.beq v 2 then D.FT % D.R + (D.JP % D.R + rot D.R D.JQ d) else rot D.R D.FT d + (D.JQ % D.R + rot D.R D.JP d)
  else (if Nat.beq (v % 2) 0 then D.FT % D.R else rot D.R D.FT d) + mul * (D.JT % D.R + rot D.R D.JT d)

/-- The second base, the constant part, for each class and branch the maxima over the windows. -/
abbrev DE := ℕ × ℕ × List (List (List ℕ))

def clsLoop (D : Dat) (d MV : ℕ) : List (ℕ × ℕ × ℕ) → (List (List (List ℕ)) → Bool) → Bool
  | [], K => K []
  | (_, mul, TH) :: r, K => force (gsum D.gc TH MV) fun S => Nat.beq (Nat.land S D.gc.top) 0 &&
      lev8 D.H2 ((S + 384 * gTab D mul d 0) * (D.R + 1)) fun l0 =>
      lev8 D.H2 ((S + 384 * gTab D mul d 1) * (D.R + 1)) fun l1 =>
        if D.ded && Nat.beq mul 1 then
          lev8 D.H2 ((S + 384 * gTab D mul d 2) * (D.R + 1)) fun l2 =>
          lev8 D.H2 ((S + 384 * gTab D mul d 3) * (D.R + 1)) fun l3 => clsLoop D d MV r fun W => K ([l0, l1, l2, l3] :: W)
        else clsLoop D d MV r fun W => K ([l0, l1, l0, l1] :: W)

def mTab (D : Dat) (d : ℕ) : ℕ := pmin D.H1 (D.LT % D.R) (rot D.R D.LT d)

/-- The lanes from which the price is made (no property of them is used). -/
def tops (D : Dat) (M FX mode : ℕ) (b : Box) : List ℕ :=
  psub D.H1 FX M :: b.map fun x =>
    let TT := (D.cls.getD x.1 (0, 0, 0)).1
    let f := fun i => rot D.R TT ((x.2.1 + i * wd x.2.2 / 4) % 384)
    psub D.H1 (if Nat.ble mode 1 then rot D.R TT ((x.2.1 + wd x.2.2 / 2) % 384)
      else pmax D.H1 (f 0) (pmax D.H1 (f 1) (pmax D.H1 (f 2) (pmax D.H1 (f 3) (f 4))))) M

def mkDE (D : Dat) (b : Box) (mode d : ℕ) (K : DE → Bool) : Bool :=
  force (mTab D d) fun M => force (fixP D (fpt D.a D.sd d)) fun FX => foldv D.H1 (tops D M FX mode b) 0 0 fun p q =>
    force ((if Nat.beq mode 1 then (p + q) >>> 1 else q) &&& D.K23) fun v => force (M + v) fun MV =>
      force (v % 4294967295 + psub D.H1 FX MV % 4294967295 + constN D d) fun V =>
        clsLoop D d MV D.cls fun W => K (d, V, W)

def mkAll (D : Dat) (b : Box) (mode : ℕ) : List ℕ → (List DE → Bool) → Bool
  | [], K => K []
  | d :: ds, K => mkDE D b mode d fun x => mkAll D b mode ds fun l => K (x :: l)

/-- `bt`: the branches, digits to the base 4. -/
def sumW (W : List (List (List ℕ))) : Box → ℕ → ℕ
  | [], _ => 0
  | (c, lo, e) :: b, bt => lk ((W.getD c []).getD (bt % 4) []) e lo + sumW W b (bt / 4)

def pts (F : List ℕ) (b : Box) : List (ℕ × ℕ × ℕ) :=
  F.map (fun p => (p, p, 0)) ++ b.map fun x => (x.2.1, x.2.1 + wd x.2.2, x.2.2)

def okAt (D : Dat) (es : List DE) (b : Box) (o : List (ℕ × ℕ)) (bt : ℕ) : Bool :=
  boxOK b && force (D.cap + 6912000 * o.length) fun C => es.all fun x =>
    Nat.ble (x.2.1 + sumW x.2.2 b bt + 384 * xsum D.XL (pts (fpt D.a D.sd x.1) b) o) C

def leafOK (D : Dat) (es : List DE) (b : Box) (i bt : ℕ) : Bool :=
  Nat.blt i D.opts.length && okAt D es b (D.opts.getD i []) bt

/-- One matching and one choice of branches for all corners. -/
def cornOK (D : Dat) (es : List DE) (b : Box) (i bt : ℕ) : Bool :=
  Nat.blt i D.opts.length && (b.all fun x => Nat.beq x.2.2 1) && (boxCorners b).all fun p => okAt D es p (D.opts.getD i []) bt

def run (D : Dat) (ds : List ℕ) : ℕ → ℕ → List (List DE) → Box → (ℕ → List (List DE) → Bool) → Bool
  | 0, _, _, _, _ => false
  | f + 1, s, ps, b, K =>
      if bad b then K s ps else
      force (s % 256) fun t => force (s / 256) fun s =>
        if Nat.blt t 5 then
          run D ds f s ps (half false t b) fun s ps => run D ds f s ps (half true t b) K
        else if Nat.blt t 8 then
          mkAll D b (t - 5) ds fun e => run D ds f s (e :: ps) b K
        else force (s % 256) fun i => force (s / 256 % 256) fun bt => force (s / 65536) fun s =>
          if Nat.blt t 132 then
            match ps.drop (t - 8) with
            | [] => false
            | e :: _ => leafOK D e b i bt && K s ps
          else match ps.drop (t - 132) with
            | [] => false
            | e :: _ => cornOK D e b i bt && K s ps

def start (a sd : ℕ) (ded : Bool) (l0 lL lF lJ lS lP lQ lX : List ℕ) (cls : List (List ℕ × ℕ)) (opts : List (List (ℕ × ℕ)))
    (cap : ℕ) (K : Dat → Bool) : Bool :=
  force (hi31 384) fun H1 => force (hi31 768) fun H2 => force (4294967296 ^ 384) fun R =>
  force (pk 384 fun _ => 8388607) fun K23 => force (ofL l0) fun TZ => force (ofL lL) fun LT =>
  force (ofL lF) fun FT => force (ofL lJ) fun JT => force (ofL lS) fun JS => force (ofL lP) fun JP => force (ofL lQ) fun JQ =>
  force (hi31 1536) fun H4 => lev8 H4 (ofL (lX ++ lX)) fun XL => mkGc R fun g => startCls g R cls fun c =>
    K ⟨a, sd, ded, H1, H2, R, K23, TZ, LT, FT, JT, JS, JP, JQ, XL, c, g, opts, cap⟩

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
  P : ℤ → ℕ
  Q : ℤ → ℕ
  X : ℤ → ℕ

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
  JP : D.JP = pk2 S.P
  JQ : D.JQ = pk2 S.Q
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
  tP : Tame S.P 65536
  tQ : Tame S.Q 65536
  tX : Tame S.X 65536
  sd : D.sd ≤ 2

namespace Sem
variable (D : Dat) (S : Sem)

/-- The heights to beat. -/
def M (d : ℕ) (j : ℕ) : ℕ := min (S.L j) (S.L (j - d))

def G (c d v : ℕ) (a : ℤ) : ℕ :=
  if (D.ded && Nat.beq (S.mu c) 1 && Nat.ble 2 v) = true then
    if Nat.beq v 2 = true then S.F a + (S.P a + S.Q (a - d)) else S.F (a - d) + (S.Q a + S.P (a - d))
  else (if Nat.beq (v % 2) 0 = true then S.F a else S.F (a - d)) + S.mu c * (S.J a + S.J (a - d))

def cst (d : ℕ) : ℕ := 384 * (S.Js d + nf D.a D.sd * (S.F d + S.J d))

/-- The strongest of the moving blockers. -/
def mxl : List ℕ → (ℕ → ℤ) → ℤ → ℕ
  | [], _, _ => 0
  | c :: cs, e, j => max (S.T c (j - e 0)) (mxl cs (fun i => e (i + 1)) j)

/-- The strongest of the fixed blockers. -/
def fxl (l : List ℕ) (j : ℤ) : ℕ := l.foldr (fun p x => max (S.T0 (j - p)) x) 0

def massL (cs : List ℕ) (d : ℕ) (e : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range 384, (max (S.fxl (fpt D.a D.sd d) j) (mxl S cs e j) - S.M d j)

def Gsum : List ℕ → ℕ → (ℕ → ℤ) → ℕ → ℕ
  | [], _, _, _ => 0
  | c :: cs, bt, e, d => S.G D c d (bt % 4) (e 0) + Gsum cs (bt / 4) (fun i => e (i + 1)) d

/-- The positions, with the fixed blockers in front. -/
def pe (F : List ℕ) (e : ℕ → ℤ) (i : ℕ) : ℤ := if i < F.length then ((F.getD i 0 : ℕ) : ℤ) else e (i - F.length)

def Xs (F : List ℕ) (e : ℕ → ℤ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => S.X (pe F e i - pe F e j) + Xs F e o

/-- The bound at all grid points next to `δ`, with one matching and one choice of the branches. -/
def Concl (ds cs : List ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ o ∈ D.opts, ∃ bt : ℕ, ∀ d ∈ ds, ∀ e : ℕ → ℤ, (∀ k < cs.length, |(e k : ℝ) - δ k| < 1) →
    S.massL D cs d e + 384 * (Gsum D S cs bt e d + S.Xs (fpt D.a D.sd d) e o) + S.cst D d ≤ D.cap + 6912000 * o.length

end Sem

end ManyMates
