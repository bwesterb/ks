import AngleTables.Sound

/-!
# The checker of `AngleTables`, extended

Adapted from `AngleTables.Checker` (grid of 768 steps for 180 degrees, 042c); the fixed blockers and the tangents of the deductions are those of
`ManyMates.Checker` (040d, grid of 384 steps).  A shared ray with
* `a` centre mates in its first base, at 0 and 90 degrees, and one in the second base if `sd > 0`: at the second base `d` (`sd = 1`) or at
  `d + 384` (`sd = 2`);
* moving blockers, all with the multiplicity `mul` (1: private rays, 2: centres), each with its own strength;
* if `ded`: two more branches of the penalty of a moving blocker, with a tangent of the deduction `820 mul (X₁ - X₂)²`.
Nothing about the stream is assumed.
-/

namespace FivePrices

open AngleTables

/-- Positions of the fixed blockers. -/
def fpt (a sd d : ℕ) : List ℕ :=
  (if 1 ≤ a then [0] else []) ++ (if 2 ≤ a then [384] else []) ++ if sd = 0 then [] else [d + 384 * (sd - 1)]

/-- The number of the fixed blockers. -/
def nf (a sd : ℕ) : ℕ := (if 1 ≤ a then 1 else 0) + (if 2 ≤ a then 1 else 0) + if sd = 0 then 0 else 1

theorem fpt_length (a sd d : ℕ) : (fpt a sd d).length = nf a sd := by
  unfold fpt nf; split_ifs <;> simp

/-- What the program works with: packed tables.  `cls`: the table of the strength for each class. -/
structure Dat where
  a : ℕ
  sd : ℕ
  ded : Bool
  mul : ℕ
  H1 : ℕ
  H2 : ℕ
  R : ℕ
  K22 : ℕ
  TZ : ℕ
  LT : ℕ
  FT : ℕ
  JT : ℕ
  JS : ℕ
  JP : ℕ
  JQ : ℕ
  XL : List ℕ
  cls : List ℕ
  mats : List (List (ℕ × ℕ) × ℕ)
  cap : ℕ
  win : List (ℕ × ℕ × ℕ)

def constN (D : Dat) (d : ℕ) : ℕ := 768 * (lane D.JS d + nf D.a D.sd * (lane D.FT d + lane D.JT d))

/-- The strongest fixed blocker. -/
def fixP (D : Dat) (l : List ℕ) : ℕ := l.foldr (fun p x => pmax D.H1 (rot D.R D.TZ p) x) 0

/-- The four branches: penalty from the first or the second base, without or with the deductions. -/
def gTab (D : Dat) (d v : ℕ) : ℕ :=
  if D.ded && Nat.ble 2 v then
    if Nat.beq v 2 then D.FT % D.R + D.mul * (D.JP % D.R + rot D.R D.JQ d) else rot D.R D.FT d + D.mul * (D.JQ % D.R + rot D.R D.JP d)
  else (if Nat.beq (v % 2) 0 then D.FT % D.R else rot D.R D.FT d) + D.mul * (D.JT % D.R + rot D.R D.JT d)

/-- The second base, the constant part, for each class and branch the maxima over the windows. -/
abbrev DE := ℕ × ℕ × List (List (List ℕ))

def clsLoop (D : Dat) (mask d MV : ℕ) : List ℕ → (List (List (List ℕ)) → Bool) → Bool
  | [], K => K []
  | TT :: r, K => force D.H1 fun H => force D.R fun R => sfold H R TT MV mask 768 0 fun S =>
      allLevels D.H2 8 ((S + 768 * gTab D d 0) * (D.R + 1)) fun l0 =>
      allLevels D.H2 8 ((S + 768 * gTab D d 1) * (D.R + 1)) fun l1 =>
        if D.ded then
          allLevels D.H2 8 ((S + 768 * gTab D d 2) * (D.R + 1)) fun l2 =>
          allLevels D.H2 8 ((S + 768 * gTab D d 3) * (D.R + 1)) fun l3 => clsLoop D mask d MV r fun W => K ([l0, l1, l2, l3] :: W)
        else clsLoop D mask d MV r fun W => K ([l0, l1, l0, l1] :: W)

def mTab (D : Dat) (d : ℕ) : ℕ := pmin D.H1 (D.LT % D.R) (rot D.R D.LT d)

/-- The lanes from which the price is made (no property of them is used). -/
def tops (D : Dat) (M FX mode : ℕ) (b : Box) : List ℕ :=
  psub D.H1 FX M :: b.map fun x =>
    let TT := D.cls.getD x.1 0
    let f := fun i => rot D.R TT ((x.2.1 + i * 2 ^ x.2.2 / 4) % 768)
    psub D.H1 (if Nat.ble mode 1 then rot D.R TT ((x.2.1 + 2 ^ x.2.2 / 2) % 768)
      else pmax D.H1 (f 0) (pmax D.H1 (f 1) (pmax D.H1 (f 2) (pmax D.H1 (f 3) (f 4))))) M

def mkDE (D : Dat) (b : Box) (mode mask d : ℕ) (K : DE → Bool) : Bool :=
  force (mTab D d) fun M => force (fixP D (fpt D.a D.sd d)) fun FX => foldv D.H1 (tops D M FX mode b) 0 0 fun p q =>
    force ((if Nat.beq mode 1 then (p + q) >>> 1 else q) &&& D.K22) fun v => force (M + v) fun MV =>
      force (v % 4294967295 + psub D.H1 FX MV % 4294967295 + constN D d) fun V =>
        clsLoop D mask d MV D.cls fun W => K (d, V, W)

def mkAll (D : Dat) (b : Box) (mode mask : ℕ) : List ℕ → (List DE → Bool) → Bool
  | [], K => K []
  | d :: ds, K => mkDE D b mode mask d fun x => mkAll D b mode mask ds fun l => K (x :: l)

/-- The entry of a class, a branch, a window. -/
def ent (W : List (List (List ℕ))) (c v e lo : ℕ) : ℕ := lk ((W.getD c []).getD v []) e lo

/-- The best of the four branches, for each moving blocker: digits to the base 4 (no property of them is used). -/
def bits (es : List DE) : Box → ℕ
  | [] => 0
  | (c, lo, e) :: b =>
      force ((es.map fun x => ent x.2.2 c 0 e lo).sum) fun s0 => force ((es.map fun x => ent x.2.2 c 1 e lo).sum) fun s1 =>
      force ((es.map fun x => ent x.2.2 c 2 e lo).sum) fun s2 => force ((es.map fun x => ent x.2.2 c 3 e lo).sum) fun s3 =>
      (if Nat.ble (min s0 s1) (min s2 s3) then (if Nat.ble s0 s1 then 0 else 1) else if Nat.ble s2 s3 then 2 else 3) + 4 * bits es b

def sumW (W : List (List (List ℕ))) : Box → ℕ → ℕ
  | [], _ => 0
  | (c, lo, e) :: b, bt => ent W c (bt % 4) e lo + sumW W b (bt / 4)

def pts (F : List ℕ) (b : Box) : List (ℕ × ℕ × ℕ) :=
  F.map (fun p => (p, p, 0)) ++ b.map fun x => (x.2.1, x.2.1 + 2 ^ x.2.2, x.2.2)

/-- A leaf decided by the maxima over the windows; the reward is the mixture of the matchings `mi` (weight `w/4`) and `mj`. -/
def coarse (D : Dat) (es : List DE) (b : Box) (bt w : ℕ) (mi mj : List (ℕ × ℕ) × ℕ) : Bool :=
  es.all fun x =>
    Nat.ble (4 * (x.2.1 + sumW x.2.2 b bt) + 768 * (w * xsum D.XL (pts (fpt D.a D.sd x.1) b) mi.1 + (4 - w) * xsum D.XL (pts (fpt D.a D.sd x.1) b) mj.1))
      (4 * D.cap + (w * mi.2 + (4 - w) * mj.2))

/-- All grid points of a small box, one by one. -/
def fine (D : Dat) (x : DE) (w : ℕ) (mi mj : List (ℕ × ℕ) × ℕ) : Box → ℕ → ℕ → List ℕ → Bool
  | [], _, acc, P => Nat.ble (4 * acc + 768 * (w * xpt D.XL P mi.1 + (4 - w) * xpt D.XL P mj.1))
      (4 * D.cap + (w * mi.2 + (4 - w) * mj.2))
  | (c, lo, e) :: b, bt, acc, P => (List.range (2 ^ e + 1)).all fun i => force (lo + i) fun p =>
      force (acc + ent x.2.2 c (bt % 4) 8 p) fun a => fine D x w mi mj b (bt / 4) a (P ++ [p])

/-- A leaf.  `o`: the two matchings and the weight, `(8 i + w) + 256 j`. -/
def leafOK (D : Dat) (es : List DE) (b : Box) (o : ℕ) : Bool :=
  boxOK b && force (bits es b) fun bt => force (o % 8) fun w =>
    match D.mats.drop (o % 256 / 8), D.mats.drop (o / 256) with
    | mi :: _, mj :: _ => Nat.ble w 4 && (coarse D es b bt w mi mj ||
        (small b && es.all fun x => fine D x w mi mj b bt x.2.1 (fpt D.a D.sd x.1)))
    | _, _ => false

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

/-! ### What it means -/

/-- The tables behind the packed ones. -/
structure Sem where
  T : ℕ → ℤ → ℕ
  T0 : ℤ → ℕ
  L : ℤ → ℕ
  F : ℤ → ℕ
  J : ℤ → ℕ
  Js : ℤ → ℕ
  P : ℤ → ℕ
  Q : ℤ → ℕ
  X : ℤ → ℕ

structure DatOK (D : Dat) (S : Sem) : Prop where
  H1 : D.H1 = hi31 768
  H2 : D.H2 = hi31 1536
  R : D.R = BB ^ 768
  K22 : D.K22 = pk 768 fun _ => 4194303
  TZ : D.TZ = pk2 S.T0
  LT : D.LT = pk2 S.L
  FT : D.FT = pk2 S.F
  JT : D.JT = pk2 S.J
  JS : D.JS = pk2 S.Js
  JP : D.JP = pk2 S.P
  JQ : D.JQ = pk2 S.Q
  XL : Lev 3072 (fun i => S.X i) D.XL
  XLl : D.XL.length = 9
  cls : ∀ c < D.cls.length, D.cls.getD c 0 = pk2 (S.T c)
  tT : ∀ c < D.cls.length, Tame (S.T c) 8388608
  sT : ∀ c < D.cls.length, ∑ j ∈ Finset.range 768, (S.T c j - 4194304) < 1800000000
  mu : D.mul ≤ 2
  tT0 : Tame S.T0 8388608
  tL : Tame S.L 8388608
  Ll : ∀ k, 4194304 ≤ S.L k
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

def G (d v : ℕ) (a : ℤ) : ℕ :=
  if (D.ded && Nat.ble 2 v) = true then
    if Nat.beq v 2 = true then S.F a + D.mul * (S.P a + S.Q (a - d)) else S.F (a - d) + D.mul * (S.Q a + S.P (a - d))
  else (if Nat.beq (v % 2) 0 = true then S.F a else S.F (a - d)) + D.mul * (S.J a + S.J (a - d))

def cst (d : ℕ) : ℕ := 768 * (S.Js d + nf D.a D.sd * (S.F d + S.J d))

/-- The strongest of the moving blockers. -/
def mxl : List ℕ → (ℕ → ℤ) → ℤ → ℕ
  | [], _, _ => 0
  | c :: cs, e, j => max (S.T c (j - e 0)) (mxl cs (fun i => e (i + 1)) j)

/-- The strongest of the fixed blockers. -/
def fxl (l : List ℕ) (j : ℤ) : ℕ := l.foldr (fun p x => max (S.T0 (j - p)) x) 0

def massL (cs : List ℕ) (d : ℕ) (e : ℕ → ℤ) : ℕ :=
  ∑ j ∈ Finset.range 768, (max (S.fxl (fpt D.a D.sd d) j) (mxl S cs e j) - S.M d j)

def Gsum : List ℕ → ℕ → (ℕ → ℤ) → ℕ → ℕ
  | [], _, _, _ => 0
  | _ :: cs, bt, e, d => S.G D d (bt % 4) (e 0) + Gsum cs (bt / 4) (fun i => e (i + 1)) d

/-- The positions, with the fixed blockers in front. -/
def pe (F : List ℕ) (e : ℕ → ℤ) (i : ℕ) : ℤ := if i < F.length then ((F.getD i 0 : ℕ) : ℤ) else e (i - F.length)

def Xs (F : List ℕ) (e : ℕ → ℤ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: o => S.X (pe F e i - pe F e j) + Xs F e o

/-- The bound at all grid points next to `δ`, with one mixture of two matchings and one choice of the branches. -/
def Concl (ds cs : List ℕ) (δ : ℕ → ℝ) : Prop :=
  ∃ mi ∈ D.mats, ∃ mj ∈ D.mats, ∃ w ≤ 4, ∃ bt : ℕ, ∀ d ∈ ds, ∀ e : ℕ → ℤ, (∀ k < cs.length, |(e k : ℝ) - δ k| < 1) →
    4 * (S.massL D cs d e + 768 * Gsum D S cs bt e d + S.cst D d) +
        768 * (w * Xs S (fpt D.a D.sd d) e mi.1 + (4 - w) * Xs S (fpt D.a D.sd d) e mj.1) ≤
      4 * D.cap + (w * mi.2 + (4 - w) * mj.2)

end Sem

end FivePrices
