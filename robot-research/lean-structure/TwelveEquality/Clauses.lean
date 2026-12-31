import TwelveEquality.Completion
import TwelveInterior.Sound

/-!
# The clauses about twelve interior rays (math-model 047b): definitions

As `TwelveInterior/Clauses.lean` (codes, rows and obstacles are used from there), now with twelve rays and four
new kinds of clauses: `chain`, a contradiction from several comparisons of the exponents; `used`, every ray lies in a base of three interior rays or on a side edge; `imp`, an equality of
`vᵢ` that follows from others by linear algebra; `known`, a set of
right angles and equalities of `vᵢ` that forces the coordinates of one of the two systems (section 3).
-/

namespace TwelveEquality

open TwelveInterior (Row Cand Inst Perp Eqv Leq Edge cod Hold oc cP cD cQ cL lab cLe al be cyc pos total signs strict
  zeros addDiff zeros' is3 ne' negs bit maskOf beqL rowMask)

/-- Numbers less than 12, labels 1 to 3. -/
def rowGood : Row → Bool
  | .q i x y => Nat.blt x 12 && Nat.blt y 12 && Nat.blt i 4 && Nat.blt 0 i
  | .e _ x y => Nat.blt x 12 && Nat.blt y 12

def goods : List (ℤ × Row) → Bool
  | [] => true
  | (_, r) :: l => rowGood r && goods l

def lt12 (x : ℕ) : Bool := Nat.blt x 12

/-! ### Certificates for the coordinates (section 3) -/

/-- Rows with factors. -/
def comb (F : List Row) (m : List ℤ) : List (ℤ × Row) := m.zip F

/-- All rows are equalities. -/
def onlyQ : List Row → Bool
  | [] => true
  | .q _ _ _ :: l => onlyQ l
  | .e _ _ _ :: _ => false

/-- The coordinates of one ray: `ks log|s| + Σ ms F + cs u = 0` and `kt log|t| + Σ mt F + ct u = 0`, where
`u = -log 2`; `a`, `b`: then `|s| = √2 ^ (a - 2)`, `|t| = √2 ^ (b - 2)`; the ray is the ray number `z` of the list. -/
structure Co where
  ks : ℤ
  cs : ℤ
  ms : List ℤ
  kt : ℤ
  ct : ℤ
  mt : List ℤ
  a : ℕ
  b : ℕ
  z : ℕ

/-- `√2 ^ k` -/
def pw : ℕ → Num
  | 0 => (1, 0)
  | 1 => (0, 1)
  | k + 2 => (2 * (pw k).1, 2 * (pw k).2)

def neg (z : Num) : Num := (-z.1, -z.2)

/-- `2 (1, s, t)` in the octant `q`. -/
def w3 (q a b : ℕ) (i : Fin 3) : Num := match i with
  | 0 => pw 2
  | 1 => bif Nat.beq q 0 || Nat.beq q 3 then pw a else neg (pw a)
  | 2 => bif Nat.beq q 0 || Nat.beq q 2 then pw b else neg (pw b)

/-- The six permutations. -/
def perm (k : ℕ) : Equiv.Perm (Fin 3) := match k with
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | _ => Equiv.swap 1 2 * Equiv.swap 0 1

/-- The sign number `i` of `g < 8`. -/
def sg (g : ℕ) (i : Fin 3) : Bool := g.testBit i

/-- The list: Conway-Kochen or Peres. -/
def theList (b : Bool) : List Ray := bif b then peres33 else ck31

/-- `z` is parallel to `w3 q a b` after the signed permutation. -/
def parOk (g : ℕ) (σ : ℕ) (q a b : ℕ) (z : Ray) : Bool :=
  let c := fun i : Fin 3 => bif sg g i then neg (w3 q a b (perm σ i)) else w3 q a b (perm σ i)
  let r := fun i : Fin 3 => z.at i
  let m := fun i j => isZ (addN (mulN (c i) (r j)) (neg (mulN (c j) (r i))))
  !isZ (r 0) && m 0 1 && m 0 2

/-- The test for one ray `v`. -/
def Co.ok (C : ℕ) (F : List Row) (L : Bool) (g σ x y v : ℕ) (d : Co) : Bool :=
  !(d.ks == 0) && !(d.kt == 0) &&
  zeros' C (fun f w => d.cs * (Row.e true x y).coef C f w + (bif w == v then d.ks * (bif f 1 == 1 then 1 else 0) else 0))
    (comb F d.ms) 12 &&
  zeros' C (fun f w => d.ct * (Row.e true x y).coef C f w + (bif w == v then d.kt * (bif f 1 == 1 then 0 else 1) else 0))
    (comb F d.mt) 12 &&
  2 * d.cs == ((d.a : ℤ) - 2) * d.ks && 2 * d.ct == ((d.b : ℤ) - 2) * d.kt &&
  (match (theList L)[d.z]? with | some z => parOk g σ (oc C v) d.a d.b z | none => false)

def Co.all (C : ℕ) (F : List Row) (L : Bool) (g σ x y : ℕ) : ℕ → List Co → Bool
  | v, [] => Nat.beq v 12
  | v, d :: l => d.ok C F L g σ x y v && Co.all C F L g σ x y (v + 1) l

/-! ### Chains of comparisons -/

/-- A comparison: the exponent `b` of `x ⟂ y` is at most the exponent `b'` of `x' ⟂ y'`. -/
structure Df where
  b : Bool
  x : ℕ
  y : ℕ
  b' : Bool
  x' : ℕ
  y' : ℕ

/-- The comparison of the two other exponents, which follows as each pair has the sum law `exp + exp = 1`. -/
def Df.co (d : Df) : Df := ⟨!d.b', d.x', d.y', !d.b, d.x, d.y⟩
/-- The opposite comparison. -/
def Df.rev (d : Df) : Df := ⟨d.b', d.x', d.y', d.b, d.x, d.y⟩

/-- The comparisons with factors, as rows. -/
def expand : List ℤ → List Df → List (ℤ × Row)
  | m :: ms, d :: ds => bif m == 0 then expand ms ds else
      (m, .e d.b d.x d.y) :: (-m, .e d.b' d.x' d.y') :: expand ms ds
  | _, _ => []

/-- One step: the comparison `d` follows from the rows `l` and from the comparisons before (factors `dm`), as its
opposites (factors `n₁`, `n₂`) give a contradiction. -/
structure St where
  d : Df
  n₁ : ℤ
  n₂ : ℤ
  l : List (ℤ × Row)
  dm : List ℤ

def nonneg : List ℤ → Bool
  | [] => true
  | m :: l => decide (0 ≤ m) && nonneg l

def inL (l : List ℕ) (n : ℕ) : Bool := l.any fun m => Nat.beq m n

/-- The rows are used with the right signs and belong to the clause. -/
def rowsIn (fc : List ℕ) (l : List (ℤ × Row)) : Bool := goods l && signs l && l.all fun a => inL fc a.2.code

def Df.good (fc : List ℕ) (d : Df) : Bool :=
  lt12 d.x && lt12 d.y && lt12 d.x' && lt12 d.y' && inL fc (cP d.x d.y) && inL fc (cP d.x' d.y')

def St.ok (C : ℕ) (fc : List ℕ) (D : List Df) (s : St) : Bool :=
  rowsIn fc s.l && s.d.good fc && nonneg s.dm && decide (0 ≤ s.n₁) && decide (0 ≤ s.n₂) &&
  (strict s.l || decide (0 < s.n₁) || decide (0 < s.n₂)) &&
  zeros C (s.l ++ (expand [s.n₁, s.n₂] [s.d.rev, s.d.co.rev] ++ expand s.dm D)) 12

/-- All steps, and at the end a contradiction. -/
def chainOk (C : ℕ) (fc : List ℕ) : List Df → List St → List (ℤ × Row) → List ℤ → Bool
  | D, [], l, dm => rowsIn fc l && strict l && nonneg dm && zeros C (l ++ expand dm D) 12
  | D, s :: r, l, dm => s.ok C fc D && chainOk C fc (s.d :: s.d.co :: D) r l dm

/-! ### Clauses -/

/-- The small clauses and the certificates. -/
inductive Desc
  | tot (i x y : ℕ) | q1 (i x y : ℕ) | q2 (i x y : ℕ) | q3 (i x y : ℕ) | tr (i x y z : ℕ)
  | g1 (b : Bool) (x y : ℕ) | d1 (x y : ℕ) | d2 (x y : ℕ) | d3 (x y : ℕ)
  | g2 (a b e f : ℕ) | g4 (i x y z : ℕ) | g5a (i j x y : ℕ) | g5b (i j k x y : ℕ) | g5c (x y : ℕ)
  | sym (x y : ℕ) | t1 (x y z : ℕ) | t2 (x y z : ℕ) | t3 (x y z : ℕ) | m1 (x y z : ℕ) | m2 (x y z : ℕ)
  | o1 (y z u w : ℕ) | o2 (y z u w : ℕ) | o3 (y z u w : ℕ)
  | lin (l : List (ℤ × Row))
  | comp (b : Bool) (x y : ℕ) (b' : Bool) (x' y' : ℕ) (m₁ : ℤ) (l₁ : List (ℤ × Row)) (m₂ : ℤ)
      (l₂ : List (ℤ × Row))
  | chain (F : List Row) (r : List St) (l : List (ℤ × Row)) (dm : List ℤ)
  | used (x : ℕ)
  | imp (k : ℤ) (i x y : ℕ) (l : List (ℤ × Row))
  | known (L : Bool) (g σ x y : ℕ) (F : List Row) (d₀ : ℤ) (m₀ : List ℤ) (co : List Co)

/-- The conditions under which the clause is meant. -/
def Desc.good (C : ℕ) : Desc → Bool
  | .tot i x y | .q1 i x y | .q2 i x y | .q3 i x y => is3 i && lt12 x && lt12 y
  | .tr i x y z => is3 i && lt12 x && lt12 y && lt12 z
  | .g1 _ x y | .d1 x y | .d2 x y | .d3 x y => lt12 x && lt12 y && ne' (oc C x) (oc C y)
  | .g2 a b e f => lt12 a && lt12 b && lt12 e && lt12 f && ne' a b && ne' e f
  | .g4 i x y z => is3 i && lt12 x && lt12 y && lt12 z && ne' x y && (pos (oc C x) i == pos (oc C y) i)
  | .g5a i j x y => is3 i && is3 j && ne' i j && lt12 x && lt12 y && ne' x y && Nat.beq (oc C x) (oc C y)
  | .g5b i j k x y => is3 i && is3 j && is3 k && ne' i j && ne' i k && ne' j k && lt12 x && lt12 y &&
      Nat.beq (oc C x) (oc C y)
  | .g5c x y => lt12 x && lt12 y && ne' x y && Nat.beq (oc C x) (oc C y)
  | .sym x y => Nat.blt x y && lt12 y && Nat.beq (oc C x) (oc C y)
  | .t1 x y z | .t2 x y z | .t3 x y z | .m1 x y z | .m2 x y z => lt12 x && lt12 y && lt12 z
  | .o1 y z u w | .o2 y z u w | .o3 y z u w => lt12 y && lt12 z && lt12 u && lt12 w
  | .lin l => goods l && signs l && strict l && zeros C l 12
  | .comp b x y b' x' y' m₁ l₁ m₂ l₂ => lt12 x && lt12 y && lt12 x' && lt12 y' && goods l₁ && goods l₂ &&
      signs l₁ && signs l₂ && strict l₁ && decide (0 ≤ m₁) && decide (0 ≤ m₂) &&
      (strict l₂ || decide (0 < m₂)) &&
      zeros' C (fun f v => addDiff m₁ b x y b' x' y' C f v) l₁ 12 &&
      zeros' C (fun f v => addDiff m₂ (!b) x y (!b') x' y' C f v) l₂ 12
  | .chain F r l dm => chainOk C (F.map Row.code) [] r l dm
  | .used x => lt12 x
  | .imp k i x y l => !(k == 0) && is3 i && lt12 x && lt12 y && goods l && onlyQ (l.map (·.2)) &&
      zeros C ((k, .q i x y) :: l) 12
  | .known L g σ x y F d₀ m₀ co => lt12 x && lt12 y && F.all rowGood && onlyQ F && !(d₀ == 0) &&
      zeros' C (fun f v => addDiff d₀ true x y false x y C f v) (comb F m₀) 12 && Co.all C F L g σ x y 0 co

/-- The numbers `x < y`. -/
def pairs : List (ℕ × ℕ) := (List.range 12).flatMap fun y => (List.range y).map fun x => (x, y)

/-- **All obstacles**: a right angle in `S`; a side edge of label `a` missed; two rays of a plane to be 0 at
a right angle; a base missed; a ray to be 0 and 1; two rays to be 1 at a right angle. -/
def cands (C : ℕ) : List Cand :=
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    [⟨0, (bit e.1 ||| bit e.2), 0, cod 0 e.1 e.2 0 0⟩, ⟨4 + lab C e.1 e.2, 0, (bit e.1 ||| bit e.2), cod 1 e.1 e.2 0 0⟩]) ++
  pairs.flatMap (fun e => ([1, 2, 3].filter fun i => pos (oc C e.1) i != pos (oc C e.2) i).map fun i =>
    ⟨i, (bit e.1 ||| bit e.2), 0, cod 2 i e.1 e.2 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    ((List.range 12).filter fun z => Nat.blt e.2 z && ne' (oc C e.1) (oc C z) && ne' (oc C e.2) (oc C z)).map
      fun z => ⟨0, 0, (bit e.1 ||| bit e.2 ||| bit z), cod 4 e.1 e.2 z 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    ((List.range 12).filter fun x => ne' x e.1 && ne' x e.2 &&
      (pos (oc C x) (lab C e.1 e.2) == pos (oc C e.1) (lab C e.1 e.2))).map
      fun x => ⟨lab C e.1 e.2, bit x, (bit e.1 ||| bit e.2), cod 5 x e.1 e.2 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    (pairs.filter fun f => Nat.blt e.1 f.1 && ne' (oc C f.1) (oc C f.2) && Nat.beq (lab C e.1 e.2) (lab C f.1 f.2) &&
      (pos (oc C f.1) (lab C e.1 e.2) != pos (oc C e.1) (lab C e.1 e.2))).map
      fun f => ⟨lab C e.1 e.2, 0, (bit e.1 ||| bit e.2 ||| (bit f.1 ||| bit f.2)), cod 6 e.1 e.2 f.1 f.2⟩)

/-- The bases of three interior rays and the side edges with the ray `x`. -/
def usedLits (C x : ℕ) : List ℕ :=
  ((cands C).filter fun d => (Nat.beq (d.n % 16) 4 || Nat.beq (d.n % 16) 1) && !Nat.beq (Nat.land d.O (bit x)) 0).map
    fun d => 2 * d.n

/-- The literals: `2 n` says that the statement with code `n` holds, `2 n + 1` that it does not. -/
def Desc.lits (C : ℕ) : Desc → List ℕ
  | .tot i x y => [2 * cL i x y, 2 * cL i y x]
  | .q1 i x y => [2 * cQ i x y + 1, 2 * cL i x y]
  | .q2 i x y => [2 * cQ i x y + 1, 2 * cL i y x]
  | .q3 i x y => [2 * cQ i x y, 2 * cL i x y + 1, 2 * cL i y x + 1]
  | .tr i x y z => [2 * cL i x y + 1, 2 * cL i y z + 1, 2 * cL i x z]
  | .g1 b x y =>
    let j := cyc (lab C x y); let k := cyc j
    [2 * cP x y + 1, 2 * (bif b then (bif pos (oc C x) j then cL j y x else cL j x y)
      else (bif pos (oc C x) k then cL k x y else cL k y x)) + 1]
  | .d1 x y => [2 * cD x y + 1, 2 * cP x y]
  | .d2 x y => [2 * cD x y + 1, 2 * cQ (lab C x y) x y]
  | .d3 x y => [2 * cD x y, 2 * cP x y + 1, 2 * cQ (lab C x y) x y + 1]
  | .g2 a b e f => [2 * cP a e + 1, 2 * cP a f + 1, 2 * cP b e + 1, 2 * cP b f + 1]
  | .g4 i x y z => [2 * cQ i x y + 1, 2 * cP x z + 1, 2 * cP y z + 1]
  | .g5a i j x y => [2 * cQ i x y + 1, 2 * cQ j x y + 1]
  | .g5b i j k x y => [2 * cLe C i x y + 1, 2 * cLe C j x y + 1, 2 * cLe C k y x]
  | .g5c x y => [2 * cLe C 1 x y + 1, 2 * cLe C 2 x y + 1, 2 * cLe C 3 x y + 1]
  | .sym x y => [2 * cL 1 x y]
  | .t1 x y z => [2 * cod 4 x y z 0 + 1, 2 * cP x y]
  | .t2 x y z => [2 * cod 4 x y z 0 + 1, 2 * cP x z]
  | .t3 x y z => [2 * cod 4 x y z 0 + 1, 2 * cP y z]
  | .m1 x y z => [2 * cod 5 x y z 0 + 1, 2 * cD y z]
  | .m2 x y z => [2 * cod 5 x y z 0 + 1, 2 * cQ (lab C y z) x y]
  | .o1 y z u w => [2 * cod 6 y z u w + 1, 2 * cD y z]
  | .o2 y z u w => [2 * cod 6 y z u w + 1, 2 * cD u w]
  | .o3 y z u w => [2 * cod 6 y z u w + 1, 2 * cQ (lab C y z) y u]
  | .lin l => negs l
  | .comp _ x y _ x' y' _ l₁ _ l₂ => (2 * cP x y + 1) :: (2 * cP x' y' + 1) :: (negs l₁ ++ negs l₂)
  | .chain F _ _ _ => F.map fun r => 2 * r.code + 1
  | .used x => usedLits C x
  | .imp _ i x y l => 2 * cQ i x y :: negs l
  | .known _ _ _ x y F _ _ _ => (2 * cP x y + 1) :: F.map fun r => 2 * r.code + 1

/-- The obstacles of the instance are all obstacles. -/
def okObs (I : Inst) : Bool :=
  decide (I.obs.map (fun d => { d with n := I.tab.get d.n }) = cands I.C) && I.obs.all fun d => Nat.blt d.n I.n

/-- The test for a small clause `A`; `ls`: the literals of its description as numbers of the instance. -/
def okAx (I : Inst) (d : Desc) (ls : List ℕ) (A : ℕ) : Bool :=
  d.good I.C && beqL (ls.map I.litCode) (d.lits I.C) && ls.all (fun l => Nat.blt l (2 * I.n)) &&
    Nat.beq (maskOf ls) A

end TwelveEquality
