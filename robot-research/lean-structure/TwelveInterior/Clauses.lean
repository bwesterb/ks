import TwelveInterior.Facts
import TwelveInterior.Rup

/-!
# The clauses about eleven interior rays (math-model 047, sections 2 to 5): definitions

Statements about eleven rays, coded as numbers; clauses of such statements; a test `okAx` that recognises
clauses that hold in every `World`.  Everything is computed by the kernel.
-/

namespace TwelveInterior

/-! ### Statements and their codes -/

/-- `x ⟂ y`. -/
def Perp (p : ℕ → ℝ × ℝ) (x y : ℕ) : Prop := dot (vec (p x)) (vec (p y)) = 0
/-- `vᵢ(x) = vᵢ(y)`. -/
def Eqv (p : ℕ → ℝ × ℝ) (i x y : ℕ) : Prop := val i (p x) = val i (p y)
/-- `vᵢ(x) ≤ vᵢ(y)`. -/
def Leq (p : ℕ → ℝ × ℝ) (i x y : ℕ) : Prop := val i (p x) ≤ val i (p y)
/-- `x y` is a side edge; its label is the exclusive or of the octants. -/
def Edge (c : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (x y : ℕ) : Prop := Perp p x y ∧ Eqv p (c x ^^^ c y) x y

/-- The code of a statement: the kind `k` and four numbers less than 16. -/
def cod (k a b c d : ℕ) : ℕ := k + 16 * (a + 16 * (b + 16 * (c + 16 * d)))

/-- What a code says. -/
def Hold (c : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  let u := n / 16 % 16; let v := n / 256 % 16; let w := n / 4096 % 16; let z := n / 65536 % 16
  match n % 16 with
  | 0 => Perp p u v
  | 1 => Edge c p u v
  | 2 => Eqv p u v w
  | 3 => Leq p u v w
  | 4 => Perp p u v ∧ Perp p u w ∧ Perp p v w
  | 5 => Edge c p v w ∧ Eqv p (c v ^^^ c w) u v
  | 6 => Edge c p u v ∧ Edge c p w z ∧ Eqv p (c u ^^^ c v) u w
  | _ => False

/-- The octants, two bits each. -/
def oc (C x : ℕ) : ℕ := Nat.land (Nat.shiftRight C (2 * x)) 3

def cP (x y : ℕ) : ℕ := bif Nat.blt x y then cod 0 x y 0 0 else cod 0 y x 0 0
def cD (x y : ℕ) : ℕ := bif Nat.blt x y then cod 1 x y 0 0 else cod 1 y x 0 0
def cQ (i x y : ℕ) : ℕ := bif Nat.blt x y then cod 2 i x y 0 else cod 2 i y x 0
def cL (i x y : ℕ) : ℕ := cod 3 i x y 0

/-- The label of the pair `x, y`. -/
def lab (C x y : ℕ) : ℕ := Nat.xor (oc C x) (oc C y)

/-- `lᵢ(x) ≤ lᵢ(y)` for `x`, `y` in one octant. -/
def cLe (C i x y : ℕ) : ℕ := bif pos (oc C x) i then cL i x y else cL i y x

/-! ### Linear certificates (section 5) -/

/-- Rows: `q i x y` is `vᵢ(x) - vᵢ(y)`; `e true x y`, `e false x y` are the two exponents `u`, `w` of
equation (3) for `x ⟂ y`. -/
inductive Row
  | q (i x y : ℕ)
  | e (b : Bool) (x y : ℕ)

/-- `lᵢ = α log|s| + β log|t|`: the number `α`. -/
def al (i : ℕ) : ℤ := bif i == 1 then 1 else bif i == 2 then 0 else -1
/-- The number `β`. -/
def be (i : ℕ) : ℤ := bif i == 1 then -1 else bif i == 2 then 1 else 0

/-- The coefficient of the ray `v` in a row; `f = al` or `f = be`. -/
def Row.coef (C : ℕ) (f : ℕ → ℤ) (v : ℕ) : Row → ℤ
  | .q i x y => (bif v == x then (bif pos (oc C x) i then f i else -f i) else 0) -
      (bif v == y then (bif pos (oc C y) i then f i else -f i) else 0)
  | .e b x y =>
    let j := cyc (lab C x y)
    let g := bif b then f j else -f (cyc j)
    (bif v == x then g else 0) + (bif v == y then g else 0)

/-- The statement that a row uses. -/
def Row.code : Row → ℕ
  | .q i x y => cQ i x y
  | .e _ x y => cP x y

/-- Numbers less than 11, different, labels 1 to 3. -/
def Row.good (C : ℕ) : Row → Bool
  | .q i x y => Nat.blt x 11 && Nat.blt y 11 && Nat.blt i 4 && Nat.blt 0 i && Nat.ble (oc C x) 3
  | .e _ x y => Nat.blt x 11 && Nat.blt y 11

/-- The sum of the coefficients. -/
def total (C : ℕ) (f : ℕ → ℤ) (v : ℕ) : List (ℤ × Row) → ℤ
  | [] => 0
  | (m, r) :: l => m * r.coef C f v + total C f v l

/-- Factors of the strict rows are not negative. -/
def signs : List (ℤ × Row) → Bool
  | [] => true
  | (m, r) :: l => (match r with | .q _ _ _ => true | .e _ _ _ => decide (0 ≤ m)) && signs l

/-- A strict row with a positive factor. -/
def strict : List (ℤ × Row) → Bool
  | [] => false
  | (m, r) :: l => (match r with | .q _ _ _ => false | .e _ _ _ => decide (0 < m)) || strict l

/-- The sum is identically zero: all coefficients of the eleven rays. -/
def zeros (C : ℕ) (l : List (ℤ × Row)) : ℕ → Bool
  | 0 => true
  | v + 1 => (total C al v l == 0) && (total C be v l == 0) && zeros C l v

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

/-- The row "exponent `b` of `x y` minus exponent `b'` of `x' y'`". -/
def addDiff (m : ℤ) (b : Bool) (x y : ℕ) (b' : Bool) (x' y' : ℕ) (C : ℕ) (f : ℕ → ℤ) (v : ℕ) : ℤ :=
  m * ((Row.e b x y).coef C f v - (Row.e b' x' y').coef C f v)

def zeros' (C : ℕ) (g : (ℕ → ℤ) → ℕ → ℤ) (l : List (ℤ × Row)) : ℕ → Bool
  | 0 => true
  | v + 1 => (total C al v l + g al v == 0) && (total C be v l + g be v == 0) && zeros' C g l v

def goods (C : ℕ) : List (ℤ × Row) → Bool
  | [] => true
  | (_, r) :: l => r.good C && goods C l

def lt11 (x : ℕ) : Bool := Nat.blt x 11
def is3 (i : ℕ) : Bool := Nat.blt 0 i && Nat.blt i 4
/-- not equal -/
def ne' (x y : ℕ) : Bool := Nat.blt x y || Nat.blt y x

/-- The conditions under which the clause is meant. -/
def Desc.good (C : ℕ) : Desc → Bool
  | .tot i x y | .q1 i x y | .q2 i x y | .q3 i x y => is3 i && lt11 x && lt11 y
  | .tr i x y z => is3 i && lt11 x && lt11 y && lt11 z
  | .g1 _ x y | .d1 x y | .d2 x y | .d3 x y => lt11 x && lt11 y && ne' (oc C x) (oc C y)
  | .g2 a b e f => lt11 a && lt11 b && lt11 e && lt11 f && ne' a b && ne' e f
  | .g4 i x y z => is3 i && lt11 x && lt11 y && lt11 z && ne' x y && (pos (oc C x) i == pos (oc C y) i)
  | .g5a i j x y => is3 i && is3 j && ne' i j && lt11 x && lt11 y && ne' x y && Nat.beq (oc C x) (oc C y)
  | .g5b i j k x y => is3 i && is3 j && is3 k && ne' i j && ne' i k && ne' j k && lt11 x && lt11 y &&
      Nat.beq (oc C x) (oc C y)
  | .g5c x y => lt11 x && lt11 y && ne' x y && Nat.beq (oc C x) (oc C y)
  | .sym x y => Nat.blt x y && lt11 y && Nat.beq (oc C x) (oc C y)
  | .t1 x y z | .t2 x y z | .t3 x y z | .m1 x y z | .m2 x y z => lt11 x && lt11 y && lt11 z
  | .o1 y z u w | .o2 y z u w | .o3 y z u w => lt11 y && lt11 z && lt11 u && lt11 w
  | .lin l => goods C l && signs l && strict l && zeros C l 11
  | .comp b x y b' x' y' m₁ l₁ m₂ l₂ => lt11 x && lt11 y && lt11 x' && lt11 y' && goods C l₁ && goods C l₂ &&
      signs l₁ && signs l₂ && strict l₁ && decide (0 ≤ m₁) && decide (0 ≤ m₂) &&
      (strict l₂ || decide (0 < m₂)) &&
      zeros' C (fun f v => addDiff m₁ b x y b' x' y' C f v) l₁ 11 &&
      zeros' C (fun f v => addDiff m₂ (!b) x y (!b') x' y' C f v) l₂ 11

/-- The literals: `2 n` says that the statement with code `n` holds, `2 n + 1` that it does not. -/
def negs (l : List (ℤ × Row)) : List ℕ := l.map fun a => 2 * a.2.code + 1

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

/-! ### The obstacles of section 3 -/

/-- An obstacle: it applies to the choice `(a, S)` if `I ⊆ S`, `O ∩ S = ∅`, and for the label `l`:
`l = 0`, or `l = 1, 2, 3` is not `a`, or `l = 4 + a`.  Then the statement `n` prevents the colouring. -/
structure Cand where
  l : ℕ
  I : ℕ
  O : ℕ
  n : ℕ
deriving DecidableEq, Repr, Inhabited

def bit (x : ℕ) : ℕ := Nat.shiftLeft 1 x

/-- The numbers `x < y`. -/
def pairs : List (ℕ × ℕ) := (List.range 11).flatMap fun y => (List.range y).map fun x => (x, y)

/-- **All obstacles**: a right angle in `S`; a side edge of label `a` missed; two rays of a plane to be 0 at
a right angle; a base missed; a ray to be 0 and 1; two rays to be 1 at a right angle. -/
def cands (C : ℕ) : List Cand :=
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    [⟨0, (bit e.1 ||| bit e.2), 0, cod 0 e.1 e.2 0 0⟩, ⟨4 + lab C e.1 e.2, 0, (bit e.1 ||| bit e.2), cod 1 e.1 e.2 0 0⟩]) ++
  pairs.flatMap (fun e => ([1, 2, 3].filter fun i => pos (oc C e.1) i != pos (oc C e.2) i).map fun i =>
    ⟨i, (bit e.1 ||| bit e.2), 0, cod 2 i e.1 e.2 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    ((List.range 11).filter fun z => Nat.blt e.2 z && ne' (oc C e.1) (oc C z) && ne' (oc C e.2) (oc C z)).map
      fun z => ⟨0, 0, (bit e.1 ||| bit e.2 ||| bit z), cod 4 e.1 e.2 z 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    ((List.range 11).filter fun x => ne' x e.1 && ne' x e.2 &&
      (pos (oc C x) (lab C e.1 e.2) == pos (oc C e.1) (lab C e.1 e.2))).map
      fun x => ⟨lab C e.1 e.2, bit x, (bit e.1 ||| bit e.2), cod 5 x e.1 e.2 0⟩) ++
  (pairs.filter fun e => ne' (oc C e.1) (oc C e.2)).flatMap (fun e =>
    (pairs.filter fun f => Nat.blt e.1 f.1 && ne' (oc C f.1) (oc C f.2) && Nat.beq (lab C e.1 e.2) (lab C f.1 f.2) &&
      (pos (oc C f.1) (lab C e.1 e.2) != pos (oc C e.1) (lab C e.1 e.2))).map
      fun f => ⟨lab C e.1 e.2, 0, (bit e.1 ||| bit e.2 ||| (bit f.1 ||| bit f.2)), cod 6 e.1 e.2 f.1 f.2⟩)

/-- Does the obstacle apply to `(a, S)`? -/
def Cand.applies (a S : ℕ) (d : Cand) : Bool :=
  (bif Nat.beq d.l 0 then true else bif Nat.blt d.l 4 then ne' d.l a else Nat.beq d.l (4 + a)) &&
    Nat.beq (Nat.land S d.I) d.I && Nat.beq (Nat.land S d.O) 0

/-! ### Variables: the numbers of the statements in one instance -/

/-- A binary tree of numbers. -/
inductive Tb
  | leaf (v : ℕ)
  | node (l r : Tb)

/-- Walk down by the bits of `k`. -/
def Tb.get : Tb → ℕ → ℕ
  | .leaf v, _ => v
  | .node l r, k => bif Nat.beq (Nat.mod k 2) 0 then l.get (Nat.div k 2) else r.get (Nat.div k 2)

/-- An instance: octants, number of variables, `2 ^ n`, codes of the variables, obstacles (with the number of
the variable in the place of the code). -/
structure Inst where
  C : ℕ
  n : ℕ
  tab : Tb
  obs : List Cand

/-- The obstacles of the instance are all obstacles. -/
def Inst.okObs (I : Inst) : Bool :=
  decide (I.obs.map (fun d => { d with n := I.tab.get d.n }) = cands I.C) && I.obs.all fun d => Nat.blt d.n I.n

/-- The code of a literal `l < 2 n`. -/
def Inst.litCode (I : Inst) (l : ℕ) : ℕ :=
  bif Nat.blt l I.n then 2 * I.tab.get l else 2 * I.tab.get (Nat.sub l I.n) + 1

def maskOf : List ℕ → ℕ
  | [] => 0
  | l :: ls => Nat.lor (bit l) (maskOf ls)

def beqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: l, b :: m => Nat.beq a b && beqL l m
  | _, _ => false

/-- The test for a small clause `A`; `ls`: the literals of its description as numbers of the instance. -/
def Inst.okAx (I : Inst) (d : Desc) (ls : List ℕ) (A : ℕ) : Bool :=
  d.good I.C && beqL (ls.map I.litCode) (d.lits I.C) && ls.all (fun l => Nat.blt l (2 * I.n)) &&
    Nat.beq (maskOf ls) A

/-- The clause of the choice `(a, S)`: one of the obstacles that apply holds. -/
def rowMask (a S : ℕ) : List Cand → ℕ
  | [] => 0
  | d :: l => bif d.applies a S then Nat.lor (bit d.n) (rowMask a S l) else rowMask a S l

end TwelveInterior
