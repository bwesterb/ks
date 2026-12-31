import SevenAndThree.Statement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orders of signed log ratios (math-model 047d, with section 2 of 047): definitions and statements

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  `E` is Euclidean 3-space.  Coordinates are taken in any orthonormal frame `b`.  The coordinates are
named 0, 1, 2; for `i` the other two in cyclic order are `j = i + 1` and `k = i + 2`.  Octants are named 0 (all signs agree) and 1, 2, 3 (the coordinate 0, 1, 2 has the exceptional sign).
-/

open scoped InnerProductSpace
open TriangleRules

namespace SignedOrders

/-- An orthonormal frame. -/
abbrev Frame := OrthonormalBasis (Fin 3) ℝ E

/-- The coordinates of a ray in the frame. -/
noncomputable def co (b : Frame) (v : E) (a : Fin 3) : ℝ := ⟪b a, v⟫_ℝ

/-- **An interior ray**: no coordinate is zero. -/
def Interior (b : Frame) (v : E) : Prop := ∀ a, co b v a ≠ 0

/-- `lᵢ(v) = log |vⱼ / vₖ|`. -/
noncomputable def l (b : Frame) (i : Fin 3) (v : E) : ℝ := Real.log |co b v (i + 1) / co b v (i + 2)|

/-- `σᵢ(v)`, the sign of `vⱼ vₖ`, and `vᵢ = σᵢ lᵢ`. -/
noncomputable def sg (b : Frame) (i : Fin 3) (v : E) : ℝ := SignType.sign (co b v (i + 1) * co b v (i + 2))
noncomputable def vv (b : Frame) (i : Fin 3) (v : E) : ℝ := sg b i v * l b i v

/-- The sign of coordinate `a` in octant `c`. -/
def sgn (c : Fin 4) (a : Fin 3) : ℤ := if c.val = a.val + 1 then -1 else 1

/-- The ray (not the vector) is in octant `c`. -/
def InOctant (b : Frame) (v : E) (c : Fin 4) : Prop := ∃ s : ℝ, ∀ a, 0 < s * (sgn c a * co b v a)

/-- `i` is the **exceptional coordinate** of the pair: the product of the coordinates at `i` has one sign, those at `j` and `k` the other. -/
def Exc (b : Frame) (i : Fin 3) (x y : E) : Prop := co b x i * co b y i * (co b x (i + 1) * co b y (i + 1)) < 0 ∧ co b x i * co b y i * (co b x (i + 2) * co b y (i + 2)) < 0

/-- A perpendicular pair of interior rays with exceptional coordinate `i`. -/
structure Pair (b : Frame) (i : Fin 3) (x y : E) : Prop where
  left : Interior b x
  right : Interior b y
  perp : ⟪x, y⟫_ℝ = 0
  exc : Exc b i x y

/-- `D_a` for `a = i`, and `-D_a` for the two others, where `D_a = l_a(x) + l_a(y)`. -/
noncomputable def Q (b : Frame) (i a : Fin 3) (x y : E) : ℝ := if a = i then l b a x + l b a y else -(l b a x + l b a y)

/-! ### The lemma and the setting -/

/-- **The lemma of 047d**: for two perpendicular pairs with the same exceptional coordinate the three quantities `Dᵢ, -Dⱼ, -Dₖ` have the same order, including ties. -/
def SameOrder : Prop := ∀ (b : Frame) (i : Fin 3) (x y z w : E), Pair b i x y → Pair b i z w → ∀ a a', (Q b i a x y < Q b i a z w ↔ Q b i a' x y < Q b i a' z w) ∧ (Q b i a x y = Q b i a z w ↔ Q b i a' x y = Q b i a' z w)

/-- **(3) in 047**: `exp Dⱼ + exp (-Dₖ) = 1`. -/
def ExpSum : Prop := ∀ (b : Frame) (i : Fin 3) (x y : E), Pair b i x y → Real.exp (l b (i + 1) x + l b (i + 1) y) + Real.exp (-(l b (i + 2) x + l b (i + 2) y)) = 1

/-- **Octants**: an interior ray is in exactly one; the octants of two perpendicular interior rays differ, and the pair has exactly one exceptional coordinate, the exclusive or of the octants. -/
def OctantRule : Prop := (∀ (b : Frame) (v : E), Interior b v → ∃! c, InOctant b v c) ∧
  ∀ (b : Frame) (x y : E) (c d : Fin 4), InOctant b x c → InOctant b y d → Interior b x ∧ Interior b y ∧ (⟪x, y⟫_ℝ = 0 → c ≠ d ∧ ∃ i : Fin 3, i.val + 1 = c.val ^^^ d.val ∧ ∀ i', Exc b i' x y ↔ i' = i)

/-! ### The five rules -/

/-- **Rule 1.** -/
def Rule1 : Prop := ∀ (b : Frame) (i : Fin 3) (x y : E), Pair b i x y → l b (i + 1) x < -l b (i + 1) y ∧ -l b (i + 2) x < l b (i + 2) y

/-- **Rule 2**: a relation `v_a(x) = v_a(y)` gives `l_a(x) = l_a(y)` if the exclusive or of the octants is 0 or `a`, and `l_a(x) = -l_a(y)` otherwise; and conversely. -/
def Rule2 : Prop := ∀ (b : Frame) (a : Fin 3) (x y : E) (c d : Fin 4), InOctant b x c → InOctant b y d →
  (vv b a x = vv b a y ↔ l b a x = if c.val ^^^ d.val = 0 ∨ c.val ^^^ d.val = a.val + 1 then l b a y else -l b a y)

/-- A ray with a sign: `±l_a(v)`. -/
noncomputable def lv (b : Frame) (a : Fin 3) (v : E) (m : Bool) : ℝ := if m then -l b a v else l b a v

/-- **Rule 3**: if two coordinates compare two signed rays in the same way, the third compares them the opposite way; strictly if one of the two is strict, and equal if both are equal. -/
def Rule3 : Prop := ∀ (b : Frame) (x y : E) (m m' : Bool) (a a' a'' : Fin 3), Interior b x → Interior b y → a ≠ a' → a'' ≠ a → a'' ≠ a' →
  (lv b a x m ≤ lv b a y m' → lv b a' x m ≤ lv b a' y m' → lv b a'' y m' ≤ lv b a'' x m) ∧
  (lv b a x m < lv b a y m' → lv b a' x m ≤ lv b a' y m' → lv b a'' y m' < lv b a'' x m) ∧
  (lv b a x m = lv b a y m' → lv b a' x m = lv b a' y m' → lv b a'' x m = lv b a'' y m')

/-- The signed summands in `Q`: the sign is minus for `a ≠ i`. -/
def side (i a : Fin 3) : Bool := decide (a ≠ i)

/-- **Rule 4**: a comparison of the endpoints of two pairs in one coordinate compares the two sums in every coordinate.  (Both matchings: exchange `z` and `w`.) -/
def Rule4 : Prop := ∀ (b : Frame) (i a : Fin 3) (x y z w : E), Pair b i x y → Pair b i z w → lv b a x (side i a) ≤ lv b a z (side i a) → lv b a y (side i a) ≤ lv b a w (side i a) →
  ∀ a', Q b i a' x y ≤ Q b i a' z w ∧ (Q b i a' x y = Q b i a' z w ↔ lv b a x (side i a) = lv b a z (side i a) ∧ lv b a y (side i a) = lv b a w (side i a))

/-- **Rule 5**: a comparison of the sums in one coordinate `a'` goes back to every coordinate `a`. -/
def Rule5 : Prop := ∀ (b : Frame) (i a a' : Fin 3) (x y z w : E), Pair b i x y → Pair b i z w →
  (Q b i a' x y < Q b i a' z w → lv b a z (side i a) ≤ lv b a x (side i a) → lv b a y (side i a) < lv b a w (side i a)) ∧
  (Q b i a' x y = Q b i a' z w → (lv b a x (side i a) < lv b a z (side i a) ↔ lv b a w (side i a) < lv b a y (side i a)) ∧ (lv b a x (side i a) = lv b a z (side i a) ↔ lv b a y (side i a) = lv b a w (side i a)))

/-! ### Where the relations come from -/

/-- **Normals**: `n` and `m` in the plane at right angles to axis `a`, `n ⟂ x`, `m ⟂ y`.  They are on the same line or at a right angle exactly when `v_a(x) = v_a(y)`. -/
def NormalRule : Prop := ∀ (b : Frame) (a : Fin 3) (x y n m : E), Interior b x → Interior b y → n ≠ 0 → m ≠ 0 → co b n a = 0 → co b m a = 0 → ⟪n, x⟫_ℝ = 0 → ⟪m, y⟫_ℝ = 0 →
  (vv b a x = vv b a y ↔ (∃ r : ℝ, m = r • n) ∨ ⟪n, m⟫_ℝ = 0)

/-- **Sides**: two perpendicular interior rays with a common normal in the plane at right angles to axis `a`: `a` is their exceptional coordinate and `v_a` is the same. -/
def SideRule : Prop := ∀ (b : Frame) (a : Fin 3) (x y n : E), Interior b x → Interior b y → n ≠ 0 → co b n a = 0 → ⟪n, x⟫_ℝ = 0 → ⟪n, y⟫_ℝ = 0 → ⟪x, y⟫_ℝ = 0 → Exc b a x y ∧ vv b a x = vv b a y

/-! ### The checker -/

/-- **A problem**: `n` rays with octants, right angles, and relations `v_a(x) = v_a(y)`. -/
structure Problem (n : ℕ) where
  oct : Fin n → Fin 4
  edges : List (Fin n × Fin n)
  rels : List (Fin 3 × Fin n × Fin n)

/-- The problem has a solution with real rays, in some frame. -/
def Solvable {n : ℕ} (P : Problem n) : Prop := ∃ (b : Frame) (x : Fin n → E), (∀ v, InOctant b (x v) (P.oct v)) ∧ (∀ e ∈ P.edges, ⟪x e.1, x e.2⟫_ℝ = 0) ∧ ∀ r ∈ P.rels, vv b r.1 (x r.2.1) = vv b r.1 (x r.2.2)

/-- A signed ray; `true` is the minus sign. -/
abbrev Var (n : ℕ) := Fin n × Bool

/-- **Facts**: `cmp a s p q`: in coordinate `a`, `p < q` (for `s = true`) or `p = q`.  `sum i s e f`: the pairs `e`, `f` are right angles with exceptional coordinate `i`, and the sums of `e` are smaller than those of `f`
(`s = true`) or equal. -/
inductive Fact (n : ℕ)
  | cmp (a : Fin 3) (s : Bool) (p q : Var n)
  | sum (i : Fin 3) (s : Bool) (e f : Fin n × Fin n)
  deriving DecidableEq

/-- **Steps**; numbers point to right angles or relations of the problem, or to earlier facts. -/
inductive Step (n : ℕ)
  /-- Rule 1 for right angle `e`, at `j` or (`true`) at `k`. -/
  | edge (e : ℕ) (k : Bool)
  /-- Rule 2 for relation `r`. -/
  | rel (r : ℕ)
  /-- Rule 3: `p = p`; exchanging the sides of an equality; the sign; transitivity; the zero sum. -/
  | refl (a : Fin 3) (p : Var n)
  | symm (g : ℕ)
  | neg (g : ℕ)
  | trans (g h : ℕ)
  | zero (g h : ℕ)
  /-- Rule 4 for the right angles `e`, `f`: `g` compares end `u` of `e` with end `w` of `f`, and `h` the two others. -/
  | sums (e f : ℕ) (u w : Bool) (g h : ℕ)
  /-- Rule 5: the comparison `s` of two sums and the comparison `g` of end `u` of the first with end `w` of the second (in either direction) give the comparison of the two others. -/
  | back (s : ℕ) (u w : Bool) (g : ℕ)

/-- **The end**: a fact `p < p`; two facts on sums that contradict each other; a right angle between rays of the same octant. -/
inductive End
  | less (g : ℕ)
  | sums (g h : ℕ)
  | octant (e : ℕ)

section
variable {n : ℕ}

/-- The exceptional coordinate from the octants. -/
def excOf (c d : Fin 4) : Option (Fin 3) := match c.val ^^^ d.val with
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2
  | _ => none

/-- One end of a pair, and the other. -/
def pick (e : Fin n × Fin n) (u : Bool) : Fin n := if u then e.2 else e.1

def flip (p : Var n) : Var n := (p.1, !p.2)

/-- The fact a step gives, if the step is allowed. -/
def Step.run (P : Problem n) (F : List (Fact n)) : Step n → Option (Fact n)
  | .edge e k => do
    let e ← P.edges[e]?
    let i ← excOf (P.oct e.1) (P.oct e.2)
    if k then some (.cmp (i + 2) true (e.1, true) (e.2, false)) else some (.cmp (i + 1) true (e.1, false) (e.2, true))
  | .rel r => do
    let r ← P.rels[r]?
    let x := (P.oct r.2.1).val ^^^ (P.oct r.2.2).val
    some (.cmp r.1 false (r.2.1, false) (r.2.2, !(x == 0 || x == r.1.val + 1)))
  | .refl a p => some (.cmp a false p p)
  | .symm g => match F[g]? with
    | some (.cmp a false p q) => some (.cmp a false q p)
    | _ => none
  | .neg g => match F[g]? with
    | some (.cmp a s p q) => some (.cmp a s (flip q) (flip p))
    | _ => none
  | .trans g h => match F[g]?, F[h]? with
    | some (.cmp a s p q), some (.cmp a' s' p' q') => if a = a' ∧ q = p' then some (.cmp a (s || s') p q') else none
    | _, _ => none
  | .zero g h => match F[g]?, F[h]? with
    | some (.cmp a s p q), some (.cmp a' s' p' q') => if a ≠ a' ∧ p = p' ∧ q = q' then some (.cmp (-(a + a')) (s || s') q p) else none
    | _, _ => none
  | .sums e f u w g h => do
    let e ← P.edges[e]?
    let f ← P.edges[f]?
    let i ← excOf (P.oct e.1) (P.oct e.2)
    let i' ← excOf (P.oct f.1) (P.oct f.2)
    match F[g]?, F[h]? with
    | some (.cmp a s p q), some (.cmp a' s' p' q') =>
      if i = i' ∧ a = a' ∧ p = (pick e u, side i a) ∧ q = (pick f w, side i a) ∧ p' = (pick e !u, side i a) ∧ q' = (pick f !w, side i a) then some (.sum i (s || s') e f) else none
    | _, _ => none
  | .back s u w g => match F[s]?, F[g]? with
    | some (.sum i t e f), some (.cmp a s p q) =>
      if q = (pick e u, side i a) ∧ p = (pick f w, side i a) ∧ (t || s) then some (.cmp a true (pick e !u, side i a) (pick f !w, side i a))
      else if p = (pick e u, side i a) ∧ q = (pick f w, side i a) ∧ !t then some (.cmp a s (pick f !w, side i a) (pick e !u, side i a))
      else none
    | _, _ => none

/-- All steps, in order; every fact is put at the end of the list. -/
def runAll (P : Problem n) : List (Step n) → List (Fact n) → Option (List (Fact n))
  | [], F => some F
  | s :: ss, F => match s.run P F with
    | some f => runAll P ss (F ++ [f])
    | none => none

def End.ok (P : Problem n) (F : List (Fact n)) : End → Bool
  | .less g => match F[g]? with
    | some (.cmp _ true p q) => p = q
    | _ => false
  | .sums g h => match F[g]?, F[h]? with
    | some (.sum i true e f), some (.sum i' _ e' f') => i = i' ∧ (e = f' ∧ f = e')
    | _, _ => false
  | .octant e => match P.edges[e]? with
    | some e => P.oct e.1 = P.oct e.2
    | none => false

/-- **The checker.** -/
def check (P : Problem n) (steps : List (Step n)) (z : End) : Bool := match runAll P steps [] with
  | some F => z.ok P F
  | none => false

end

/-- **Soundness**: an accepted list of steps proves that no real rays, in no frame, have these octants, right angles and relations. -/
def Sound : Prop := ∀ (n : ℕ) (P : Problem n) (steps : List (Step n)) (z : End), check P steps z = true → ¬Solvable P

end SignedOrders
