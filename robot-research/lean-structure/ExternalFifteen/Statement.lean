import ExternalSeven.Statement
import NineOff.Statement

/-!
# Fifteen bases at an external pole: statements (math-model 101zj)

From `ExternalSeven`: `Six x p` (no colouring, `p` external, just six untouched bases), `Anchor`, `extras`
(anchors at a right angle to a horizontal ray without a common base), `near x p h` (the anchors at a right
angle to `h`), `paired`, `lonely` (horizontal rays with and without a horizontal neighbour), `doubles`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven
open Classical
namespace ExternalFifteen

variable {V : Type} [Fintype V]

/-- **The theorem of 101zj.** -/
def FifteenBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 →
  15 ≤ (allBases x).card → ∀ p : E, p ≠ 0 → Absent x p → 7 ≤ (untouched x (allBases x) p).card

/-! ### The table of section 1 -/

/-- An occurrence once among the six untouched bases, at a side option. -/
def Option1 (x : V → E) (p : E) (u : V) : Prop := mult x (allBases x) p u = 1 ∧ u ∉ extras x p
/-- An extra anchor that occurs once. -/
def Extra1 (x : V → E) (p : E) (u : V) : Prop := mult x (allBases x) p u = 1 ∧ u ∈ extras x p

/-- Type U. -/
def TypeU (x : V → E) (p : E) (h : V) : Prop := ∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ Option1 x p u ∧ Option1 x p v
/-- Type P. -/
def TypeP (x : V → E) (p : E) (h k : V) : Prop := ∃ u v, near x p h = {u} ∧ near x p k = {v} ∧ Option1 x p u ∧ Option1 x p v

/-- The exceptional types with one label: EXTRA, EXTRA_REPEAT, EXTRA_MATE. -/
def Exceptional1 (x : V → E) (p : E) (h : V) : Prop :=
  (∃ u, near x p h = {u} ∧ Extra1 x p u) ∨
  (∃ u, near x p h = {u} ∧ mult x (allBases x) p u = 2 ∧ u ∈ extras x p) ∨
  (∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ Extra1 x p u ∧ Option1 x p v)

/-- The exceptional types with two labels: SINGLE, REPEAT, SAME, CROSS. -/
def Exceptional2 (x : V → E) (p : E) (h k : V) : Prop :=
  (∃ u, near x p h = {u} ∧ near x p k = ∅ ∧ Option1 x p u) ∨
  (∃ u, near x p h = {u} ∧ near x p k = ∅ ∧ mult x (allBases x) p u = 2 ∧ u ∉ extras x p) ∨
  (∃ u v, u ≠ v ∧ near x p h = {u, v} ∧ near x p k = ∅ ∧ Option1 x p u ∧ Option1 x p v) ∨
  (∃ u v, near x p h = {u} ∧ near x p k = {v} ∧ Extra1 x p u ∧ Option1 x p v)

/-- A perpendicular pair of horizontal rays. -/
def Pair (x : V → E) (p : E) (h k : V) : Prop := Horizontal x p h ∧ Horizontal x p k ∧ Orth x h k

/-- The group of `h` has type U or P. -/
def Normal (x : V → E) (p : E) (h : V) : Prop := h ∈ lonely x p ∧ TypeU x p h ∨ ∃ k, Pair x p h k ∧ TypeP x p h k

/-- **The table**: all groups are normal, or all but one (`X`: its labels), and then there are thirty rays. -/
def Table (x : V → E) (p : E) : Prop := ∃ X : Finset V, (∀ h, Horizontal x p h → h ∉ X → Normal x p h) ∧
  (X = ∅ ∨ Fintype.card V = 30 ∧ ((∃ h ∈ lonely x p, X = {h} ∧ Exceptional1 x p h) ∨
    ∃ h k, Pair x p h k ∧ X = {h, k} ∧ Exceptional2 x p h k))

/-! ### Directions and signs (sections 3 and 4) -/

/-- The quadrants after the borders have passed the groups of rank below `s`. -/
def state (q : V → ZMod 4) (r : V → ℕ) (s : ℕ) (v : V) : ZMod 4 := q v - if r v < s then 1 else 0

/-- The order of the ranks: -1, 0 or 1. -/
def cmp (r : V → ℕ) (u w : V) : SignType := SignType.sign ((r w : ℤ) - r u)

/-- The sign of the oriented area of the projections of `u`, `w`, read off from quadrants and ranks. -/
def area (q : V → ZMod 4) (r : V → ℕ) (u w : V) : SignType :=
  if q w - q u = 0 then cmp r u w else if q w - q u = 1 then 1 else if q w - q u = 2 then -cmp r u w else -1

/-- The sign of the dot product of the projections, read off in the same way. -/
def dot (q : V → ZMod 4) (r : V → ℕ) (u w : V) : SignType :=
  if q w - q u = 0 then 1 else if q w - q u = 1 then -cmp r u w else if q w - q u = 2 then -1 else cmp r u w

/-- The vector on the line of `x u` that points to the side of `p`. -/
noncomputable def up (x : V → E) (p : E) (u : V) : E := side p (x u) • x u

/-- **What the program uses** about a ray-critical family with fifteen bases and just six untouched at an external
direction: incidences (sections 1 and 2), crossings (section 3), signs (section 4); `q`: quadrants at the
start, `r`: the ranks of the groups in the order of crossing. -/
structure Listed (x : V → E) (p : E) (q : V → ZMod 4) (r : V → ℕ) : Prop where
  /-- section 1 -/
  table : Table x p
  count : Fintype.card V + (Finset.univ.filter fun u => Anchor x p u ∧ ∃ t ∈ allBases x, u ∈ t ∧ ∃ h ∈ t, Horizontal x p h).card +
    (doubles x p).card = 36 + (Finset.univ.filter fun h => Horizontal x p h).card
  pairs_le : (Finset.univ.filter fun h => ∃ k, Pair x p h k ∧ TypeP x p h k).card ≤ 6
  labels : 3 ≤ (Finset.univ.filter fun h => Horizontal x p h).card
  sides : ∀ h, Horizontal x p h → 1 ≤ ((allBases x).filter fun t => h ∈ t).card ∧ ((allBases x).filter fun t => h ∈ t).card ≤ 4
  repeats : (doubles x p).card ≤ 6
  /-- section 2: two anchors at one label are not in one untouched base and not in two bases that meet -/
  apart1 : ∀ h u v, Horizontal x p h → u ∈ near x p h → v ∈ near x p h → u ≠ v → ∀ A ∈ untouched x (allBases x) p,
    ∀ B ∈ untouched x (allBases x) p, u ∈ A → v ∈ B → A ≠ B ∧ Disjoint A B
  /-- section 2: two anchors in one side: no base meets both bases -/
  apart2 : ∀ s ∈ allBases x, s ∉ untouched x (allBases x) p → ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ A ∈ untouched x (allBases x) p, ∀ B ∈ untouched x (allBases x) p, u ∈ A → v ∈ B → A ≠ B →
    ∀ C ∈ untouched x (allBases x) p, C ≠ A → C ≠ B → ¬(¬Disjoint C A ∧ ¬Disjoint C B)
  /-- section 2: anchors at paired labels are not in one untouched base -/
  apart3 : ∀ h k u v, Pair x p h k → u ∈ near x p h → v ∈ near x p k → ∀ A ∈ untouched x (allBases x) p, ¬(u ∈ A ∧ v ∈ A)
  /-- equal ranks: exactly in one group -/
  rank_hor : ∀ h u, Horizontal x p h → Orth x h u → r h = r u
  rank_act : ∀ u w, Active x p u → Active x p w → r u = r w → SameGroup x p u w
  rank_act_hor : ∀ h u, Horizontal x p h → Active x p u → r h = r u → ∃ k, Mates x p h k ∧ Orth x k u
  rank_hor_hor : ∀ h k, Horizontal x p h → Horizontal x p k → r h = r k → Mates x p h k
  /-- a right angle at a horizontal ray, and opposite quadrants at a side -/
  quad_hor : ∀ h u, Horizontal x p h → Orth x h u → q u = q h + 1 ∨ q u = q h + 3
  quad_side : ∀ h u v, Horizontal x p h → Orth x h u → Orth x h v → Orth x u v → q v = q u + 2
  /-- section 3, the rule: the next crossing of a base is in the quadrant after the one it misses, and then it misses this one -/
  cross : ∀ t ∈ untouched x (allBases x) p, ∀ u ∈ t, state q r (r u) u = q u ∧ (∀ v ∈ t, state q r (r u) v ≠ q u - 1) ∧
    ∀ v ∈ t, state q r (r u + 1) v ≠ q u
  /-- section 3: each quadrant is missed by one of the six bases, at every moment -/
  missed : ∀ s j, ∃ t ∈ untouched x (allBases x) p, ∀ v ∈ t, state q r s v ≠ j
  /-- section 3: a repeated anchor crosses first, into the quadrant 0 -/
  start : ∃ u ∈ doubles x p, r u = 0 ∧ q u = 1
  /-- section 4: projections at 90 degrees or less -/
  sign_act : ∀ u w, Active x p u → Active x p w → dot q r u w ≠ -1 → 0 < ⟪up x p u, up x p w⟫_ℝ
  sign_hor : ∀ h w, Horizontal x p h → ¬Orth x h w → SignType.sign ⟪up x p h, up x p w⟫_ℝ = dot q r h w
  /-- section 4: three edges `a - y - z - b` -/
  sign_path : ∀ a y z b, Active x p y → Active x p z → Orth x a y → Orth x y z → Orth x z b → a ≠ z → b ≠ y →
    SignType.sign ⟪up x p a, up x p b⟫_ℝ = area q r a z * area q r y b ∧ area q r a z ≠ 0 ∧ area q r y b ≠ 0

/-- **The runs of 101zj** (N = 29: 40,483 incidence lists, 81,836 schedules; N = 30: 864,685 and 3,872,270; no
unresolved node): no ray-critical family with 29 or 30 rays, fifteen bases and six untouched ones satisfies
the conditions that the program uses.  The general tests of the contact search (030e, 047f, 057zh, frame
lemma, rule B, 046f: theorems about all such families) are part of this hypothesis. -/
def Runs : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E) (q : V → ZMod 4) (r : V → ℕ), OneCut.RayCritical x → Six x p →
  (Fintype.card V = 29 ∨ Fintype.card V = 30) → (allBases x).card = 15 → Listed x p q r → False

/-- Everything but the runs: the reduction of sections 1 to 4. -/
def Reduction : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), OneCut.RayCritical x → Six x p → Fintype.card V ≤ 30 →
  (allBases x).card = 15 → (Fintype.card V = 29 ∨ Fintype.card V = 30) ∧ ∃ q r, Listed x p q r

end ExternalFifteen
