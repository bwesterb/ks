import ExternalFifteen.Statement

/-!
# Fourteen bases at an external pole: statements (math-model 101zk, 101zo)

From `ExternalSeven`, `ExternalFifteen`: `Six x p` (no colouring, `p` external, just six untouched bases), `Anchor`
(a ray in an untouched base), `extras` (anchors at a right angle to a horizontal ray without a common base),
`near x p h` (the anchors at a right angle to `h`), `lonely` (horizontal rays without a horizontal neighbour), `Pair`
(two horizontal rays at a right angle), `doubles` (the anchors in two untouched bases), `state`, `dot`, `area`, `up`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven ExternalFifteen
open Classical
namespace ExternalFourteen

variable {V : Type} [Fintype V]

/-! ### The theorem -/

/-- **The theorem of 101zo** (101zk: through 29 rays), in the form "at least seven bases are untouched". -/
def FourteenBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 →
  14 ≤ (allBases x).card → ∀ p : E, p ≠ 0 → Absent x p → 7 ≤ (untouched x (allBases x) p).card

/-- **The theorem of 101zk.** -/
def ThroughTwentyNine : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 29 →
  14 ≤ (allBases x).card → ∀ p : E, p ≠ 0 → Absent x p → 7 ≤ (untouched x (allBases x) p).card

/-- The number of bases through `v`. -/
noncomputable def rr (x : V → E) (v : V) : ℕ := ((allBases x).filter fun t => v ∈ t).card

/-- **101zo**: a plane whose normal is absent meets at most `T - 7` bases, and this bounds the sum of the
multiplicities of its rays. -/
def PlaneMeets : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 →
  14 ≤ (allBases x).card → ∀ p : E, p ≠ 0 → Absent x p →
    ((allBases x).filter fun t => ∃ h ∈ t, Horizontal x p h).card + 7 ≤ (allBases x).card ∧
    (∑ h with Horizontal x p h, rr x h) + 7 ≤ (allBases x).card

/-- **101zo, at fourteen bases**: three coplanar rays in three, three and two bases, or four coplanar rays each in
two: then the normal is in the family. -/
def NormalPresent : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 →
  (allBases x).card = 14 → ∀ p : E, p ≠ 0 →
    ((∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ Horizontal x p u ∧ Horizontal x p v ∧ Horizontal x p w ∧ 3 ≤ rr x u ∧ 3 ≤ rr x v ∧ 2 ≤ rr x w) ∨
      ∃ S : Finset V, S.card = 4 ∧ ∀ u ∈ S, Horizontal x p u ∧ 2 ≤ rr x u) → ∃ v, ∃ r : ℝ, x v = r • p

/-! ### The table of 101zk §1 -/

/-- The anchors at one label: single options, single extras, repeated options, repeated extras (their numbers). -/
abbrev Shape := ℕ × ℕ × ℕ × ℕ

noncomputable def shape (x : V → E) (p : E) (h : V) : Shape :=
  (((near x p h).filter fun u => mult x (allBases x) p u = 1 ∧ u ∉ extras x p).card,
   ((near x p h).filter fun u => mult x (allBases x) p u = 1 ∧ u ∈ extras x p).card,
   ((near x p h).filter fun u => mult x (allBases x) p u = 2 ∧ u ∉ extras x p).card,
   ((near x p h).filter fun u => mult x (allBases x) p u = 2 ∧ u ∈ extras x p).card)

/-- The sixteen rows. -/
inductive Kind
  | u | p | extra | extraRepeat | extraMate | single | repeat_ | same | cross | extraBoth | empty | singleExtra
  | repeatExtra | sameExtra | sameExtraBoth | crossBoth
  deriving DecidableEq

namespace Kind

/-- The anchors at the (first) label. -/
def first : Kind → Shape
  | u => (2, 0, 0, 0) | p => (1, 0, 0, 0) | extra => (0, 1, 0, 0) | extraRepeat => (0, 0, 0, 1) | extraMate => (1, 1, 0, 0)
  | single => (1, 0, 0, 0) | repeat_ => (0, 0, 1, 0) | same => (2, 0, 0, 0) | cross => (0, 1, 0, 0) | extraBoth => (0, 2, 0, 0)
  | empty => (0, 0, 0, 0) | singleExtra => (0, 1, 0, 0) | repeatExtra => (0, 0, 0, 1) | sameExtra => (1, 1, 0, 0)
  | sameExtraBoth => (0, 2, 0, 0) | crossBoth => (0, 1, 0, 0)

/-- The anchors at the second label, if there are two. -/
def second : Kind → Option Shape
  | u | extra | extraRepeat | extraMate | extraBoth => none
  | p | cross => some (1, 0, 0, 0)
  | crossBoth => some (0, 1, 0, 0)
  | single | repeat_ | same | empty | singleExtra | repeatExtra | sameExtra | sameExtraBoth => some (0, 0, 0, 0)

/-- The column `c`. -/
def cost : Kind → ℕ
  | u | p => 0
  | extra | extraRepeat | extraMate | single | repeat_ | same | cross => 1
  | extraBoth | empty | singleExtra | repeatExtra | sameExtra | crossBoth => 2
  | sameExtraBoth => 3

/-- The column `D`. -/
def excess : Kind → ℤ
  | u => -1
  | p | extraMate | same => 0
  | extra | extraRepeat | single | repeat_ | cross | extraBoth | sameExtra => 1
  | empty | singleExtra | repeatExtra | sameExtraBoth | crossBoth => 2

end Kind

/-- The groups with labels: an unpaired horizontal ray, or two at a right angle. -/
noncomputable def groups (x : V → E) (p : E) : Finset (Finset V) :=
  Finset.univ.filter fun g => (∃ h ∈ lonely x p, g = {h}) ∨ ∃ h k, Pair x p h k ∧ g = {h, k}

/-- The group with the labels `g` is in the row `K`. -/
def Row (x : V → E) (p : E) (g : Finset V) (K : Kind) : Prop := match K.second with
  | none => ∃ h ∈ lonely x p, g = {h} ∧ shape x p h = K.first
  | some s => ∃ h k, Pair x p h k ∧ g = {h, k} ∧ shape x p h = K.first ∧ shape x p k = s

/-- **Section 1 of 101zk and of 101zo**, at fourteen bases; `kind`: the row of each group. -/
structure Tabled (x : V → E) (p : E) (kind : Finset V → Kind) : Prop where
  row : ∀ g ∈ groups x p, Row x p g (kind g)
  /-- `N = 34 - p + Σ D` -/
  order : (Fintype.card V : ℤ) + (doubles x p).card = 34 + ∑ g ∈ groups x p, (kind g).excess
  /-- with a repeated anchor: `Σ c ≤ N - 27` -/
  costs : doubles x p ≠ ∅ → ∑ g ∈ groups x p, (kind g).cost + 27 ≤ Fintype.card V
  /-- without: thirty rays, just four groups, all of type U, with two sides each -/
  none : doubles x p = ∅ → Fintype.card V = 30 ∧ (groups x p).card = 4 ∧ ∀ g ∈ groups x p, kind g = .u ∧ ∀ h ∈ g, rr x h = 2
  labels : 3 ≤ (Finset.univ.filter fun h => Horizontal x p h).card
  /-- eight sides, at least one at each label, two at type U; hence at most four rows P -/
  eight : ∑ h with Horizontal x p h, rr x h = 8
  one_side : ∀ h, 1 ≤ rr x h
  two_sides : ∀ g ∈ groups x p, kind g = .u → ∀ h ∈ g, 2 ≤ rr x h
  pairs_le : ((groups x p).filter fun g => kind g = .p).card ≤ 4
  repeats : (doubles x p).card ≤ 6
  /-- no ray is in more than four bases; extra pairs: `r + r ≤ T - 9` -/
  four : ∀ v, rr x v ≤ 4
  extra_pairs : ∀ v w, Orth x v w → (¬∃ t ∈ allBases x, v ∈ t ∧ w ∈ t) → rr x v + rr x w ≤ 5

/-! ### The sweep -/

/-- The rays at which the sweep may begin: a repeated anchor, or, if there is none, an anchor in a group U. -/
def Start (x : V → E) (p : E) (u : V) : Prop := u ∈ doubles x p ∨ doubles x p = ∅ ∧ ∃ h ∈ lonely x p, TypeU x p h ∧ u ∈ near x p h

/-- **What the programs use besides the table**: incidences, order of the crossings, signs.  `q`: quadrants at the
start, `r`: the ranks of the groups in the order of crossing; the group of `u₀` crosses first, `u₀` into the quadrant 0. -/
structure Swept (x : V → E) (p : E) (u₀ : V) (q : V → ZMod 4) (r : V → ℕ) : Prop where
  /-- two anchors at one label are not in one untouched base and not in two bases that meet -/
  apart1 : ∀ h u v, Horizontal x p h → u ∈ near x p h → v ∈ near x p h → u ≠ v → ∀ A ∈ untouched x (allBases x) p,
    ∀ B ∈ untouched x (allBases x) p, u ∈ A → v ∈ B → A ≠ B ∧ Disjoint A B
  /-- two anchors in one side: no base meets both bases -/
  apart2 : ∀ s ∈ allBases x, s ∉ untouched x (allBases x) p → ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ A ∈ untouched x (allBases x) p, ∀ B ∈ untouched x (allBases x) p, u ∈ A → v ∈ B → A ≠ B →
    ∀ C ∈ untouched x (allBases x) p, C ≠ A → C ≠ B → ¬(¬Disjoint C A ∧ ¬Disjoint C B)
  /-- anchors at paired labels are not in one untouched base -/
  apart3 : ∀ h k u v, Pair x p h k → u ∈ near x p h → v ∈ near x p k → ∀ A ∈ untouched x (allBases x) p, ¬(u ∈ A ∧ v ∈ A)
  /-- equal ranks: exactly in one group -/
  rank_hor : ∀ h u, Horizontal x p h → Orth x h u → r h = r u
  rank_act : ∀ u w, Active x p u → Active x p w → (r u = r w ↔ SameGroup x p u w)
  rank_act_hor : ∀ h u, Horizontal x p h → Active x p u → r h = r u → ∃ k, Mates x p h k ∧ Orth x k u
  rank_hor_hor : ∀ h k, Horizontal x p h → Horizontal x p k → r h = r k → Mates x p h k
  /-- a right angle at a horizontal ray, and opposite quadrants at a side -/
  quad_hor : ∀ h u, Horizontal x p h → Orth x h u → q u = q h + 1 ∨ q u = q h + 3
  quad_side : ∀ h u v, Horizontal x p h → Orth x h u → Orth x h v → Orth x u v → q v = q u + 2
  /-- the rule: the next crossing of a base is in the quadrant after the one it misses, and then it misses this one -/
  cross : ∀ t ∈ untouched x (allBases x) p, ∀ u ∈ t, state q r (r u) u = q u ∧ (∀ v ∈ t, state q r (r u) v ≠ q u - 1) ∧
    ∀ v ∈ t, state q r (r u + 1) v ≠ q u
  /-- each quadrant is missed by one of the six bases, at every moment -/
  missed : ∀ s j, ∃ t ∈ untouched x (allBases x) p, ∀ v ∈ t, state q r s v ≠ j
  /-- the first crossing -/
  first : r u₀ = 0 ∧ q u₀ = 1
  first_even : ∀ w, Anchor x p w → r w = 0 → q w = 1 ∨ q w = 3
  first_two : ((untouched x (allBases x) p).filter fun t => ∃ w ∈ t, r w = 0).card = 2
  /-- the four other bases miss one quadrant each at the start -/
  others : ∀ j, ∃! t, t ∈ untouched x (allBases x) p ∧ (∀ w ∈ t, r w ≠ 0) ∧ ∀ w ∈ t, q w ≠ j
  /-- projections at 90 degrees or less -/
  sign_act : ∀ u w, Active x p u → Active x p w → dot q r u w ≠ -1 → 0 < ⟪up x p u, up x p w⟫_ℝ
  sign_hor : ∀ h w, Horizontal x p h → ¬Orth x h w → SignType.sign ⟪up x p h, up x p w⟫_ℝ = dot q r h w
  /-- three edges `a - y - z - b` -/
  sign_path : ∀ a y z b, Active x p y → Active x p z → Orth x a y → Orth x y z → Orth x z b → a ≠ z → b ≠ y →
    SignType.sign ⟪up x p a, up x p b⟫_ℝ = area q r a z * area q r y b ∧ area q r a z ≠ 0 ∧ area q r y b ≠ 0

/-- The base `C` misses an even quadrant at the start. -/
def EvenStart (q : V → ZMod 4) (C : Finset V) : Prop := ∃ j : ZMod 4, (j = 0 ∨ j = 2) ∧ ∀ w ∈ C, q w ≠ j

/-! ### Hypotheses -/

/-- **092c** (with 092) at fourteen bases: `r(v) + r(w) ≤ T - 9` at a right angle without a common base. -/
def ExtraPairs : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 → (allBases x).card = 14 →
  ∀ v w, Orth x v w → (¬∃ t ∈ allBases x, v ∈ t ∧ w ∈ t) → rr x v + rr x w ≤ 5

/-- **The runs of 101zk** (27, 28, 29 rays: 27,142, 1,244,346 and 35,004,940 schedules, no unresolved one): no
family with the table and a repeated anchor can be swept from the repeated anchor at which the program
begins.  The general tests of the contact search are part of this hypothesis. -/
def Runs29 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E) (kind : Finset V → Kind), OneCut.RayCritical x → Six x p →
  27 ≤ Fintype.card V → Fintype.card V ≤ 29 → (allBases x).card = 14 → doubles x p ≠ ∅ → Tabled x p kind →
    ∃ u₀, Start x p u₀ ∧ ∀ q r, ¬Swept x p u₀ q r

/-- **The runs of 101zo** (30 rays, `p = 0, …, 6`: 283,841,664 schedules, no unresolved one): the same with the
halved starts: the first of the four bases off the first crossing, here `C`, misses an even quadrant. -/
def Runs30 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E) (kind : Finset V → Kind), OneCut.RayCritical x → Six x p →
  Fintype.card V = 30 → (allBases x).card = 14 → Tabled x p kind →
    ∃ u₀, Start x p u₀ ∧ ∃ C ∈ untouched x (allBases x) p, (∀ w ∈ C, ¬SameGroup x p u₀ w) ∧
      ∀ q r, Swept x p u₀ q r → ¬EvenStart q C

/-- Everything but the runs: the hand parts of 101zk and 101zo. -/
def Reduction : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (p : E), OneCut.RayCritical x → Six x p → Fintype.card V ≤ 30 →
  (allBases x).card = 14 → 27 ≤ Fintype.card V ∧ (∃ kind, Tabled x p kind) ∧ (∃ u₀, Start x p u₀) ∧
    ∀ u₀, Start x p u₀ → (∃ q r, Swept x p u₀ q r) ∧
      ∀ C ∈ untouched x (allBases x) p, (∀ w ∈ C, ¬SameGroup x p u₀ w) → ∃ q r, Swept x p u₀ q r ∧ EvenStart q C

end ExternalFourteen
