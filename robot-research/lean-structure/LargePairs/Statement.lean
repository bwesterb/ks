import EightOffFrame.Main
import NineTransfer.Statement

/-! # Any two rays miss at least seven bases (math-model 057zk)

Goal: `NineOff.TwoRays` (and the same statement `ExternalSeven.AnyTwo`), which other libraries have as a hypothesis.  Sections 1 and 2 of the text are proved; the fourteen
runs of its table are the hypotheses `Runs`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra Act Mate share)
open TwoHighStars (Interiors sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open EightOffFrame (off side)

namespace LargePairs

section
variable {V : Type} [Fintype V] (x : V → E)

/-- **The rays marked with the centre `u`**: the neighbours of `u` in the bases that avoid `u` and `v`. -/
noncomputable def marks (u v : V) : Finset V := Finset.univ.filter fun z => (orthGraph x).Adj u z ∧ ∃ t ∈ off x {u, v}, z ∈ t

/-- **Section 2 of the text at the centre `u`**, `v` the other centre, `h` their common perpendicular, `share u v` (1 or 0) the text's `δ` of `u`: 1 if `h` is present and a
mate of `u`. -/
structure Half (u v : V) : Prop where
  /-- the number of perpendicular neighbours -/
  degree : (orthGraph x).degree u + 19 ≤ Fintype.card V
  /-- the third ray of the base of `u` and `h` is private -/
  alone : ∀ h a, (orthGraph x).Adj v h → {u, h, a} ∈ bases (orthGraph x) → mul (orthGraph x) a = 1
  /-- at most two contacts of the six bases with `u`, and with the third ray of the base of `u` and `h` -/
  contacts : (side x {u, v} u).card ≤ 2
  contacts' : ∀ h a, (orthGraph x).Adj v h → {u, h, a} ∈ bases (orthGraph x) → (side x {u, v} a).card ≤ 2
  /-- inequality (1) -/
  marked : 2 ≤ (marks x u v).card + share (orthGraph x) v u
  /-- inequalities (2) -/
  nine : mul (orthGraph x) v = 3 → 23 + 2 * mul (orthGraph x) u ≤ Fintype.card V + sharedMates (orthGraph x) u
  shared : sharedMates (orthGraph x) u ≤ (marks x u v).card + share (orthGraph x) u v * share (orthGraph x) v u

/-- **Two centres with `r(u) + r(v) = T - 6`**: the facts of section 2. -/
structure Centres (u v : V) : Prop where
  act : Act (orthGraph x) u v
  six : (off x {u, v}).card = 6
  /-- no ray of the six bases is at a right angle to the common perpendicular, present or not -/
  plane : ∀ p : E, p ≠ 0 → ⟪p, x u⟫_ℝ = 0 → ⟪p, x v⟫_ℝ = 0 → ∀ t ∈ off x {u, v}, ∀ z ∈ t, ⟪p, x z⟫_ℝ ≠ 0
  /-- a present common perpendicular is a mate of a centre -/
  third : ∀ h, (orthGraph x).Adj u h → (orthGraph x).Adj v h → Mate (orthGraph x) u h ∨ Mate (orthGraph x) v h
  /-- a ray is in at most two of the six bases -/
  twice : ∀ z, ((off x {u, v}).filter fun t => z ∈ t).card ≤ 2
  first : Half x u v
  second : Half x v u

end

/-- **The run with the key `p q a b`**: `p = r(u)`, `q = r(v)`, `T = p + q + 6`, `a`, `b` the indicators of `u` and `v`. -/
def Run (p q a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V ≤ 30 → numB x = p + q + 6 → ∀ u v, Centres x u v → mul (orthGraph x) u = p →
    mul (orthGraph x) v = q → share (orthGraph x) u v = a → share (orthGraph x) v u = b →
    (numB x = 12 → Fintype.card V ≤ 28 ∧ ∀ z, 3 ≤ mul (orthGraph x) z → z = u ∨ z = v) → False

/-- **The fourteen runs of the table** in section 5 of the text. -/
structure Runs : Prop where
  r3300 : Run 3 3 0 0
  r3310 : Run 3 3 1 0
  r3311 : Run 3 3 1 1
  r4400 : Run 4 4 0 0
  r4410 : Run 4 4 1 0
  r4411 : Run 4 4 1 1
  r5311 : Run 5 3 1 1
  r5400 : Run 5 4 0 0
  r5401 : Run 5 4 0 1
  r5410 : Run 5 4 1 0
  r5411 : Run 5 4 1 1
  r5500 : Run 5 5 0 0
  r5510 : Run 5 5 1 0
  r5511 : Run 5 5 1 1

/-- **030c**: in a family without a colouring each ray has at most `N - 19` perpendicular neighbours. -/
def Nineteen : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ∀ v, (orthGraph x).degree v + 19 ≤ Fintype.card V

/-- **The earlier results**, each a named hypothesis of its own library (030c: `EighteenActive.degree_add_19_le`, from its searches). -/
structure Cited : Prop where
  /-- 057zj -/
  eight : NineOff.EightOff
  /-- 056x -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 057zh -/
  plane : SixUntouched.EveryPlane
  /-- 057zg, both statements -/
  pair : SixUntouched.PairBound
  load : SixUntouched.LoadBound
  /-- 057zi -/
  three : ThirteenThreefold.AtMostThree
  /-- 056v with its inputs -/
  single : TwoHighStars.AtMostOne
  /-- 047f, 056e, 056n: only for twelve bases -/
  interiors : Interiors 15
  seven : SevenApart30.SevenSearch
  high : TwoThreefold.HighSearch
  /-- 030c -/
  degree : Nineteen
  /-- 037b -/
  one : ForcedOne.OneNeeds 23
  /-- 056bm -/
  nine : NineTransfer.ExternalNine

end LargePairs
