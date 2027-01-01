import NineOff.Main
import ThirteenThreefold.Statement
import ForcedCosts.Main
import FlatTwelve.Statement
import ActiveProblem.Statement

/-! # Eight bases survive deleting a frame (math-model 057zj)

Goal: `NineOff.EightOff`, the statement that other libraries have as a hypothesis.  Sections 1 and 2 of the text are proved; the thirteen runs of its table are the
hypotheses `Runs`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra Act)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open NineOff (numB avoid OnAxis)

namespace EightOffFrame

section
variable {V : Type} [Fintype V] (x : V → E)

/-- The bases without a ray of `F` (`F`: the axes of the frame that are rays of the family). -/
noncomputable def off (F : Finset V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => ∀ v ∈ F, v ∉ t

/-- **The sides at the axis `a`**: the bases off the frame with a ray at a right angle to `a`. -/
noncomputable def side (F : Finset V) (a : V) : Finset (Finset V) := (off x F).filter fun t => ∃ h ∈ t, (orthGraph x).Adj a h

/-- **Section 2 of the text, for the axes `F` that are present**: exactly seven bases avoid them; at most one side at each axis; a ray `z` at no right angle to an axis
occurs at most `4 - (number of sides)` times outside the side; and, if `r(a) + r(z) = T - 6` and the first bound for `z` is attained at the axis `a`, then `z` lies on a
side of `a`. -/
structure Sides (F : Finset V) : Prop where
  seven : (off x F).card = 7
  one : ∀ a ∈ F, (side x F a).card ≤ 1
  interior : ∀ a ∈ F, ∀ z, (∀ b ∈ F, Act (orthGraph x) b z) → mul (orthGraph x) z + (side x F a).card ≤ 4 + ((side x F a).filter fun t => z ∈ t).card
  tight : ∀ a ∈ F, ∀ z, (∀ b ∈ F, Act (orthGraph x) b z) → mul (orthGraph x) a + mul (orthGraph x) z + 6 = numB x →
    mul (orthGraph x) z + (side x F a).card = 4 → ∃ t ∈ side x F a, z ∈ t

end

/-! ### The runs -/

/-- **A run with a present frame**, key `abcN`: no critical family of `N` rays and `T` bases has a base with the multiplicities `a, b, c` that exactly seven bases
avoid, with the facts of section 2. -/
def FrameRun (N T a b c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = N → numB x = T → ∀ u v w, {u, v, w} ∈ bases (orthGraph x) →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → mul (orthGraph x) w = c → Sides x {u, v, w} → (∀ z, z ≠ u → mul (orthGraph x) u + mul (orthGraph x) z + 6 ≤ T) →
    (T ≤ 13 → ∀ z, mul (orthGraph x) z ≤ 3) → (T = 14 → ∀ s ∈ ({u, v, w} : Finset V), (orthGraph x).degree s = 2 * mul (orthGraph x) s) → False

/-- **A run with an absent third axis**, key `ab0N`: no extra pair `u, v` with the multiplicities `a, b` that exactly seven bases avoid.  There is exactly one side at
`u` and at `v`, and at most one at their common perpendicular `p`, which is no ray. -/
def PairRun (N T a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = N → numB x = T → ∀ u v, Extra (orthGraph x) u v →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → Sides x {u, v} → (side x {u, v} u).card = 1 → (side x {u, v} v).card = 1 →
    (∀ p : E, p ≠ 0 → ⟪p, x u⟫_ℝ = 0 → ⟪p, x v⟫_ℝ = 0 → ((off x {u, v}).filter fun t => ∃ h ∈ t, ⟪p, x h⟫_ℝ = 0).card ≤ 1) →
    (∀ z, mul (orthGraph x) z ≤ 3) → False

/-- **The thirteen runs of the table** in section 5 of the text. -/
structure Runs : Prop where
  r320 : ∀ N, 27 ≤ N → N ≤ 28 → PairRun N 12 3 2
  r322 : ∀ N, 26 ≤ N → N ≤ 28 → FrameRun N 12 3 2 2
  r330 : ∀ N, 29 ≤ N → N ≤ 30 → PairRun N 13 3 3
  r332 : ∀ N, 28 ≤ N → N ≤ 30 → FrameRun N 13 3 3 2
  r333 : FrameRun 30 14 3 3 3
  r432 : FrameRun 30 14 4 3 2
  r522 : FrameRun 30 14 5 2 2

/-- **The earlier results**, each a named hypothesis of its own library. -/
structure Cited : Prop where
  /-- 056e -/
  seven : SevenApart30.SevenSearch
  /-- 056x -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 047f -/
  interiors : Interiors 15
  /-- 057zi -/
  three : ThirteenThreefold.AtMostThree
  /-- 056n -/
  high : TwoThreefold.HighSearch
  /-- 056z -/
  no32 : ActiveProblem.NoExtraThreeTwo
  /-- 056o -/
  no322 : FlatTwelve.NoThreeTwoTwo
  /-- 057zh -/
  plane : SixUntouched.EveryPlane
  /-- 057zg, both statements -/
  pair : SixUntouched.PairBound
  load : SixUntouched.LoadBound
  /-- 037b -/
  one : ForcedOne.OneNeeds 23
  /-- 056bk, sections 2 and 3 -/
  ten : ForcedCosts.TenRays

end EightOffFrame
