import EightOffFrame.Main
import NineOffAny.Statement

/-! # At twelve bases every extra pair has a private end, through thirty rays (math-model 066k)

Goal: `NineOffAny.TwelveThirty`, which other libraries have as a hypothesis, and the theorem of the text for any family with twelve bases.  The introduction and section 1 of
the text are proved; the search is the hypothesis `Runs`, one run for each of the six side counts. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open EightOffFrame (off side)

namespace ExtraPairThirty

section
variable {V : Type} [Fintype V] (x : V → E)

/-- The sides at a direction `p`: the bases without `u` and `v` that have a ray at a right angle to `p`. -/
noncomputable def sideAt (u v : V) (p : E) : Finset (Finset V) := (off x {u, v}).filter fun t => ∃ h ∈ t, ⟪p, x h⟫_ℝ = 0

/-- **Section 1 of the text**: thirty rays, twelve bases, six rays in two bases and 24 in one; `u`, `v` an extra pair of rays in two bases; eight bases without `u` and `v`, of
which `s₁`, `s₂`, `s₃` have a ray in the plane of `u`, of `v` and of their common perpendicular `p`, which is no ray; no base is counted twice here, and every ray in two bases
without a mate in two bases has two extra neighbours. -/
structure Sides (u v : V) (s₁ s₂ s₃ : ℕ) : Prop where
  crit : RayCritical x
  order : Fintype.card V = 30
  twelve : numB x = 12
  times : ∀ z, mul (orthGraph x) z = 1 ∨ mul (orthGraph x) z = 2
  six : (Finset.univ.filter fun z => mul (orthGraph x) z = 2).card = 6
  extra : Extra (orthGraph x) u v
  two : mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2
  eight : (off x {u, v}).card = 8
  first : (side x {u, v} u).card = s₁
  second : (side x {u, v} v).card = s₂
  third : ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧ (sideAt x u v p).card = s₃ ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p)
  reserve : ∀ z, mul (orthGraph x) z = 2 → sharedMates (orthGraph x) z = 0 → 2 ≤ extraDeg (orthGraph x) z

end

/-- **The outcome of the search for the side counts `s₁ s₂ s₃`**: there is no such family. -/
def Run (s₁ s₂ s₃ : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), ¬Sides x u v s₁ s₂ s₃

/-- **The search of sections 2 and 3**: the six rows of the first table (both cases `large` and `small`). -/
structure Runs : Prop where
  r110 : Run 1 1 0
  r111 : Run 1 1 1
  r112 : Run 1 1 2
  r120 : Run 1 2 0
  r121 : Run 1 2 1
  r220 : Run 2 2 0

/-- **The earlier results.** -/
structure Cited : Prop where
  /-- 056ay -/
  ten : TenAway.RuleOfTen
  /-- 057zh -/
  plane : SixUntouched.EveryPlane
  /-- 089 -/
  zero : NineOff.PrescribedZero

/-- **Used only through 29 rays and for the reduction to covered rays**: what 092c needs, and 056x. -/
structure Through29 : Prop where
  cited : NineOff.Cited
  ordinary : NineOff.NoOrdinaryExtra
  runs : NineOff.Runs092c

end ExtraPairThirty
