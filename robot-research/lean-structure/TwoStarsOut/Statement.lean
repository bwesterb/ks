import TwoStars.Statement

/-!
# Eleven bases on 29 rays, two rays in three bases each: there is a colouring.  Statements

Only definitions and statements (as `Prop`s).  Source: math-model 023
(`incidences/023-two-stars-impossible.md`), by another model.  Proofs: `Orbit.lean`, `Centres.lean` (vectors),
`Loss.lean` (areas), `Pattern.lean` (who is at a right angle to whom), `Main.lean`.

The theorem starts from the result of math-model 020 (`threefold/020-two-stars.md`), library `TwoStars`; here
its two statements are hypotheses:
* `TwoStars.TwoStarsTheorem`: two disjoint stars without a colouring satisfy `TwoStars.Remains`, i.e.
  one of three rows (numbers of touched loose bases, right angles between leaves), with no missing
  right angle in the first two rows and at most one in the third;
* `TwoStars.Savings`: all rays stay within their allowance, and what a set of leaves and loose rays saves
  together is at most `0.00583021` (so the charge is at most `1.00583021`).

`TwoStars.IsTwoStars x T v w`: `x` different rays of 3-space, `T` eleven triples of pairwise orthogonal rays
that cover 29 rays, `v` and `w` each in three of them, none contains both.
`GraphUncolourable (orthGraph x) T`: every set of rays without a right angle misses some triple of `T`.
-/

open scoped InnerProductSpace

namespace TwoStarsOut

open Classical TriangleRules
open TwoStars (IsTwoStars TwoStarsTheorem Savings)

/-- The cross product `v × y` plus the part of `y` along `v`: for a unit vector `v` the quarter-turn about
`v`. -/
noncomputable def turn (v y : E) : E := ⟪v, y⟫_ℝ • v + BowTies.cross v y

/-- The half-turn about the unit vector `v`. -/
noncomputable def half (v y : E) : E := (2 * ⟪v, y⟫_ℝ) • v - y

/-- `y` and `z` are on one line. -/
def Par (y z : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ y = r • z

/-- **Orbit lemma** (math-model 023).  `v` a unit vector; three pairs of orthogonal lines `l i`, `l' i` in
the plane orthogonal to `v` (the leaves of a star); two bases `e`, `f` without a ray orthogonal to `v`, such
that `e i`, and also `f i`, is orthogonal to `l i` or to `l' i`.  Then `f` is the image of `e` under one of the
four quarter-turns about `v`, with the same numbering.  (`turn (-v)` is the quarter-turn in the other sense.) -/
def OrbitLemma : Prop :=
  ∀ (v : E) (l l' e f : Fin 3 → E), ‖v‖ = 1 → (∀ i, l i ≠ 0) → (∀ i, l' i ≠ 0) →
    (∀ i, ⟪v, l i⟫_ℝ = 0) → (∀ i, ⟪v, l' i⟫_ℝ = 0) → (∀ i, ⟪l i, l' i⟫_ℝ = 0) →
    (∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0) → (∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) →
    (∀ i, ⟪v, e i⟫_ℝ ≠ 0) → (∀ i, ⟪v, f i⟫_ℝ ≠ 0) →
    (∀ i, ⟪e i, l i⟫_ℝ = 0 ∨ ⟪e i, l' i⟫_ℝ = 0) → (∀ i, ⟪f i, l i⟫_ℝ = 0 ∨ ⟪f i, l' i⟫_ℝ = 0) →
    (∀ i, Par (f i) (e i)) ∨ (∀ i, Par (f i) (turn v (e i))) ∨ (∀ i, Par (f i) (half v (e i))) ∨
      ∀ i, Par (f i) (turn (-v) (e i))

/-- **At most four bases saturate a star** (math-model 023), for any list `T` of bases of different rays and
any ray `c` in exactly three of them: among pairwise disjoint bases of `T` that are disjoint from the star,
at most four have three right angles with its leaves. -/
def AtMostFour : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (c : V), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → (NoFourfold.through T c).card = 3 →
    ∀ S ⊆ T, (∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint B C) →
      (∀ B ∈ S, ∀ s ∈ NoFourfold.through T c, Disjoint s B) →
      (∀ B ∈ S, 3 ≤ NoFourfold.e (orthGraph x) T (NoFourfold.leaves T c) B) → S.card ≤ 4

/-- **math-model 023 for a full list of bases**: if every orthogonal triple of the rays is in `T`, there is a
colouring. -/
def FullTheorem : Prop :=
  TwoStarsTheorem → ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V),
    IsTwoStars x T v w → (∀ t, (orthGraph x).IsNClique 3 t → t ∈ T) → ¬GraphUncolourable (orthGraph x) T

/-- **math-model 023**: eleven triples of `T` cover 29 rays, two rays lie in three of them each and in none
together.  Then there is a colouring, whatever other right angles, other bases and other rays there are. -/
def MainTheorem : Prop :=
  TwoStarsTheorem → Savings → ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V),
    IsTwoStars x T v w → ¬GraphUncolourable (orthGraph x) T

end TwoStarsOut
