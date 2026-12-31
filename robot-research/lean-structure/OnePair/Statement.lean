import OneSide.Statement

/-!
# One exceptional pair and a component with eighteen rays: definitions (math-model 051d)

Definitions only.  Theorems: `Small.lean`, `Component.lean`, `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space).  From `BowTies`: `IsRays y` (nonzero vectors on different lines), `Orth y a b`
(a right angle), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a right angle, one in every
base that consists of rays of `S`).  From `FifteenActive`: `Forced y v` (`v` is 0 in every colouring).  From `OneCut`:
`RayCritical x`, `ForbidsZeroZero y a b` (no colouring has both `a` and `b` 0), `AllZero x S v`.  From `OneSide`:
`horizontal x v` (the rays at a right angle to `v`), `active x v` (the others, without `v`), `outside x v` (the graph
`G - N[v]`), `part K` (the rays of a component), `side x v A` (`v`, the horizontal rays and `A`), `Choice`, `Extends`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide FifteenActive

namespace OnePair

/-- Two horizontal rays that are different and not at a right angle. -/
structure Two {V : Type} (x : V → E) (v h k : V) : Prop where
  left : Orth x v h
  right : Orth x v k
  ne : h ≠ k
  apart : ¬Orth x h k

/-- **The horizontal pair theorem** (a statement; proved in `Main.lean` from the searches).  Finitely many rays with a ray
`v` that is 0 in every colouring, and at most 17 active rays.  Among the pairs of different horizontal rays that are not at
a right angle at most one forbids 00; with at most 16 active rays none does. -/
def HorizontalPairs : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), IsRays y → FifteenActive.Forced y v → (active y v).ncard ≤ 17 →
    (∀ h k h' k', Two y v h k → Two y v h' k' → ForbidsZeroZero y h k → ForbidsZeroZero y h' k' → s(h, k) = s(h', k')) ∧
    ((active y v).ncard ≤ 16 → ∀ h k, Two y v h k → ¬ForbidsZeroZero y h k)

/-- `S` is a possible set of horizontal 1s and does not extend over `B`. -/
def Bad {V : Type} (x : V → E) (v : V) (B S : Set V) : Prop := Choice x v S ∧ ¬Extends x v B S

/-! ### The search at seventeen active rays -/

/-- Two directions at right angles to `p`, not on one line and not at a right angle to each other. -/
structure TwoDir (p m m' : E) : Prop where
  left_ne : m ≠ 0
  right_ne : m' ≠ 0
  left : ⟪m, p⟫_ℝ = 0
  right : ⟪m', p⟫_ℝ = 0
  apart : ⟪m, m'⟫_ℝ ≠ 0
  lines : ¬Dir m m'

/-- **At most one unordered pair of lines** in the plane at right angles to `p`, not at a right angle, fails `R`. -/
def AtMostOne (p : E) (R : E → E → Prop) : Prop :=
  ∀ m m' k k', TwoDir p m m' → TwoDir p k k' → ¬R m m' → ¬R k k' → Dir m k ∧ Dir m' k' ∨ Dir m k' ∧ Dir m' k

/-- The set `S` of active rays leaves room for a 1 on `m` (as in `ForcedOne.PrescribedAt17`): `m` is at a right angle to
no ray of `S`, and to no third ray `h` of a pair spanning `p` outside `S`. -/
def Leaves {W : Type} (y : W → E) (p : E) (S : Set W) (m : E) : Prop :=
  (∀ a ∈ S, ⟪m, y a⟫_ℝ ≠ 0) ∧ ∀ b d, EighteenActive.SpanPair y p b d → b ∉ S → d ∉ S → ∀ h : E, h ≠ 0 →
    ⟪h, y b⟫_ℝ = 0 → ⟪h, y d⟫_ℝ = 0 → ⟪m, h⟫_ℝ ≠ 0

/-- **The search at 17 for pairs** (`joint_17.py`, the 57 minimal graphs), only ever a hypothesis.  A minimal proof with 17
active rays has, for every pair of directions at right angles to the state `p` (different lines, not at a right angle),
with at most one exception, a selection that leaves room for a 1 on both.  (It contains `ForcedOne.PrescribedAt17`:
`prescribedAt17_of_pairs`.  The exception occurs: `num/sharp.py`.) -/
def PairsAt17 : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), EighteenActive.Minimal 17 y p C →
    AtMostOne p fun m m' => ∃ S : Set W, EighteenActive.Selection y p S ∧ Leaves y p S m ∧ Leaves y p S m'

end OnePair
