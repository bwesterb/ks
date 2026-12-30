import ForcedOne.Statement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Deleting one ray and one edge: definitions (math-model 051)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (a Kochen-Specker system), `orthGraph x` (all right angles),
`Needed G q` (`G` without the vertex `q` has a colouring).  From `BowTies`: `IsRays y` (nonzero vectors on different
lines), `Orth y a b` (a right angle), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a
right angle, one in every base that consists of rays of `S`).

The four *small type bounds* of the text:
1. `ThreeLoose.ZeroNeeds N`: a forced 0 needs `N` rays;
2. `ForcedOne.OneNeeds N`: a forced 1 needs `N` rays;
3. `ZeroZeroNeeds N`: forbidding 00 on two rays needs `N` rays;
4. `OneZeroNeeds N`: forbidding 10 on two rays needs `N` rays.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace OneCut

/-- **A ray-critical system**: no colouring, but deleting any one ray leaves a colouring. -/
structure RayCritical {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  needed : ∀ q, Needed (orthGraph x) q

/-- The graph `G - v`: all rays but `v`, joined if at a right angle. -/
def without {V : Type} (x : V → E) (v : V) : SimpleGraph {w // w ≠ v} :=
  (orthGraph x).comap Subtype.val

/-- The rays `y` forbid 00 on `a`, `b`: no colouring has both 0. -/
def ForbidsZeroZero {Y : Type} (y : Y → E) (a b : Y) : Prop :=
  ∀ c, IsColouring y Set.univ c → a ∈ c ∨ b ∈ c

/-- The rays `y` forbid 10 on `a`, `b`: whenever `a` is 1, so is `b`. -/
def ForbidsOneZero {Y : Type} (y : Y → E) (a b : Y) : Prop :=
  ∀ c, IsColouring y Set.univ c → a ∈ c → b ∈ c

/-- "Forbidding 00 on two different rays needs at least `N` rays." -/
def ZeroZeroNeeds (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), IsRays y → a ≠ b → ForbidsZeroZero y a b → N ≤ Fintype.card Y

/-- "Forbidding 10 on two different rays needs at least `N` rays." -/
def OneZeroNeeds (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), IsRays y → a ≠ b → ForbidsOneZero y a b → N ≤ Fintype.card Y

/-- No cycle of length four (induced or not): two different points have at most one common neighbour. -/
def NoSquare {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a

/-! ### Two sides and their types -/

/-- `A` and `B` are the two *sides* at `v`: together all rays, only `v` in common, each with a further ray, and all
right angles between a ray `a` of `A` and a ray `b` of `B`, both different from `v`, are pairs with `R a b`. -/
structure Sides {V : Type} (x : V → E) (v : V) (A B : Set V) (R : V → V → Prop) : Prop where
  cover : ∀ w, w ∈ A ∨ w ∈ B
  left : v ∈ A
  right : v ∈ B
  meet : ∀ w, w ∈ A → w ∈ B → w = v
  moreA : ∃ a ∈ A, a ≠ v
  moreB : ∃ b ∈ B, b ≠ v
  cross : ∀ a ∈ A, ∀ b ∈ B, a ≠ v → b ≠ v → Orth x a b → R a b

/-- No right angle across. -/
def noEdge {V : Type} : V → V → Prop := fun _ _ => False

/-- The only right angle across is `p`-`q`. -/
def oneEdge {V : Type} (p q : V) : V → V → Prop := fun a b => a = p ∧ b = q

section types
variable {V : Type} (x : V → E) (A : Set V)

/-- `a` is 0 in every colouring of the side `A`. -/
def AllZero (a : V) : Prop := ∀ c, IsColouring x A c → a ∉ c

/-- `a` is 1 in every colouring of the side `A`. -/
def AllOne (a : V) : Prop := ∀ c, IsColouring x A c → a ∈ c

/-- 00 is forbidden on `a`, `b` in the side `A`. -/
def No00 (a b : V) : Prop := ∀ c, IsColouring x A c → a ∈ c ∨ b ∈ c

/-- 10 is forbidden on `a`, `b` in the side `A`. -/
def No10 (a b : V) : Prop := ∀ c, IsColouring x A c → a ∈ c → b ∈ c

end types

end OneCut
