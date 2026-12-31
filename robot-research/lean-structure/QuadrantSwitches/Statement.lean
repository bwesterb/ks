import BowTies.Statement
import Mathlib.Data.ZMod.Basic

/-!
# Switching one projection class at a time: definitions (math-model 051l)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

`x : V → E` with `BowTies.IsRays x`: finitely many different rays of ℝ³ (nonzero vectors on different lines).  All right
angles count.  `T` is a list of bases (`Bases x T`); the text has the list `allBases x` of *all* bases, but every
statement holds for a shorter list, if already the bases of that list prevent `v = 0`.

The text looks from a ray `v` of the set.  Here the point of view is any vector `p ≠ 0`; the text is `p = x v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies

namespace QuadrantSwitches

variable {V : Type}

/-! ### The hypothesis -/

/-- Every member of the list is a base: three different rays, pairwise at right angles. -/
def Bases (x : V → E) (T : Finset (Finset V)) : Prop := ∀ t ∈ T, (orthGraph x).IsNClique 3 t

/-- All bases of the set of rays. -/
noncomputable def allBases [Fintype V] (x : V → E) : Finset (Finset V) := (orthGraph x).cliqueFinset 3

/-- **`v` cannot receive zero**: no choice `c` of the 1s, without two rays at a right angle, leaves `v` at 0 and has
a 1 in every base. -/
def CannotBeZero [Fintype V] (x : V → E) (v : V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) → v ∉ c → ∃ t ∈ allBases x, ∀ u ∈ t, u ∉ c

/-- The same for a list `T` of bases and a direction `p`: no choice of 1s, none of them on the line of `p`, meets every
base of `T`.  If no ray lies on the line of `p`, this says that the bases `T` have no colouring. -/
def Blocks (x : V → E) (T : Finset (Finset V)) (p : E) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) → (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) →
    ∃ t ∈ T, ∀ u ∈ t, u ∉ c

/-! ### Horizontal and active rays, untouched bases -/

/-- `h` is horizontal: at a right angle to `p`. -/
def Horizontal (x : V → E) (p : E) (h : V) : Prop := ⟪p, x h⟫_ℝ = 0

/-- `u` is active: neither horizontal nor on the line of `p`. -/
def Active (x : V → E) (p : E) (u : V) : Prop := ⟪p, x u⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, x u ≠ r • p

/-- The untouched bases of the list: no ray of the base is horizontal.  (Then all three are active.) -/
noncomputable def untouched (x : V → E) (T : Finset (Finset V)) (p : E) : Finset (Finset V) :=
  {t ∈ T | ∀ u ∈ t, ⟪p, x u⟫_ℝ ≠ 0}

/-- `d(u)`: the number of untouched bases that contain `u`. -/
noncomputable def mult (x : V → E) (T : Finset (Finset V)) (p : E) (u : V) : ℕ := {t ∈ untouched x T p | u ∈ t}.card

/-- The number of untouched bases that contain a neighbour of `h` (a ray at a right angle to `h`). -/
noncomputable def meeting (x : V → E) (T : Finset (Finset V)) (p : E) (h : V) : ℕ :=
  {t ∈ untouched x T p | ∃ u ∈ t, Orth x h u}.card

/-- The different rays that occur in untouched bases. -/
noncomputable def usedRays (x : V → E) (T : Finset (Finset V)) (p : E) : Finset V := (untouched x T p).biUnion id

/-! ### Groups -/

/-- `h` and `h'` are the same horizontal ray or a perpendicular pair of horizontals. -/
def Mates (x : V → E) (p : E) (h h' : V) : Prop :=
  Horizontal x p h ∧ Horizontal x p h' ∧ (h = h' ∨ Orth x h h')

/-- **The groups of active rays**: `u` and `w` are equal, or have a common horizontal neighbour, or horizontal
neighbours that are perpendicular to each other. -/
def SameGroup (x : V → E) (p : E) (u w : V) : Prop :=
  Active x p u ∧ Active x p w ∧ (u = w ∨ ∃ h h', Mates x p h h' ∧ Orth x h u ∧ Orth x h' w)

/-! ### Quadrants -/

/-- `a`, `b` are orthonormal and at right angles to `p`: a choice of the four quadrants of the horizontal plane. -/
structure Axes (p a b : E) : Prop where
  norm_a : ‖a‖ = 1
  norm_b : ‖b‖ = 1
  ab : ⟪a, b⟫_ℝ = 0
  pa : ⟪p, a⟫_ℝ = 0
  pb : ⟪p, b⟫_ℝ = 0

/-- The quadrant 0, 1, 2, 3 of the plane vector `(X, Y)`; every quadrant contains its first border and not its last. -/
noncomputable def quad (X Y : ℝ) : ZMod 4 :=
  if 0 < X ∧ 0 ≤ Y then 0 else if X ≤ 0 ∧ 0 < Y then 1 else if X < 0 ∧ Y ≤ 0 then 2 else 3

/-- The angle of `(X, Y)` modulo 90 degrees, given by its tangent in `[0, ∞)`. -/
noncomputable def residue (X Y : ℝ) : ℝ := if quad X Y = 0 ∨ quad X Y = 2 then Y / X else -X / Y

/-- `1` or `-1`, so that the multiple of `y` points to the side of `p`. -/
noncomputable def side (p y : E) : ℝ := if ⟪p, y⟫_ℝ < 0 then -1 else 1

/-- **The quadrant of a ray** `y`: that of the horizontal projection of the vector on the ray that points to the side of `p`. -/
noncomputable def quadrant (p a b y : E) : ZMod 4 := quad (side p y * ⟪y, a⟫_ℝ) (side p y * ⟪y, b⟫_ℝ)

/-- The tangent of the angle modulo 90 degrees of the same projection. -/
noncomputable def angle (p a b y : E) : ℝ := residue (side p y * ⟪y, a⟫_ℝ) (side p y * ⟪y, b⟫_ℝ)

/-- **The weight `w_j`** of the group of `u`: the sum of `d(w)` over the members `w` of the group in quadrant `j`. -/
noncomputable def weight [Fintype V] (x : V → E) (T : Finset (Finset V)) (p a b : E) (u : V) (j : ZMod 4) : ℕ :=
  ∑ w with SameGroup x p u w ∧ quadrant p a b (x w) = j, mult x T p w

/-- The vector `y` turned by 90 degrees about `p` (from `a` towards `b`). -/
noncomputable def turned (p a b y : E) : E :=
  (-⟪y, b⟫_ℝ) • a + ⟪y, a⟫_ℝ • b + ⟪y, ‖p‖⁻¹ • p⟫_ℝ • (‖p‖⁻¹ • p)

/-! ### Section 4 -/

/-- The arrows of section 4 for the colours `i`, `j`: from the `i`-ray to the `j`-ray of a perpendicular active pair, and
back if both are in an untouched base. -/
def Arrow (x : V → E) (T : Finset (Finset V)) (p : E) (k : V → ZMod 4) (i j : ZMod 4) (u w : V) : Prop :=
  Active x p u ∧ Active x p w ∧ Orth x u w ∧
    (k u = i ∧ k w = j ∨ k u = j ∧ k w = i ∧ ∃ t ∈ untouched x T p, u ∈ t ∧ w ∈ t)

/-- One step on a path: inside a group, or along an arrow. -/
def PathStep (x : V → E) (T : Finset (Finset V)) (p : E) (k : V → ZMod 4) (i j : ZMod 4) (u w : V) : Prop :=
  SameGroup x p u w ∨ Arrow x T p k i j u w

end QuadrantSwitches
