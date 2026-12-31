import WindingNumber.Statement
import Cutting.Statement
import Exchange.Statement

/-!
# The angular cost of switching off marked rays: definitions (math-model 065b)

Definitions only.  Theorems: `Main.lean` (READ THIS); examples and controls: `Examples.lean`; other caps, other marks: `General.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at a right angle;
`Cutting.IsRays x`: the vectors `x v` are nonzero and on different lines; `Cutting.NoRightAngle x c`: no two members of `c` are at a right angle.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting

namespace AngularCost

variable {V : Type}

/-- **The angle between the lines** of `p` and `v`, in `[0, π/2]`. -/
noncomputable def lineAngle (p v : E) : ℝ := Real.arccos (|⟪p, v⟫_ℝ| / (‖p‖ * ‖v‖))

/-- **The marked rays `A` can all be 0**: a set `c` of rays (the 1s) without a right angle contains no ray of `A` and meets every required base (every member
of the finite set `T`).  All right angles between the rays count, also those outside `T`. -/
def CanSwitchOff (x : V → E) (T : Finset (Finset V)) (A : Set V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ (∀ a ∈ A, a ∉ c) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- `r(s)`: the number of required bases through `s`. -/
noncomputable def times (T : Finset (Finset V)) (s : V) : ℕ := (T.filter fun t => s ∈ t).card

/-- The marked rays that lie in a required base. -/
noncomputable def usedMarks (T : Finset (Finset V)) (A : Set V) : Finset V := (T.biUnion id).filter fun s => s ∈ A

/-- **The cost of a mark at the angle `θ`**: `asin (tan² θ)`. -/
noncomputable def cost (p v : E) : ℝ := Real.arcsin (Real.tan (lineAngle p v) ^ 2)

/-- **The hypotheses of the theorem**: `p` is a unit vector, the members of `T` are bases of nonzero vectors, every ray of `A` is less than 45 degrees from `p`,
and every required base contains a ray of `A` (then exactly one: `Capped.exactly_one`). -/
structure Capped (x : V → E) (T : Finset (Finset V)) (A : Set V) (p : E) : Prop where
  unit : ‖p‖ = 1
  ne_zero : ∀ v, x v ≠ 0
  base : ∀ t ∈ T, IsBase x t
  cap : ∀ s ∈ A, lineAngle p (x s) < Real.pi / 4
  marked : ∀ t ∈ T, ∃ s ∈ t, s ∈ A

/-- `f`: half the angular length that a ray at the angle `θ` from the pole loses: `asin (cot² θ)` outside the cap of 45 degrees, `π/2` inside. -/
noncomputable def tilt (p v : E) : ℝ :=
  if Real.pi / 4 < lineAngle p v then Real.arcsin ((Real.cos (lineAngle p v) / Real.sin (lineAngle p v)) ^ 2) else Real.pi / 2

/-! ### The equality examples (section 1)

`p, a, b` is an orthonormal frame, `m = 4 n + 3`.  The rays are numbered by a ring (`Fin 2`), a place `k` in `ZMod m`, and a slot: `0` high, `1` low, `2` marked. -/

/-- The horizontal unit vector `e(φ)`. -/
noncomputable def horiz (a b : E) (φ : ℝ) : E := Real.cos φ • a + Real.sin φ • b

/-- `sin δ`, `δ = π/(2m)`. -/
noncomputable def height (m : ℕ) : ℝ := Real.sin (Real.pi / (2 * m))

/-- The longitude `k λ`, `λ = π/2 + π/(2m)`, plus a quarter turn on the second ring. -/
noncomputable def longitude (m : ℕ) (r : Fin 2) (k : ZMod m) : ℝ := (k.val : ℝ) * (Real.pi / 2 + Real.pi / (2 * m)) + if r = 0 then 0 else Real.pi / 2

/-- The three rays of the base at the longitude `φ`: high `u e(φ) + t p`, low `e(φ + π/2)`, marked `-t e(φ) + u p`, with `t² = s/(1+s)`, `u² = 1/(1+s)`. -/
noncomputable def slotRay (p a b : E) (s φ : ℝ) (i : Fin 3) : E :=
  ![Real.sqrt (1 / (1 + s)) • horiz a b φ + Real.sqrt (s / (1 + s)) • p, horiz a b (φ + Real.pi / 2),
    -Real.sqrt (s / (1 + s)) • horiz a b φ + Real.sqrt (1 / (1 + s)) • p] i

/-- The numbers of the rays of an example. -/
abbrev Place (m : ℕ) : Type := Fin 2 × ZMod m × Fin 3

/-- **The rays of the example** of size `m`. -/
noncomputable def ringRay (p a b : E) (m : ℕ) (v : Place m) : E := slotRay p a b (height m) (longitude m v.1 v.2.1) v.2.2

/-- The base number `k` of the ring `r`. -/
def ringBase (m : ℕ) (r : Fin 2) (k : ZMod m) : Finset (Place m) := {(r, k, 0), (r, k, 1), (r, k, 2)}

/-- The `2 m` required bases of the example. -/
noncomputable def ringBases (m : ℕ) [NeZero m] : Finset (Finset (Place m)) := Finset.univ.image fun q : Fin 2 × ZMod m => ringBase m q.1 q.2

/-- The marks of the example. -/
def ringMarks (m : ℕ) : Set (Place m) := {v | v.2.2 = 2}

/-- The least common radius of `N` bases: `atan √(sin (π/N))`. -/
noncomputable def leastRadius (N : ℕ) : ℝ := Real.arctan (Real.sqrt (Real.sin (Real.pi / N)))

/-- **Two odd rings of the same size**: up to the names of the rays and the lengths of the vectors, the bases of `T` are those of the example of size `m`,
and its marks are the rays of `A` in them. -/
structure IsTwoRings (x : V → E) (T : Finset (Finset V)) (A : Set V) (p a b : E) (m : ℕ) [NeZero m] (F : Place m → V) : Prop where
  inj : Function.Injective F
  ray : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x (F v) = r • ringRay p a b m v
  bases : T = (ringBases m).image fun t => t.image F
  marks : ∀ v, F v ∈ A ↔ v ∈ ringMarks m

end AngularCost
