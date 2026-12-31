import StarsApart.Main
import ThreeTerminals.Integer

/-!
# Three centres: definitions (math-model 056bs, "A sharp three-centre obstruction to 000")

Definitions only.  Theorems: `Main.lean` (READ THIS); the example: `Examples.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `Cutting.IsRays x`: the vectors `x a`, `a : V`, are nonzero and on different lines (`V` may be
infinite); `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at a right angle; `Cutting.NoRightAngle x c`: no two members of `c`
(the rays with the value 1) are at a right angle.  **All** right angles of the family count; only the bases of the list `T` need a 1.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace ThreeCentres

variable {V : Type}

/-- **`X = Y = Z = 0` is possible**: some set `c` of rays without a right angle contains none of `X`, `Y`, `Z` and a ray of every base of the list `T`.
(Then every base of `T` has exactly one ray in `c`.) -/
def AllZero (x : V → E) (T : Finset (Finset V)) (X Y Z : V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ X ∉ c ∧ Y ∉ c ∧ Z ∉ c ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- Three different rays, no two at a right angle (the terminals). -/
structure Terminals (x : V → E) (X Y Z : V) : Prop where
  rays : IsRays x
  neXY : X ≠ Y
  neXZ : X ≠ Z
  neYZ : Y ≠ Z
  XY : ⟪x X, x Y⟫_ℝ ≠ 0
  XZ : ⟪x X, x Z⟫_ℝ ≠ 0
  YZ : ⟪x Y, x Z⟫_ℝ ≠ 0

/-- **Three stars**: the terminals are the centres, and every base of the finite list `T` contains a centre (it cannot contain two).  The stars may
have leaves in common, and the three common perpendiculars of the centres may be one and the same ray. -/
structure Centred (x : V → E) (X Y Z : V) (T : Finset (Finset V)) : Prop extends Terminals x X Y Z where
  base : ∀ t ∈ T, IsBase x t
  centre : ∀ t ∈ T, X ∈ t ∨ Y ∈ t ∨ Z ∈ t

open Classical in
/-- The bases of the list through `X`: the star of `X`. -/
noncomputable def star (T : Finset (Finset V)) (X : V) : Finset (Finset V) := T.filter fun t => X ∈ t

open Classical in
/-- The rays covered by the list `T`. -/
noncomputable def covered (T : Finset (Finset V)) : Finset V := T.biUnion id

open Classical in
/-- The centres and all rays of the bases. -/
noncomputable def allRays (T : Finset (Finset V)) (X Y Z : V) : Finset V := {X, Y, Z} ∪ covered T

/-- **The extra pairs off `D`**: unordered pairs of rays of the listed bases, none of them in `D`, at a right angle and not together in a listed
base. -/
def extras (x : V → E) (T : Finset (Finset V)) (D : Set V) : Set (Sym2 V) :=
  {e | ∃ a ∈ covered T, ∃ b ∈ covered T, a ∉ D ∧ b ∉ D ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ (∀ t ∈ T, ¬(a ∈ t ∧ b ∈ t)) ∧ e = s(a, b)}

end ThreeCentres
