import CosineField.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Card

/-!
# Square classes of the turns: definitions

Definitions only.  Texts: `math-model/turn-fields/081-five-norm-classes.md` and `081b-four-independent-angles.md`.

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (the vectors `x v`, `v : V`, are nonzero, on different lines and have
no colouring; `V` may be infinite).  From `CosineField`: `cosSq p q`, the squared cosine of the angle between two lines.

A square class of positive rational numbers is given by its squarefree whole number `s`: the class is `{s r² : r ≠ 0}`.
-/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace FiveClasses

variable {V : Type}

/-- All squared cosines between rays of the family are rational. -/
def RationalSquaredCosines (x : V → E) : Prop := ∀ v w, ∃ q : ℚ, cosSq (x v) (x w) = q

/-- `y` and `z` are neighbours of `v` in two different frames through `v`: different rays at a right angle to `v` that are
not at a right angle to each other.  So each such pair compares two frames that share the ray `v`. -/
structure IsTurn (x : V → E) (v y z : V) : Prop where
  left : ⟪x v, x y⟫_ℝ = 0
  right : ⟪x v, x z⟫_ℝ = 0
  ne : y ≠ z
  not_orth : ⟪x y, x z⟫_ℝ ≠ 0

/-- The angle `θ` of the turn. -/
noncomputable def turnAngle (x : V → E) (y z : V) : ℝ := InnerProductGeometry.angle (x y) (x z)

/-- The real number `t` is `s r²` with `r ≠ 0` rational. -/
def InClass (s : ℚ) (t : ℝ) : Prop := ∃ r : ℚ, r ≠ 0 ∧ t = s * r ^ 2

/-- `θ` is a rational multiple of `π`. -/
def RationalAngle (θ : ℝ) : Prop := ∃ r : ℚ, θ = r * Real.pi

/-- The square classes of the numbers `tan² θ`, over all turns `θ` of the family. -/
def turnClasses (x : V → E) : Set ℕ :=
  {s | Squarefree s ∧ ∃ v y z, IsTurn x v y z ∧ InClass s (Real.tan (turnAngle x y z) ^ 2)}

/-- The square classes of `tan² θ` over the turns `θ` that are irrational in units of `π`. -/
def irrationalTurnClasses (x : V → E) : Set ℕ :=
  {s | Squarefree s ∧ ∃ v y z, IsTurn x v y z ∧ ¬RationalAngle (turnAngle x y z) ∧
    InClass s (Real.tan (turnAngle x y z) ^ 2)}

/-- The ray with whole-number coordinates `z`. -/
noncomputable def intRay (z : Fin 3 → ℤ) : E := WithLp.toLp 2 fun i => (z i : ℝ)

/-- The squared length of `z`. -/
def normSq (z : Fin 3 → ℤ) : ℤ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

/-- The squarefree parts of the squared lengths of the rays `z v`. -/
def normClasses (z : V → Fin 3 → ℤ) : Set ℕ :=
  {s | Squarefree s ∧ ∃ v, ∃ t : ℤ, normSq (z v) = s * t ^ 2}

/-- The rational rank modulo `π` of all turns: the dimension over `ℚ` of the span of their images in `ℝ / ℚπ`. -/
noncomputable def turnRank (x : V → E) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ
    ((Submodule.span ℚ {Real.pi}).mkQ '' {θ | ∃ v y z, IsTurn x v y z ∧ θ = turnAngle x y z}))

end FiveClasses
