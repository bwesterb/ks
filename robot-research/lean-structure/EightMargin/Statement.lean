import SevenApart.Statement
import Cutting.Statement

/-!
# Eight bases leave a margin above the equator: definitions (math-model 027d)

Definitions only.  Main theorems: `Main.lean`; larger margin and pairs: `General.lean`; controls: `Examples.lean`.
The theorem is `SevenApart.Margin 8 (1 / 3200)`: for every pole `v ≠ 0` and every list of at most eight bases there is a set of rays, no
two at a right angle, with a ray in each of these bases, all of whose rays `a` have `cosSq v (x a) > 1 / 3200` (`c(a)` in the text).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace EightMargin

/-- `a` is a horizontal ray of the list `F`: it lies in a base of `F` and is perpendicular to the pole `v`. -/
def Horizontal {V : Type} (x : V → E) (v : E) (F : Finset (Finset V)) (h : V) : Prop :=
  (∃ t ∈ F, h ∈ t) ∧ ⟪v, x h⟫_ℝ = 0

/-- **The list `F` forces the pole `v` to 0**: every set of rays without a right angle that has a ray in each base of `F` has a ray at a
right angle with `v`.  (`v` is a vector and need not be one of the rays.) -/
def ForcesPole {V : Type} (x : V → E) (v : E) (F : Finset (Finset V)) : Prop :=
  ∀ c : Set V, NoRightAngle x c → (∀ t ∈ F, ∃ a ∈ t, a ∈ c) → ∃ a ∈ c, ⟪v, x a⟫_ℝ = 0

/-- A context: a base, or two rays at a right angle whose common normal has height at most `d`. -/
def IsContext {V : Type} (x : V → E) (v : E) (d : ℝ) (t : Finset V) : Prop :=
  IsBase x t ∨ ∃ a ∈ t, ∃ b ∈ t, (∀ c ∈ t, c = a ∨ c = b) ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 ∧
    ∀ n : E, ⟪x a, n⟫_ℝ = 0 → ⟪x b, n⟫_ℝ = 0 → cosSq v n ≤ d

end EightMargin
