import Cutting.Statement
import ThreeSquares.Statement

/-!
# Seven bases force more than twenty degrees of separation: definitions (math-model 027e)

Definitions only.  Main theorems: `Main.lean`; controls: `Examples.lean`.
From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines;
`IsBase x t`: `t` consists of three rays, pairwise at a right angle; `NoRightAngle x c`: no two different members of `c` are at a
right angle; `cosSq v a`: the squared cosine of the angle between `v` and `a` (the *height* `c(a) = |v·a|²` of the text).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

/-- No cycle of length four: two different points have at most one common neighbour. -/
def NoSquare {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a

/-- **`m` bases leave the margin `d`**: for every pole `v` and every list of at most `m` bases there is a set of rays, no two at a
right angle, that has a ray in each of these bases and whose rays all have height `> d`.  Extra rays, and bases that are not in
the list, are allowed. -/
def Margin (m : ℕ) (d : ℝ) : Prop :=
  ∀ (V : Type) (x : V → E) (v : E) (F : Finset (Finset V)), IsRays x → v ≠ 0 → (∀ t ∈ F, IsBase x t) → F.card ≤ m →
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, d < cosSq v (x a)

/-- The list `F` of bases has no colouring: no set of rays without a right angle has a ray in every base of `F`. -/
def Uncolourable {V : Type} (x : V → E) (F : Finset (Finset V)) : Prop :=
  ∀ c : Set V, NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

end SevenApart
