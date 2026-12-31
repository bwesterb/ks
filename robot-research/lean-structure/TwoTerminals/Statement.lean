import SevenApart.Statement

/-!
# Two prescribed rays: definitions (math-model 027f, 027g)

Definitions only.  Main theorems: `Main.lean` (two, three, four bases), `FiveMain.lean` (five bases); controls: `Examples.lean`.
From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines;
`IsBase x t`: `t` consists of three rays, pairwise at a right angle; `NoRightAngle x c`: no two different members of `c` are at a
right angle; `cosSq v a`: the squared cosine of the angle between `v` and `a`; `SevenApart.Uncolourable x F`: no set without a right
angle has a ray in every base of `F`; `SevenApart.NoSquare G`: the graph has no cycle of length four.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace TwoTerminals

/-- The rays `a` and `b` can both be 1: some set of rays without a right angle contains `a`, `b` and a ray of every base of `F`.
(It cannot contain two rays of a base.) -/
def Extends {V : Type} (x : V → E) (a b : V) (F : Finset (Finset V)) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ a ∈ c ∧ b ∈ c ∧ ∀ t ∈ F, ∃ y ∈ t, y ∈ c

/-- `|cos|` of the angle between two vectors: `|x·y|` for unit representatives. -/
noncomputable def absCos (u w : E) : ℝ := √(cosSq u w)

/-- The function `H_p(t)` of 027f. -/
noncomputable def HH (p t : ℝ) : ℝ := p ^ 3 / (1 - p ^ 2) + 4 * (1 - p) * (t ^ 4 - t ^ 3) + 3 * p * t ^ 2 - 2 * p * t

/-- `p` is a zero of the minimum of `H_p` on `[0, 1]`. -/
def IsRoot (p : ℝ) : Prop := (∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ HH p t) ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ HH p t = 0

end TwoTerminals
