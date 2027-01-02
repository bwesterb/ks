import WeightedCircle.Share
import Mates.Main
import BowTies.Statement

/-!
# The weighted-circle inequality (math-model 077f): definitions

`x` a finite family of nonzero vectors (parallel ones are allowed), `w` natural weights.
-/

open scoped InnerProductSpace
open Classical

namespace WeightedCircle

open TriangleRules (E)
open Independent Polygon

variable {V : Type} [Fintype V]

/-- No two members of `S` are at a right angle. -/
def Indep (x : V → E) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0

/-- The rays at a right angle to `v`. -/
noncomputable def nbrs (x : V → E) (v : V) : Finset V := Finset.univ.filter fun y => ⟪x v, x y⟫_ℝ = 0

/-- The length `n` of the list of `v`: every neighbour `y` counts `min (w v) (w y)` times. -/
noncomputable def len (x : V → E) (w : V → ℕ) (v : V) : ℕ := ∑ y ∈ nbrs x v, min (w v) (w y)

/-- **The list of the circle of `v`**: `b, c` complete the ray of `v` to an orthonormal frame, the entry `j < n` is the neighbour `σ j`, on the line at the
angle `ψ j` of the plane of `b, c`; the angles increase (weakly), one turn is `π`, and every neighbour `y` occurs `min (w v) (w y)` times. -/
structure CircleList (x : V → E) (w : V → ℕ) (v : V) (b c : E) (ψ : ℕ → ℝ) (σ : ℕ → V) : Prop where
  frame : Frame (‖x v‖⁻¹ • x v) b c
  turn : len x w v ≠ 0 → Turn ψ (len x w v)
  place : ∀ j < len x w v, ∃ s : ℝ, s ≠ 0 ∧ x (σ j) = s • (Real.cos (ψ j) • b + Real.sin (ψ j) • c)
  times : ∀ y ∈ nbrs x v, ((Finset.range (len x w v)).filter fun j => σ j = y).card = min (w v) (w y)

/-- **`L`**, in one formula: `∑ f (tᵢ)`, `tᵢ` the distance from the entry `i` to the entry `i + min r n`, `f t = (2/π) asin (sin (t/2) / √2)`.
For `n ≥ r` this is the text; for `n < r` all `tᵢ = π` and the sum is `n / 2` (`loss_few`). -/
noncomputable def loss (ψ : ℕ → ℝ) (n r : ℕ) : ℝ := ∑ i ∈ Finset.range n, ft (ψ (i + min r n) - ψ i)

/-- The strength of `v` at the pole `p`: the square of `⟪p, x v⟫ / ‖x v‖`. -/
noncomputable def strength (x : V → E) (p : E) (v : V) : ℝ := ⟪p, x v⟫_ℝ ^ 2 / ‖x v‖ ^ 2

end WeightedCircle
