import Cutting.Statement
import TenRequired.Statement

/-!
# One full triple and eight binary pairs always extend: definitions (math-model 056ah)

Definitions only.  Theorems: `Projection.lean` (section 1), `Sharp.lean` (its bound is best possible), `Full.lean` (sections 2 to 4),
`Main.lean` (the theorem for rays); controls: `Examples.lean`.

`P` is any real inner product space.  In the text `P` is the horizontal plane; no proof uses that its dimension is two.
-/

open scoped InnerProductSpace

namespace OneFullTriple

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-! ### Slopes, conflicts, binary pairs -/

/-- **The opposite option** `a* = -a / |a|²`. -/
noncomputable def opp (a : P) : P := -((‖a‖ ^ 2)⁻¹ • a)

/-- Two slopes **conflict** (are blocked by each other): their inner product is `-1`, so the rays are at a right angle. -/
def Conflict (u w : P) : Prop := ⟪u, w⟫_ℝ = -1

/-- A set of slopes without a conflict. -/
def Free (c : Set P) : Prop := ∀ u ∈ c, ∀ w ∈ c, ¬Conflict u w

/-- `a` is an option of one of the binary pairs `{T, T*}`, `T ∈ A`. -/
def IsOption (A : Finset P) (a : P) : Prop := ∃ T ∈ A, a = T ∨ a = opp T

/-- **The binary pairs `{T, T*}`, `T ∈ A`, prevent the selection of `r`** (together with the prescribed ray, whose slope is 0):
every set of slopes that contains `r` and has no conflict misses both options of some pair. -/
def Blocks (A : Finset P) (r : P) : Prop := ∀ c : Set P, Free c → r ∈ c → ∃ T ∈ A, T ∉ c ∧ opp T ∉ c

/-- **The squared overlap** `c(r) = 1/(1+|r|²)`: the squared cosine between the ray of slope `r` and the prescribed ray. -/
noncomputable def overlap (r : P) : ℝ := (1 + ‖r‖ ^ 2)⁻¹

/-- `p_b = cos(π/(b+1))^(b+1)`. -/
noncomputable def p (b : ℕ) : ℝ := Real.cos (Real.pi / (b + 1)) ^ (b + 1)

/-- `c_b = p_b/(1+p_b)`. -/
noncomputable def bound (b : ℕ) : ℝ := p b / (1 + p b)

/-- **A full triple**: three slopes in conflict with each other, whose squared overlaps add up to one.  (In the plane the last
condition follows from the first; in general it says that the prescribed ray lies in the span of the three rays.) -/
structure Triple (a b k : P) : Prop where
  ab : Conflict a b
  ak : Conflict a k
  bk : Conflict b k
  sum : overlap a + overlap b + overlap k = 1

/-! ### Rays

`H` is any real inner product space, `v` the prescribed vector (`x` in the text). -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A **base that spans `v`**: finitely many nonzero vectors, pairwise orthogonal, with `v` in their span.  Every orthogonal
triple of ℝ³ is one, for every `v`. -/
structure Spans (v : H) (t : Finset H) : Prop where
  ne_zero : ∀ y ∈ t, y ≠ 0
  orth : ∀ y ∈ t, ∀ z ∈ t, y ≠ z → ⟪y, z⟫_ℝ = 0
  span : v ∈ Submodule.span ℝ (t : Set H)

open Classical in
/-- The members of `t` that are not orthogonal to `v`. -/
noncomputable def active (v : H) (t : Finset H) : Finset H := t.filter fun y => ⟪v, y⟫_ℝ ≠ 0

/-- **A selection of rays** of the whole space (`c y`: "the ray of `y` is selected"): it depends only on the line of `y`, and no
two orthogonal rays are selected.  For `H = ℝ³` this is `TenRequired.IsColouring`. -/
structure IsSelection (c : H → Prop) : Prop where
  line : ∀ (r : ℝ) (y : H), r ≠ 0 → (c (r • y) ↔ c y)
  orth : ∀ y z : H, y ≠ 0 → z ≠ 0 → ⟪y, z⟫_ℝ = 0 → ¬(c y ∧ c z)

/-- **A full base of the list, seen from `v`**: no ray of `t` is orthogonal to `v`, and none is `v` itself. -/
def IsFull {V : Type} (x : V → TriangleRules.E) (v : V) (t : Finset V) : Prop := ∀ a ∈ t, a ≠ v ∧ ⟪x v, x a⟫_ℝ ≠ 0

end OneFullTriple
