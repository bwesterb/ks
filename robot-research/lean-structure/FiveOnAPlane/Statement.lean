import ThreeOnAPlane.Main

/-!
# Five, six and seven rays of one plane that cannot all be 0: definitions

math-model 053b (five rays), 053c (seven), 053d (six), folder `plane-types`.  Definitions only.  Theorems: `Main.lean`;
controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space).  From `BowTies`: `IsRays y` (nonzero vectors on different lines),
`Orth y a b` (a right angle), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a right
angle, one in every base that consists of rays of `S`).  From `ThreeOnAPlane`: `CanBeZero y T` (some colouring gives 0 to
all of `T`), `Irredundant y S` ("at least one of `S` is 1" is an irredundant requirement: `S` cannot be 0, and each member
of `S` is the only 1 of `S` in some colouring), `plane y n` (the rays at a right angle to `n`), `IsCopy y N X l` (the rays
`y` are `X 0, ..., X (N-1)` up to an orthogonal map and lengths, `l i` is the ray with the label `i`), `MarkedNeeds k N`
("`k` rays of one plane with an irredundant requirement need at least `N` rays in all"), and `Searches`: the three computer
searches at 15, 16 and 17 active rays, only ever a hypothesis.  From `CosineField`: `cosSq`, `cosField` (the field generated
by the squared cosines).  From `SeventeenActive`: `grZ` (coordinates in `ℤ[θ]`, `θ = (1 + √13)/2`, for the form
`3 x x' + 6 θ y y' + (4 θ - 6) z z'`).
-/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive

namespace FiveOnAPlane

/-! ### Types -/

/-- **The type of the marked rays `S`**: the sets `T` of marked rays that are exactly the marked 1s of some colouring.
A string of 0s and 1s on `S` is the set of its 1s. -/
def strings {Y : Type} (y : Y → E) (S : Set Y) : Set (Set Y) := {T | ∃ c, IsColouring y Set.univ c ∧ c ∩ S = T}

/-- Every two different marked rays take all four pairs of values. -/
def PairsFull {Y : Type} (y : Y → E) (S : Set Y) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ a b : Bool, ∃ c, IsColouring y Set.univ c ∧ (i ∈ c ↔ a = true) ∧ (j ∈ c ↔ b = true)

/-! ### Five marked rays: 21 rays over `ℚ(√13)` -/

/-- The vector with the label `i`: 0 to 15 are the rays off the plane, 16 to 20 the marked rays, 21 the normal. -/
noncomputable def ex13 (i : ℕ) : E :=
  !₂[(grZ i 0).val * Real.sqrt 3, (grZ i 1).val * Real.sqrt (6 * theta), (grZ i 2).val * Real.sqrt (4 * theta - 6)]

/-- **The 21 rays**; 16, ..., 20 are marked. -/
noncomputable def raysFive (i : Fin 21) : E := ex13 i

/-- The eleven strings that do not occur, in the order 16, 17, 18, 19, 20. -/
def missing : List (List ℕ) :=
  [[0, 0, 0, 0, 0], [0, 0, 0, 1, 1], [0, 0, 1, 0, 1], [0, 1, 0, 0, 1], [0, 1, 1, 0, 0], [1, 0, 1, 1, 1],
    [1, 1, 0, 1, 1], [1, 1, 1, 0, 0], [1, 1, 1, 0, 1], [1, 1, 1, 1, 0], [1, 1, 1, 1, 1]]

end FiveOnAPlane
