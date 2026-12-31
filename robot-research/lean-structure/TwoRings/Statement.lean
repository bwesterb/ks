import FrameRings.Statement
import TwoRings.Switch

/-!
# Two disjoint rings: definitions (math-model 060f)

From `FrameRings`: `Frame G` (a base, or a right angle in no base), `Axes x` (three axes for each frame, numbered), `L.turn F F' β` (the
angle of the turn from `F` to `F'` that takes axis `i` to axis `β i`), `IsRing L n F v β` (different frames `F 0, ..., F (n - 1)`,
`F n = F 0`, pivots `v k`, matchings `β k` that keep the pivot, and going around once moves all three axes), `L.total` (total turning).
`before n k` is the turn before `k` in a ring of `n` turns.
-/

open scoped InnerProductSpace
open TriangleRules BowTies FrameRings

namespace TwoRings

/-- **An induced polygon of rays** `v 0, ..., v (n - 1)`, all different, with its frames: `F k` contains `v (k - 1)` and `v k`, the frames
are different, and only consecutive rays are joined. -/
structure IsPolygon {V : Type} (G : SimpleGraph V) (n : ℕ) (F : ℕ → Frame G) (v : ℕ → V) : Prop where
  closed : F n = F 0
  frame : ∀ k < n, v (before n k) ∈ F k ∧ v k ∈ F k
  pivots : ∀ k < n, ∀ l < n, v k = v l → k = l
  different : ∀ k < n, ∀ l < n, F k = F l → k = l
  induced : ∀ k < n, ∀ l < n, G.Adj (v k) (v l) → k = before n l ∨ l = before n k

/-- The matching `β k` of every turn takes the slot of the pivot `v k` in `F k` to its slot in `F (k + 1)`.  For each turn there are two. -/
def Keeps {V : Type} {G : SimpleGraph V} (L : Slots G) (n : ℕ) (F : ℕ → Frame G) (v : ℕ → V) (β : ℕ → Equiv.Perm (Fin 3)) : Prop :=
  ∀ k < n, β k (L.place (F k) (v k)) = L.place (F (k + 1)) (v k)

/-- **The polygon can be lifted to a ring from any choice of the turns by changing at most two adjacent turns, anywhere.**  `β` is any
choice of the matchings and `j` any turn.  Only the matchings at `j` and at the turn before `j` are changed; the result is a ring that
moves all three axes, each turn is less than 90 degrees, and the total is more than 180 degrees.  One change is enough unless the
matchings `β` bring every axis back to itself. -/
def Liftable {V : Type} {x : V → E} (L : Axes x) (n : ℕ) (F : ℕ → Frame (orthGraph x)) (v : ℕ → V) : Prop :=
  ∀ β, Keeps L.toSlots n F v β → ∀ j < n, ∃ β' : ℕ → Equiv.Perm (Fin 3), (∀ k, k ≠ j → k ≠ before n j → β' k = β k) ∧
    IsRing L.toSlots n F v β' ∧ (∀ k < n, L.turn (F k) (F (k + 1)) (β' k) < Real.pi / 2) ∧ Real.pi < L.total n F β' ∧
    (around β n ≠ 1 → β' j = β j ∨ β' (before n j) = β (before n j))

/-- The choices of matchings on a polygon that make it a ring. -/
def ringChoices {V : Type} {G : SimpleGraph V} (L : Slots G) (n : ℕ) (F : ℕ → Frame G) (v : ℕ → V) : Set (Fin n → Equiv.Perm (Fin 3)) :=
  {β | IsRing L n F v fun k => if h : k < n then β ⟨k, h⟩ else 1}

/-- The frame of lines `f` lies on the circle of the ray `v`: one of its axes is the line of `v`. -/
def OnCircle {V : Type} (x : V → E) (v : V) (f : Fin 3 → E) : Prop := ∃ i, SameLine (x v) (f i)

end TwoRings
