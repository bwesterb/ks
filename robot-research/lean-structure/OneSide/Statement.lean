import OneCut.Main

/-!
# At least 23 rays on the side forcing zero: definitions (math-model 051b)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `orthGraph x` (all right angles).  From `BowTies`: `Orth x a b` (a right
angle), `IsColouring x S c` (`c` is the set of the 1s among the rays `S`: no two at a right angle, one in every base
that consists of rays of `S`).  From `OneCut`: `RayCritical x` (no colouring, but one after deleting any one ray),
`AllZero x S v` (`v` is 0 in every colouring of the rays `S`).
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut

namespace OneSide

variable {V : Type}

/-- The *horizontal* rays: those at a right angle to `v`. -/
def horizontal (x : V → E) (v : V) : Set V := {w | Orth x v w}

/-- The *active* rays: neither `v` nor at a right angle to `v`. -/
def active (x : V → E) (v : V) : Set V := {w | w ≠ v ∧ ¬Orth x v w}

/-- The graph `G - N[v]`: the right angles between the active rays. -/
def outside (x : V → E) (v : V) : SimpleGraph (active x v) := (orthGraph x).comap Subtype.val

variable {x : V → E} {v : V}

/-- The rays of a component of `G - N[v]`. -/
def part (K : (outside x v).ConnectedComponent) : Set V := Subtype.val '' K.supp

/-- The *side* of a set `A` of active rays: `v`, the horizontal rays, and `A`. -/
def side (x : V → E) (v : V) (A : Set V) : Set V := insert v (horizontal x v ∪ A)

/-- The set `A` contains a triangle: three rays, pairwise at right angles. -/
def HasTriangle (x : V → E) (A : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, Orth x a b ∧ Orth x b c ∧ Orth x a c

/-! ### Filling a set of active rays -/

/-- The active rays `I` *fill* the set `B` of active rays when `v` or some horizontal rays have their values and `S`
is the set of the horizontal 1s: no right angle in `I` or from `I` to `S`, a member in each triangle of `B`, and in each
right angle of `B` that is completed to a base by a horizontal ray outside `S`. -/
structure Fills (x : V → E) (v : V) (B S I : Set V) : Prop where
  sub : I ⊆ B
  indep : ∀ a ∈ I, ∀ b ∈ I, ¬Orth x a b
  free : ∀ a ∈ I, ∀ h ∈ S, ¬Orth x a h
  tri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, Orth x a b → Orth x b c → Orth x a c → a ∈ I ∨ b ∈ I ∨ c ∈ I
  pair : ∀ a ∈ B, ∀ b ∈ B, ∀ h, Orth x v h → Orth x a b → Orth x a h → Orth x b h → h ∉ S → a ∈ I ∨ b ∈ I

/-- The horizontal 1s `S` *extend* over `B`; otherwise `S` is *bad* for `B` (section 2 of the text). -/
def Extends (x : V → E) (v : V) (B S : Set V) : Prop := ∃ I, Fills x v B S I

/-- `S` is a possible set of horizontal 1s when `v` is 0: no right angle, and one ray of each horizontal pair. -/
structure Choice (x : V → E) (v : V) (S : Set V) : Prop where
  sub : S ⊆ horizontal x v
  indep : ∀ h ∈ S, ∀ k ∈ S, ¬Orth x h k
  meets : ∀ h k, Orth x v h → Orth x v k → Orth x h k → h ∈ S ∨ k ∈ S

end OneSide
