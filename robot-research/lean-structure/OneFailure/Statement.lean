import TenDetermine.Statement
import SevenPairs.Main

/-!
# A selection with one failure recovers the whole system: definitions (math-model 064)

Definitions only.  Theorems: `Main.lean`; generalisations: `More.lean`; controls: `ConwayKochen.lean`, `Obstacle.lean`, `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x` (the vectors `x v` are nonzero, on different lines, and have no colouring), `orthGraph x` (joined:
two different rays at a right angle; its triangles are the bases), all from `lean-rules`; `OneCut.RayCritical x` (`IsKS x`, and a colouring as soon as any one
ray is deleted); `CosineField.cosSq p q` (the squared cosine of the angle); `SevenPairs.reached x Y` (**the closure** of `Y`: again and again add each ray at
a right angle to two different rays that are there); `LinearRelations.component x S v` (the connected component of `v` in the graph of the rays outside `S`).

A base is three pairwise joined rays.  *All* right angles and *all* bases between the rays of the system count.
-/

open TriangleRules

namespace OneFailure

variable {V : Type}

/-- Three pairwise joined points. -/
def Base (G : SimpleGraph V) (a b c : V) : Prop := G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- `S` is **independent and meets every base except `F`**.  `S` need not be maximal, and `F i ∉ S` says that `F` is really missed. -/
structure IsOneFailure (G : SimpleGraph V) (S : Set V) (F : Fin 3 → V) : Prop where
  base : ∀ i j, i ≠ j → G.Adj (F i) (F j)
  indep : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w
  out : ∀ i, F i ∉ S
  met : ∀ a b c, Base G a b c → a ∈ S ∨ b ∈ S ∨ c ∈ S ∨ ∀ i, F i = a ∨ F i = b ∨ F i = c

/-- The **blockers** of `v`: the members of `S` joined to it. -/
def blockers (G : SimpleGraph V) (S : Set V) (v : V) : Set V := {s | s ∈ S ∧ G.Adj v s}

/-- `v` is blocked by a member of `S` that is not a blocker of `f`. -/
def BlockedOff (G : SimpleGraph V) (S : Set V) (f v : V) : Prop := ∃ a ∈ S, ¬G.Adj f a ∧ G.Adj v a

/-- `v` is **interior** for `F`: not an axis and at a right angle to none (no coordinate in the frame `F` is zero). -/
def Interior (G : SimpleGraph V) (F : Fin 3 → V) (v : V) : Prop := ∀ j, v ≠ F j ∧ ¬G.Adj v (F j)

/-- **A compulsory pair** `y, z` of the axis `F i`, with centre `s`: `{s, y, z}` is a base disjoint from `F`, `s` is a blocker of the axis, `y` and `z` are
interior and outside `S`, and each of them with the larger (or equal) overlap with the axis is blocked by a member of `S` that does not block the axis. -/
structure Compulsory (x : V → E) (S : Set V) (F : Fin 3 → V) (i : Fin 3) (s y z : V) : Prop where
  centre : s ∈ blockers (orthGraph x) S (F i)
  base : Base (orthGraph x) s y z
  disjoint : ∀ j, F j ≠ s ∧ F j ≠ y ∧ F j ≠ z
  interior : Interior (orthGraph x) F y ∧ Interior (orthGraph x) F z
  outside : y ∉ S ∧ z ∉ S
  first : CosineField.cosSq (x (F i)) (x z) ≤ CosineField.cosSq (x (F i)) (x y) → BlockedOff (orthGraph x) S (F i) y
  second : CosineField.cosSq (x (F i)) (x y) ≤ CosineField.cosSq (x (F i)) (x z) → BlockedOff (orthGraph x) S (F i) z

/-- `v` lies in a base. -/
def InBase (G : SimpleGraph V) (v : V) : Prop := ∃ a b, Base G v a b

/-- **The multiplicity**: the number of bases through `v`. -/
noncomputable def mult (G : SimpleGraph V) (v : V) : ℕ := {t : Finset V | G.IsNClique 3 t ∧ v ∈ t}.ncard

/-- **The only possible obstacle** to `S` alone: the rays that `S` does not reach. -/
structure Obstacle (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop where
  /-- they contain the missed base -/
  axes : ∀ i, F i ∉ SevenPairs.reached x S
  /-- they form one connected component of the graph of the rays outside `S` -/
  component : ∀ i, (SevenPairs.reached x S)ᶜ = LinearRelations.component x S (F i)
  /-- each of them has exactly one blocker -/
  one : ∀ v ∉ SevenPairs.reached x S, ∃! s, s ∈ blockers (orthGraph x) S v
  /-- each axis is in at most two bases -/
  mult_axis : ∀ i, mult (orthGraph x) (F i) ≤ 2
  /-- every other ray of the component is in just one base -/
  mult_other : ∀ v ∉ SevenPairs.reached x S, (∀ i, v ≠ F i) → mult (orthGraph x) v = 1

end OneFailure
