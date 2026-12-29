import Smallest.System
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Order.SymmDiff

/-!
# Exchange: definitions

Definitions only, no proofs.  Main theorems: `Main.lean`; controls: `Examples.lean`.

From `lean-rules` we use: `E` (Euclidean 3-space), `GraphUncolourable`, `Critical`,
`IsKS x` (the vectors `x v` are nonzero, on different lines, and have no colouring; the set of
rays may be infinite), `IsSmallestKS x`, `orthGraph x` (all orthogonal pairs are joined).

An *assignment* is any set `c` of vertices: those with the value 1.
-/

open scoped InnerProductSpace symmDiff

namespace Exchange

open TriangleRules

/-! ### 1. Loose bases -/

section Loose
variable {V : Type*} [DecidableEq V]

/-- The sets of the family `T` that share no vertex with another set of `T`. -/
def loose (T : Finset (Finset V)) : Finset (Finset V) :=
  T.filter fun t => ∀ s ∈ T, s ≠ t → Disjoint s t

end Loose

/-! ### 2. Exchange in a graph (finite or not) -/

section Graph
variable {V : Type*}

/-- A *defect* of the assignment `c` is a clique `q` of one of two kinds: a joined pair with two
1s, or a triangle without exactly one 1. -/
def IsDefect (G : SimpleGraph V) (c : Set V) (q : Finset V) : Prop :=
  (G.IsNClique 2 q ∧ ∀ v ∈ q, v ∈ c) ∨ (G.IsNClique 3 q ∧ ¬∃! v, v ∈ q ∧ v ∈ c)

/-- Every assignment has a defect. -/
def NoColouring (G : SimpleGraph V) : Prop := ∀ c : Set V, ∃ q, IsDefect G c q

/-- The connected parts of `G` on the vertices where `c` and `d` differ (all edges of `G` between
such vertices count). -/
abbrev Part (G : SimpleGraph V) (c d : Set V) : Type _ :=
  (G.induce (c ∆ d)).ConnectedComponent

/-- The vertices of a part, as a set of vertices of `G`. -/
def Part.verts {G : SimpleGraph V} {c d : Set V} (C : Part G c d) : Set V :=
  {v | ∃ h : v ∈ c ∆ d, (G.induce (c ∆ d)).connectedComponentMk ⟨v, h⟩ = C}

/-- The set `K` contains a vertex of `q`. -/
def Meets (q : Finset V) (K : Set V) : Prop := ∃ v ∈ q, v ∈ K

end Graph

/-! ### 3. Circles of 45 degrees and linked gaps -/

/-- The line of `v` makes an angle of **less than** 45 degrees with the line of `p`:
`cos² > 1/2`, written without a division.  `near_iff_angle` gives the form with angles. -/
def Near (p v : E) : Prop := ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪p, v⟫_ℝ ^ 2

/-- The line of `v` makes an angle of **more than** 45 degrees with the line of `p`. -/
def Far (p v : E) : Prop := 2 * ⟪p, v⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖v‖ ^ 2

variable {V : Type}

/-- `t` is a base: three different rays, pairwise orthogonal. -/
def IsBase (x : V → E) (t : Finset V) : Prop := (orthGraph x).IsNClique 3 t

/-- The direction `p` lies in the gap of `t` (border included): no ray of `t` is less than
45 degrees from `p`. -/
def InGap (x : V → E) (t : Finset V) (p : E) : Prop := ∀ v ∈ t, ¬Near p (x v)

/-- The assignment `c` is wrong only at the right angle `u, v`: both are 1, no other orthogonal
pair has two 1s, and every base has a 1.  (If `u, v` lie in a base, that base has two 1s.) -/
structure WrongOnlyAt (x : V → E) (c : Set V) (u v : V) : Prop where
  ne : u ≠ v
  orth : ⟪x u, x v⟫_ℝ = 0
  left : u ∈ c
  right : v ∈ c
  other : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  base : ∀ t, IsBase x t → ∃ a ∈ t, a ∈ c

/-- A chain `a 0 ⟂ b 0 ⟂ a 1 ⟂ b 1 ⟂ ... ⟂ a k` that starts at `u` or `v`.  The rays `a i` are 1 in
`c` and at least 45 degrees from `p`; the rays `b i` are 0 in `c` and less than 45 degrees from
`p`.  So the `a i` are 1 in `c` only, the `b i` are 1 only in the assignment "1 near `p`".
`k = 0` is allowed.  Values `a i` for `i > k` and `b i` for `i ≥ k` mean nothing. -/
structure IsChain (x : V → E) (c : Set V) (p : E) (u v : V) (k : ℕ) (a b : ℕ → V) : Prop where
  start : a 0 = u ∨ a 0 = v
  ones : ∀ i ≤ k, a i ∈ c ∧ ¬Near p (x (a i))
  zeros : ∀ i < k, b i ∉ c ∧ Near p (x (b i))
  orth : ∀ i < k, ⟪x (a i), x (b i)⟫_ℝ = 0 ∧ ⟪x (b i), x (a (i + 1))⟫_ℝ = 0

end Exchange
