import OddCycles.Statement
import StarBases.Caps
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Odd holes after every plane cut: definitions

Definitions and the named hypotheses (`Prop`s) only; proofs in the other files, main theorems in `Main.lean`,
controls in `Examples.lean`.  Source: math-model 052 (`odd-holes/052-odd-holes-after-every-plane-cut.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x`,
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T` (`lean-rules`);
`BowTies.IsRays x`: nonzero vectors on different lines; `Turns.Bases x T`: the members of `T` are sets of
three rays that are orthogonal two by two; `PatternRule.dir`: the uniform probability measure on directions.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddHoles

/-! ### 1. Graphs -/

section Graph
variable {V : Type}

/-- `G` is perfect: every induced subgraph has chromatic number equal to clique number. -/
def IsPerfect (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).chromaticNumber = (G.induce s).cliqueNum

/-- `C` is the vertex set of an odd hole: an induced cycle of odd length at least five (`↪g`: an injective map under which
two vertices are joined iff their images are).  An induced cycle is determined by its vertices. -/
def IsOddHole (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ k, 5 ≤ k ∧ Odd k ∧ ∃ e : SimpleGraph.cycleGraph k ↪g G, ∀ v, v ∈ C ↔ ∃ i, e i = v

/-- **Named hypothesis: the strong perfect graph theorem** (Chudnovsky, Robertson, Seymour, Thomas), for finite graphs:
perfect iff neither the graph nor its complement contains an odd hole.  Not in Mathlib. -/
def StrongPerfectGraph : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPerfect G ↔ (¬∃ C, IsOddHole G C) ∧ ¬∃ C, IsOddHole Gᶜ C

/-- No cycle of length four, not even with chords: two different vertices have at most one common neighbour. -/
def NoFourCycle (G : SimpleGraph V) : Prop :=
  ∀ a b, a ≠ b → ∀ c d, G.Adj a c → G.Adj b c → G.Adj a d → G.Adj b d → c = d

/-- No two members of `A` are joined. -/
def Indep (G : SimpleGraph V) (A : Finset V) : Prop := ∀ v ∈ A, ∀ w ∈ A, ¬G.Adj v w

/-- The weight function that is 1 on `A` and 0 elsewhere. -/
noncomputable def ind (A : Finset V) : V → ℝ := fun v => if v ∈ A then 1 else 0

/-- `w` gives the inclusion probabilities of a random independent set: it is a convex combination of the functions `ind A`,
`A` independent. -/
def IsMarginal (G : SimpleGraph V) (w : V → ℝ) : Prop := w ∈ convexHull ℝ {f | ∃ A, Indep G A ∧ f = ind A}

/-- Weights at least 0 that sum to at most 1 on every clique. -/
structure CliqueWeights (G : SimpleGraph V) (w : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  clique : ∀ K : Finset V, G.IsClique K → ∑ v ∈ K, w v ≤ 1

/-- `r(v)`: the number of members of the list `T` that contain `v`. -/
noncomputable def mult (T : Finset (Finset V)) (v : V) : ℕ := {t ∈ T | v ∈ t}.card

/-- Every induced subgraph with vertices in `U` can be coloured with as many colours as its largest clique has vertices. -/
def PerfectOn (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ s ⊆ U, ∀ m : ℕ, (∀ K : Finset V, ↑K ⊆ s → G.IsClique K → K.card ≤ m) → (G.induce s).Colorable m

/-- Every set of vertices without an odd hole induces a perfect graph. -/
def HolesDecide (G : SimpleGraph V) : Prop := ∀ W : Set V, (∀ C, IsOddHole G C → ∃ v ∈ C, v ∉ W) → PerfectOn G W

/-- Every nonempty set of vertices has a member that is in at most two triangles inside the set. -/
def Slim (G : SimpleGraph V) : Prop := ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, {t ∈ s.powerset | G.IsNClique 3 t ∧ v ∈ t}.card ≤ 2

/-- The part of the strong perfect graph theorem that is needed for right angles in space: a finite graph with neither a
four-cycle nor an odd hole has a colouring with three colours.  (Contained in Tucker's theorem of 1987 on graphs without `K₄ - e`.) -/
def ThreeColour : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), NoFourCycle G → (¬∃ C, IsOddHole G C) → G.Colorable 3

end Graph

/-! ### 2. Rays -/

section Rays
variable {V : Type}

/-- `(p·v)²` for the unit vectors on the lines of `p` and `v`: the squared cosine of their angle. -/
noncomputable def cosSq (x : V → E) (p : E) (v : V) : ℝ := ⟪p, x v⟫_ℝ ^ 2 / (‖p‖ ^ 2 * ‖x v‖ ^ 2)

/-- The odd holes of the right angles between the rays. -/
noncomputable def oddHoles [Fintype V] (x : V → E) : Finset (Finset V) := {C | IsOddHole (orthGraph x) C}

/-- The smallest squared cosine of the direction `p` with a ray of `C`. -/
noncomputable def leastOn (x : V → E) (C : Finset V) (p : E) : ℝ := if h : C.Nonempty then C.inf' h (cosSq x p) else 0

/-- Bound (4) of 052 with the number `β`: on every odd hole the least squared cosine has mean at most `β` over the directions.
The text proves `β = (2 - √2)/6 = 0.0976…` with Lévy's isoperimetric inequality on the sphere. -/
def HoleMean (β : ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (C : Finset V), BowTies.IsRays x → IsOddHole (orthGraph x) C → ∫ p, leastOn x C p ∂PatternRule.dir ≤ β

end Rays

/-! ### 3. The sphere -/

/-- The share of the unit sphere that a set `A` of unit vectors occupies: the probability that the unit vector of a random
direction lies in `A`. -/
noncomputable def share (A : Set E) : ℝ := PatternRule.dir.real {p | StarBases.un p ∈ A}

/-- **Named hypothesis: Lévy's isoperimetric inequality on the sphere in ℝ³.**  `A` a measurable set of unit vectors, not empty, with
the same area as the closed cap of radius `ρ` around `a`: the open `t`-neighbourhood of `A` is at least as large as the open cap of radius
`ρ + t`.  (Distances are angles.)  Not in Mathlib. -/
def Levy : Prop :=
  ∀ A : Set E, MeasurableSet A → A.Nonempty → (∀ q ∈ A, ‖q‖ = 1) → ∀ a : E, ‖a‖ = 1 → ∀ ρ t : ℝ, 0 ≤ ρ → 0 < t → ρ + t ≤ Real.pi →
    share A = share {q | ‖q‖ = 1 ∧ InnerProductGeometry.angle a q ≤ ρ} →
    share {q | ‖q‖ = 1 ∧ InnerProductGeometry.angle a q < ρ + t} ≤ share {q | ‖q‖ = 1 ∧ ∃ r ∈ A, InnerProductGeometry.angle q r < t}

end OddHoles
