import TenBases.Statement
import Smallest.Reduction

/-!
# One ray in many bases: definitions and statements

Only definitions and statements (as `Prop`s); the proofs are in `StarBases/Main.lean`.

The definitions of `TenBases/Statement.lean` are used: a system is a finite set `S` of vectors of
`E = ℝ³`; `TenBases.bases S` are its subsets of three pairwise orthogonal vectors;
`TenBases.IsKS S`: the vectors are nonzero and there is no 010-colouring; `TenBases.k S z` is the
number of bases that contain `z`.  A version for the definitions of `lean-rules`
(`TriangleRules.IsKS`, vectors indexed by the vertices of a graph) is given as well.
-/

open scoped InnerProductSpace Classical

namespace StarBases

open TenBases

/-- `b` is a loose base of `S`: a base that shares no vector with another base. -/
def IsLoose (S : Finset E) (b : Finset E) : Prop :=
  b ∈ bases S ∧ ∀ b' ∈ bases S, b' ≠ b → Disjoint b b'

/-- The bases of `S` that do not contain `z`. -/
noncomputable def basesOff (S : Finset E) (z : E) : Finset (Finset E) := {b ∈ bases S | z ∉ b}

/-- **Theorem S** (`StarBases.theoremS`).  A Kochen-Specker system in which every base either
contains the ray `z` or is loose has at least seven bases that do not contain `z`.

In other words: no Kochen-Specker system consists of any number of bases through one ray and at
most six loose bases.  Rays in no base are allowed, and the system need not be critical. -/
def TheoremS : Prop :=
  ∀ (S : Finset E) (z : E), IsKS S → (∀ b ∈ bases S, z ∉ b → IsLoose S b) →
    7 ≤ (basesOff S z).card

/-- **Counting form** (`StarBases.theoremS_count`).  `S` a Kochen-Specker system with `n` rays,
each in a base, and `T` bases.  If a ray `z` lies in more than `3 T - n` bases (then no other ray
is in two), at least seven bases do not contain `z`. -/
def TheoremSCount : Prop :=
  ∀ (S : Finset E) (z : E), IsKS S → (∀ v ∈ S, ∃ b ∈ bases S, v ∈ b) →
    3 * (bases S).card < S.card + k S z → k S z + 7 ≤ (bases S).card

/-- **29 rays, 11 bases** (`StarBases.no_five_star`): in a Kochen-Specker system with 29 rays,
each in a base, and 11 bases, no ray lies in five (or more) bases. -/
def NoFiveStar : Prop :=
  ∀ S : Finset E, IsKS S → (∀ v ∈ S, ∃ b ∈ bases S, v ∈ b) → S.card = 29 →
    (bases S).card = 11 → ∀ z : E, k S z ≤ 4

/-- **Theorem S for graphs** (`StarBases.theoremS_graph`), in the definitions of `lean-rules`:
`x` a Kochen-Specker system indexed by a finite type, `z` a vertex, and every triangle of the
orthogonality graph without `z` is disjoint from all other triangles.  Then at least seven
triangles do not contain `z`. -/
def TheoremSGraph : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (z : V), TriangleRules.IsKS x →
    (∀ t ∈ (TriangleRules.orthGraph x).cliqueFinset 3, z ∉ t →
      ∀ t' ∈ (TriangleRules.orthGraph x).cliqueFinset 3, t' ≠ t → Disjoint t t') →
    7 ≤ {t ∈ (TriangleRules.orthGraph x).cliqueFinset 3 | z ∉ t}.card

/-- **29 rays, 11 bases, for graphs** (`StarBases.no_five_star_graph`): in a Kochen-Specker system
on 29 vertices, each in a triangle of the orthogonality graph, with 11 triangles, no vertex lies
in five triangles. -/
def NoFiveStarGraph : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), TriangleRules.IsKS x → Fintype.card V = 29 →
    (∀ v, ∃ t ∈ (TriangleRules.orthGraph x).cliqueFinset 3, v ∈ t) →
    ((TriangleRules.orthGraph x).cliqueFinset 3).card = 11 →
    ∀ z, {t ∈ (TriangleRules.orthGraph x).cliqueFinset 3 | z ∈ t}.card ≤ 4

end StarBases
