import SharedWinner.Statement
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# At most ten required bases always have a colouring: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 036 (`frame-average/036-ten-bases-always-colour.md`), by
another model.  Proofs: `Kernel` (positivity of the Legendre kernels), `Harmonic`, `Data`, `Check`, `Angles`, `Mesh`,
`Contact`, `Gap` (the angular inequalities), `Quarter` (the share lost by a ray), `Select` (the takeover rule),
`Pairs`, `Marks`, `Count` (sums over pairs of bases), `Main`, `Plug` (use in other libraries), `Examples` (controls).

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `GraphUncolourable G T` (every set of vertices
without two joined vertices misses a member of `T`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TenRequired

/-- A base: three nonzero vectors, pairwise orthogonal. -/
structure IsBase (b : Fin 3 → E) : Prop where
  ne_zero : ∀ k, b k ≠ 0
  orth : ∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0

/-- **A colouring of all rays of 3-space**: `c v` = "the ray of `v` has the value 1".  The value depends only on the
line of `v`, and two orthogonal rays never both have the value 1.  (Bases without a 1 are allowed.) -/
structure IsColouring (c : E → Prop) : Prop where
  line : ∀ (r : ℝ) (v : E), r ≠ 0 → (c (r • v) ↔ c v)
  orth : ∀ u v : E, u ≠ 0 → v ≠ 0 → ⟪u, v⟫_ℝ = 0 → ¬(c u ∧ c v)

/-- **math-model 036.**  For at most ten bases, which may share rays or coincide, there is a colouring of all rays of
3-space with exactly one 1 in each of these bases. -/
def TenTheorem : Prop :=
  ∀ (n : ℕ), n ≤ 10 → ∀ b : Fin n → Fin 3 → E, (∀ i, IsBase (b i)) →
    ∃ c : E → Prop, IsColouring c ∧ ∀ i, ∃! k, c (b i k)

/-- The same for graphs: `G` any graph with a position in 3-space (any number of vertices, also infinite; different
vertices may lie on one line; further right angles are allowed), `T` at most ten of its triangles. -/
def TenGraph.{u} : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (x : V → E) (T : Finset (Finset V)), (∀ v, x v ≠ 0) → (∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0) →
    (∀ t ∈ T, G.IsNClique 3 t) → T.card ≤ 10 → ¬GraphUncolourable G T

/-- **At least eleven required bases**: an uncolourable list of triangles has at least 11 members. -/
def ElevenRequired.{u} : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) (x : V → E) (T : Finset (Finset V)), (∀ v, x v ≠ 0) → (∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0) →
    (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T → 11 ≤ T.card

/-- A Kochen-Specker system in real 3-space has at least 11 bases. -/
def ElevenBases : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → 11 ≤ ((orthGraph x).cliqueFinset 3).card

end TenRequired
