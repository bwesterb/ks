import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Definitions used in the statements: graphs on `0, …, n-1` given by a list of edges,
and what it means that such a graph is embeddable. -/

open scoped InnerProductSpace

namespace Sines

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A graph with vertices `0, …, n-1` and the listed edges. -/
structure Graph where
  n : ℕ
  edges : List (ℕ × ℕ)

/-- `x` assigns to the vertices of `G` nonzero vectors of ℝ³, no two of them parallel, such
that the two ends of every edge are orthogonal.  (Vertices that are not joined may be
orthogonal too; `x i` for `i ≥ n` is irrelevant.) -/
structure IsEmbedding (G : Graph) (x : ℕ → E) : Prop where
  ne_zero : ∀ i < G.n, x i ≠ 0
  not_parallel : ∀ i < G.n, ∀ j < G.n, i ≠ j → ∀ r : ℝ, x j ≠ r • x i
  orth : ∀ e ∈ G.edges, ⟪x e.1, x e.2⟫_ℝ = 0

/-- `G` is embeddable: it is the graph, or part of the graph, of orthogonal pairs of
distinct rays in ℝ³. -/
def Embeddable (G : Graph) : Prop := ∃ x : ℕ → E, IsEmbedding G x

end Sines
