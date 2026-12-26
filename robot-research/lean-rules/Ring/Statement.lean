import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Definitions used in the statement of the ring test: graphs, embeddings, labels,
and the local rules.  Nothing is proved here. -/

open Matrix

namespace Ring

/-- Real 3-space, in coordinates; the inner product is `⬝ᵥ`. -/
abbrev V := Fin 3 → ℝ

/-- A graph with vertices `0, …, n-1` and the listed edges. -/
structure Graph where
  n : ℕ
  edges : List (ℕ × ℕ)

/-- `v` and `w` are joined. -/
def Graph.Adj (G : Graph) (v w : ℕ) : Prop := (v, w) ∈ G.edges ∨ (w, v) ∈ G.edges

/-- `x` assigns to the vertices of `G` nonzero vectors of ℝ³, no two of them parallel, such
that the two ends of every edge are orthogonal.  Vertices that are not joined may be
orthogonal too, so a subgraph of the graph of a set of rays is embedded by the same `x`.
Nothing is assumed about triangles. -/
structure IsEmbedding (G : Graph) (x : ℕ → V) : Prop where
  ne_zero : ∀ i < G.n, x i ≠ 0
  not_parallel : ∀ i < G.n, ∀ j < G.n, i ≠ j → ∀ t : ℝ, x j ≠ t • x i
  orth : ∀ e ∈ G.edges, x e.1 ⬝ᵥ x e.2 = 0

/-- `G` is embeddable. -/
def Embeddable (G : Graph) : Prop := ∃ x : ℕ → V, IsEmbedding G x

/-! ### Labels

For `K` chosen neighbours of the centre `r` there are `8K` positions on the circle seen
from `r` (even: on one of the `K` crosses, odd: strictly between), a quarter turn is `2K`.
A label `l < 8K` says: the ray is not orthogonal to `r` and its arrow is at position `l`.
A label `8K + d` with `d < 4K` says: the ray is orthogonal to `r` and its line passes
through the positions `d` and `d + 4K`.  This is the numbering of `ring.cpp`. -/

/-- The table `comp` of `ring.cpp` and `ring2.h`: may the labels `l` and `m` sit on two
joined vertices?  `(m + 8K - l) % 8K` is the number of positions from `l` to `m`. -/
def Compat (K l m : ℕ) : Prop :=
  if l < 8 * K then
    if m < 8 * K then
      if l % 2 = 0 ∧ m % 2 = 0 then
        2 * K < (m + 8 * K - l) % (8 * K) ∧ (m + 8 * K - l) % (8 * K) < 6 * K
      else if l % 2 = 1 ∧ m % 2 = 1 then
        2 * K ≤ (m + 8 * K - l) % (8 * K) ∧ (m + 8 * K - l) % (8 * K) ≤ 6 * K
      else
        2 * K + 1 ≤ (m + 8 * K - l) % (8 * K) ∧ (m + 8 * K - l) % (8 * K) ≤ 6 * K - 1
    else (l + 6 * K - (m - 8 * K)) % (4 * K) = 0
  else
    if m < 8 * K then (m + 6 * K - (l - 8 * K)) % (4 * K) = 0
    else ((m - 8 * K) + 6 * K - (l - 8 * K)) % (4 * K) = 0

instance (K l m : ℕ) : Decidable (Compat K l m) := by unfold Compat; infer_instance

/-- `lab` is a labelling of the vertices other than the centre `r` that passes the ring test
in its form for arbitrary subgraphs (`ring.cpp` with mode 16, `ring2.h`).
`chosen` lists the chosen neighbours of `r` with their directions. -/
structure RingLabelling (G : Graph) (K r : ℕ) (chosen : List (ℕ × ℕ)) (lab : ℕ → ℕ) :
    Prop where
  /-- every vertex has a label -/
  lt : ∀ v < G.n, v ≠ r → lab v < 12 * K
  /-- a neighbour of the centre is in the plane -/
  nbr : ∀ v < G.n, G.Adj r v → 8 * K ≤ lab v
  /-- the chosen neighbours have the given directions -/
  chosen_dir : ∀ c ∈ chosen, lab c.1 = 8 * K + c.2
  /-- a common neighbour of the centre and a chosen neighbour is a quarter turn further -/
  partner : ∀ c ∈ chosen, ∀ w < G.n, G.Adj r w → G.Adj c.1 w →
    lab w = 8 * K + (c.2 + 2 * K) % (4 * K)
  /-- joined vertices have compatible labels -/
  compat : ∀ e ∈ G.edges, e.1 < G.n → e.2 < G.n → e.1 ≠ r → e.2 ≠ r →
    Compat K (lab e.1) (lab e.2)
  /-- a line of one of the crosses holds at most one vertex -/
  inj : ∀ v < G.n, ∀ w < G.n, v ≠ r → w ≠ r → v ≠ w → lab v = lab w →
    ¬ (8 * K ≤ lab v ∧ lab v % 2 = 0)

/-- The ring test at the centre `r` with neighbours `a`, `b` does not refute the graph:
there is a labelling with the two crosses apart (`K = 2`), or one with `b` on the cross
of `a` (`K = 1`). -/
def RingPasses (G : Graph) (r a b : ℕ) : Prop :=
  (∃ lab, RingLabelling G 2 r [(a, 0), (b, 2)] lab) ∨
  (∃ lab, RingLabelling G 1 r [(a, 0), (b, 2)] lab)

end Ring
