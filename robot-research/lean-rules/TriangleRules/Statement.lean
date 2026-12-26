import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Triangle rules for Kochen-Specker systems: definitions and statements

Definitions and statements (as `Prop`s) only.  Proofs: `Rules.lean`.

`x : V → E` gives a vector of ℝ³ for every vertex.  `T` is a list (finite set) of triples of
vertices, the *listed* triples: those that a colouring must respect.  They need not be all
the orthogonal triples of the vectors, nor all the triangles of a graph.
-/

open scoped InnerProductSpace

namespace TriangleRules

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*}

/-- `x` embeds the graph `G`: nonzero vectors, distinct vertices on different lines, joined
vertices orthogonal.  Vertices that are not joined may be orthogonal too. -/
structure IsEmbedding (G : SimpleGraph V) (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

/-- Every listed triple consists of three vertices with nonzero, pairwise orthogonal
vectors. -/
def Realizes (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, t.card = 3 ∧ (∀ v ∈ t, x v ≠ 0) ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪x v, x w⟫_ℝ = 0

/-- No set of vertices (the 1s) meets every listed triple without containing two different
vertices with orthogonal vectors. -/
def VectorUncolourable (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-- No set of vertices (the 1s) meets every listed triple without containing two joined
vertices. -/
def GraphUncolourable (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-! ### The four octant classes of a frame -/

/-- The numbers are ≥ 0 or all ≤ 0, and at least two are not 0 (`pos_iff` in `Coord.lean`). -/
def Pos (x y z : ℝ) : Prop := 0 ≤ x * y ∧ 0 ≤ x * z ∧ 0 ≤ y * z ∧ 0 < x * y + x * z + y * z

/-- Signs of the four classes: `+++`, `-++`, `+-+`, `++-`. -/
def sg (k : Fin 4) (i : Fin 3) : ℝ := if k.val = i.val + 1 then -1 else 1

/-- The line of `v` lies in the closed octant of class `k` of the frame `a, b, c` (or in the
opposite octant) and is not an axis. -/
def InClass (a b c : E) (k : Fin 4) (v : E) : Prop :=
  Pos (sg k 0 * ⟪v, a⟫_ℝ) (sg k 1 * ⟪v, b⟫_ℝ) (sg k 2 * ⟪v, c⟫_ℝ)

/-- `a, b, c` are orthonormal. -/
def IsFrame (a b c : E) : Prop :=
  ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ⟪a, b⟫_ℝ = 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0

/-- `v` is on one of the three axes. -/
def OnAxis (a b c v : E) : Prop :=
  (⟪v, b⟫_ℝ = 0 ∧ ⟪v, c⟫_ℝ = 0) ∨ (⟪v, a⟫_ℝ = 0 ∧ ⟪v, c⟫_ℝ = 0) ∨ (⟪v, a⟫_ℝ = 0 ∧ ⟪v, b⟫_ℝ = 0)

/-- `v` lies in none of the three coordinate planes. -/
def OffPlanes (a b c v : E) : Prop := ⟪v, a⟫_ℝ ≠ 0 ∧ ⟪v, b⟫_ℝ ≠ 0 ∧ ⟪v, c⟫_ℝ ≠ 0

/-- **Frame lemma** (`frameLemma`).  If no listed triple is the frame itself, there are four
different listed triples `t 0, …, t 3`, none with a vector in a coordinate plane, and `t k`
has no vector in class `k` (and one in each other class). -/
def FrameLemma : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (a b c : E),
    Realizes x T → VectorUncolourable x T → IsFrame a b c →
    (∀ t ∈ T, ∃ v ∈ t, ¬OnAxis a b c (x v)) →
    ∃ t : Fin 4 → Finset V, Function.Injective t ∧ ∀ k, t k ∈ T ∧
      (∀ v ∈ t k, OffPlanes a b c (x v)) ∧ (∀ v ∈ t k, ¬InClass a b c k (x v)) ∧
      ∀ l ≠ k, ∃ v ∈ t k, InClass a b c l (x v)

open Classical in
/-- **Rule 1 for vectors** (`planeRule`).  For every plane (normal `n`, which need not be one
of the vectors) at least four listed triples have no vector in the plane.  Different vertices
may lie on one line. -/
def PlaneRule : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (n : E),
    Realizes x T → VectorUncolourable x T → n ≠ 0 →
    4 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, n⟫_ℝ ≠ 0}.card

open Classical in
/-- **Rule 2 for vectors** (`twoPlaneRule`).  Two orthogonal vectors `p`, `q`, not both on the
lines of one listed triple: at least four listed triples have no vector in the plane
orthogonal to `p`, in the one orthogonal to `q`, or in the one spanned by `p` and `q`. -/
def TwoPlaneRule : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (p q : E),
    Realizes x T → VectorUncolourable x T → p ≠ 0 → q ≠ 0 → ⟪p, q⟫_ℝ = 0 →
    (¬∃ t ∈ T, (∃ v ∈ t, ∃ r : ℝ, x v = r • p) ∧ ∃ w ∈ t, ∃ r : ℝ, x w = r • q) →
    4 ≤ {t ∈ T | ∀ v ∈ t, ⟪x v, p⟫_ℝ ≠ 0 ∧ ⟪x v, q⟫_ℝ ≠ 0 ∧
      ∀ r s : ℝ, x v ≠ r • p + s • q}.card

/-! ### Rules for graphs

`G` contains the pairs used to forbid colourings.  `K` contains the pairs known at the moment
(for example a partial graph of a solver); both may be smaller than the orthogonality graph. -/

open Classical in
/-- **Rule 1, listed triples** (`rule1Listed`). -/
def Rule1Listed : Prop :=
  ∀ {V : Type} (G K : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    IsEmbedding G x → (∀ v w, K.Adj v w → ⟪x v, x w⟫_ℝ = 0) → Realizes x T →
    GraphUncolourable G T → ∀ r, 4 ≤ {t ∈ T | ∀ v ∈ t, ¬K.Adj r v}.card

open Classical in
/-- **Rule 2, listed triples** (`rule2Listed`).  `r`, `u` have orthogonal vectors and no
*listed* triple contains both. -/
def Rule2Listed : Prop :=
  ∀ {V : Type} (G K : SimpleGraph V) (T : Finset (Finset V)) (x : V → E),
    IsEmbedding G x → (∀ v w, K.Adj v w → ⟪x v, x w⟫_ℝ = 0) → Realizes x T →
    GraphUncolourable G T → ∀ r u, r ≠ u → ⟪x r, x u⟫_ℝ = 0 → (¬∃ t ∈ T, r ∈ t ∧ u ∈ t) →
    4 ≤ {t ∈ T | ∀ v ∈ t, ¬K.Adj r v ∧ ¬K.Adj u v}.card

open Classical in
/-- **Rule 1** (`rule1`): the listed triples are the triangles of `G`. -/
def Rule1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ r, 4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v}.card

open Classical in
/-- **Rule 2** (`rule2`): the listed triples are the triangles of `G`. -/
def Rule2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ r u, G.Adj r u → (¬∃ w, G.Adj r w ∧ G.Adj u w) →
    4 ≤ {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, ¬G.Adj r v ∧ ¬G.Adj u v}.card

end TriangleRules
