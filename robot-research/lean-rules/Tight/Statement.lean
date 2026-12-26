import Ring.Statement

/-! Definitions for rule 1': triangles of a graph, colourings, and the triangles that are
left when the neighbours of a vertex are removed.  Nothing is proved here. -/

namespace Ring

instance (G : Graph) (v w : ℕ) : Decidable (G.Adj v w) := by
  unfold Graph.Adj; infer_instance

/-- The triangles of `G`, as triples `(u, v, w)` with `u < v < w < n`. -/
def Graph.triangles (G : Graph) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range G.n ×ˢ Finset.range G.n ×ˢ Finset.range G.n).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

/-- The triangles through the vertex `r`. -/
def Graph.trianglesAt (G : Graph) (r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  G.triangles.filter fun t => t.1 = r ∨ t.2.1 = r ∨ t.2.2 = r

/-- `v` is `r` or a neighbour of `r`. -/
def Graph.Near (G : Graph) (r v : ℕ) : Prop := v = r ∨ G.Adj r v

instance (G : Graph) (r v : ℕ) : Decidable (G.Near r v) := by
  unfold Graph.Near; infer_instance

/-- The triangles that are left when the neighbours of `r` are removed (`r` itself is then
in no triangle). -/
def Graph.trianglesAway (G : Graph) (r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  G.triangles.filter fun t => ¬ G.Near r t.1 ∧ ¬ G.Near r t.2.1 ∧ ¬ G.Near r t.2.2

/-- A colouring of `G`: no two joined vertices have colour 1, and every triangle of `G` has
exactly one vertex of colour 1.  Only the edges and triangles of `G` count, so a graph
without colouring stays without colouring when edges are added that make no new triangle. -/
structure IsColouring (G : Graph) (f : ℕ → Bool) : Prop where
  edge : ∀ e ∈ G.edges, ¬ (f e.1 = true ∧ f e.2 = true)
  tri : ∀ t ∈ G.triangles,
    (f t.1 = true ∧ f t.2.1 = false ∧ f t.2.2 = false) ∨
    (f t.1 = false ∧ f t.2.1 = true ∧ f t.2.2 = false) ∨
    (f t.1 = false ∧ f t.2.1 = false ∧ f t.2.2 = true)

/-- `G` has a colouring. -/
def Colourable (G : Graph) : Prop := ∃ f, IsColouring G f

end Ring
