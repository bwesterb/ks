import Exchange.Proofs

/-!
# Exchange: the main theorems

Text: `notebook/29`, sections 1 and 6, and `notebook/25`, section 1.
All definitions are in `Statement.lean`.
-/

open scoped InnerProductSpace symmDiff
open TriangleRules

namespace Exchange

/-! ### 1. Loose bases -/

/-- **Loose bases.**  `T` is any family of triples of `n` vertices, and every vertex lies in a
triple of `T`.  Then at least `2n - 5T` triples share no vertex with another one.  No graph, no
colouring, no space. -/
theorem loose_bases {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (Finset V))
    (h3 : ∀ t ∈ T, t.card = 3) (hcover : ∀ v, ∃ t ∈ T, v ∈ t) :
    2 * Fintype.card V ≤ 5 * T.card + (loose T).card := by
  have h := loose_count T fun t ht => (h3 t ht).le
  rwa [show T.biUnion id = Finset.univ by
    ext v; simpa using hcover v, Finset.card_univ] at h

open Classical in
/-- The same for a vertex-critical graph (bases = all triangles), and so for every graph of the
search. -/
theorem loose_bases_critical {V : Type} [Fintype V] {G : SimpleGraph V} (h : Critical G) :
    2 * Fintype.card V ≤ 5 * (G.cliqueFinset 3).card + (loose (G.cliqueFinset 3)).card :=
  loose_bases _ (fun _ ht => (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq) fun q => by
    obtain ⟨a, b, qa, qb, ab⟩ := h.in_triangle q
    exact ⟨{q, a, b}, tri_of_adj qa qb ab, by simp⟩

open Classical in
/-- **Eleven bases**, 29 rays: a Kochen-Specker system with fewest rays has at least three loose
bases; with 30 rays at least five. -/
theorem eleven_bases {V : Type} [Fintype V] {x : V → E} (h : IsSmallestKS x)
    (hT : ((orthGraph x).cliqueFinset 3).card = 11) :
    (Fintype.card V = 29 → 3 ≤ (loose ((orthGraph x).cliqueFinset 3)).card) ∧
    (Fintype.card V = 30 → 5 ≤ (loose ((orthGraph x).cliqueFinset 3)).card) := by
  have := loose_bases_critical h.critical
  omega

/-! ### 2. Exchange -/

/-- **Exchange lemma.**  Take two assignments `c`, `d` and any set of connected parts of the graph
on the vertices where they differ.  Exchange `c` for `d` on these parts.  The defects of the
result are the defects of `c` that do not meet the parts and the defects of `d` that do. -/
theorem exchange {V : Type*} {G : SimpleGraph V} {c d : Set V} (𝒞 : Set (Part G c d))
    (q : Finset V) :
    IsDefect G (c ∆ ⋃ C ∈ 𝒞, C.verts) q ↔
      (IsDefect G c q ∧ ¬Meets q (⋃ C ∈ 𝒞, C.verts)) ∨
      (IsDefect G d q ∧ Meets q (⋃ C ∈ 𝒞, C.verts)) := exchange_defects 𝒞 q

/-- **A mistake of both.**  In a graph without colouring, any two assignments share a defect, or
one connected part of the graph on the vertices where they differ meets a defect of each. -/
theorem common_defect_part {V : Type*} {G : SimpleGraph V} (h : NoColouring G) (c d : Set V) :
    (∃ q, IsDefect G c q ∧ IsDefect G d q) ∨
    ∃ C : Part G c d, (∃ q, IsDefect G c q ∧ Meets q C.verts) ∧
      ∃ r, IsDefect G d r ∧ Meets r C.verts := common_part h c d

/-- `NoColouring` is the notion of `lean-rules`. -/
theorem noColouring_iff_graphUncolourable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    NoColouring G ↔ GraphUncolourable G (G.cliqueFinset 3) := noColouring_iff

/-! ### 3. Linked gaps -/

/-- **Linked gaps.**  `x` is a Kochen-Specker system, `c` an assignment that is wrong only at the
right angle `u, v`.  Then for **every** `p` there is a chain of right angles from `u` or `v` to a
ray `a k` of a base with `p` in its gap; its rays are in turn 1 in `c` and at least 45 degrees from
`p`, and 0 in `c` and less than 45 degrees from `p`.  Unless `u` and `v` both lie in that base,
`a k` is its only 1. -/
theorem linked_gaps {V : Type} {x : V → E} (h : IsKS x) {c : Set V} {u v : V}
    (hc : WrongOnlyAt x c u v) (p : E) :
    ∃ (k : ℕ) (a b : ℕ → V) (t : Finset V), IsChain x c p u v k a b ∧ IsBase x t ∧ InGap x t p ∧
      a k ∈ t ∧ (¬(u ∈ t ∧ v ∈ t) → ∀ w ∈ t, w ∈ c → w = a k) := linked_gap h hc p

/-- The form with "more than 45 degrees": true if no ray is exactly 45 degrees from
`p`. -/
theorem linked_gaps_strict {V : Type} {x : V → E} (h : IsKS x) {c : Set V} {u v : V}
    (hc : WrongOnlyAt x c u v) (p : E) (hp : ∀ w, 2 * ⟪p, x w⟫_ℝ ^ 2 ≠ ‖p‖ ^ 2 * ‖x w‖ ^ 2) :
    ∃ (k : ℕ) (a b : ℕ → V) (t : Finset V), IsChain x c p u v k a b ∧
      (∀ i ≤ k, Far p (x (a i))) ∧ IsBase x t ∧ (∀ w ∈ t, Far p (x w)) ∧ a k ∈ t := by
  have far : ∀ w, ¬Near p (x w) → Far p (x w) := fun w hw => lt_of_le_of_ne (not_lt.1 hw) (hp w)
  obtain ⟨k, a, b, t, hch, ht, hg, hk, -⟩ := linked_gap h hc p
  exact ⟨k, a, b, t, hch, fun i hi => far _ (hch.ones i hi).2, ht, fun w hw => far _ (hg w hw), hk⟩

/-- **The text needs the words "at least".**  For every system and every such `c` there is a
direction (the bisector of `u` and `v`) for which no chain can start more than 45 degrees away:
`u` and `v` are both exactly 45 degrees from it. -/
theorem linked_gaps_strict_fails {V : Type} {x : V → E} (h : IsKS x) {c : Set V} {u v : V}
    (hc : WrongOnlyAt x c u v) :
    ∃ p : E, p ≠ 0 ∧ ∀ k a b, IsChain x c p u v k a b → ¬Far p (x (a 0)) := by
  obtain ⟨p, hp, e1, e2⟩ := bisector (h.ne_zero u) (h.ne_zero v) hc.orth
  refine ⟨p, hp, fun k a b hch hf => ?_⟩
  rcases hch.start with e | e <;> rw [e] at hf
  · exact absurd e1 (ne_of_lt hf)
  · exact absurd e2 (ne_of_lt hf)

/-- `Near` and `Far` in terms of angles between vectors (0 to 180 degrees). -/
theorem near_far_angle {p v : E} (hp : p ≠ 0) (hv : v ≠ 0) :
    (Near p v ↔ InnerProductGeometry.angle p v < Real.pi / 4 ∨
      3 * (Real.pi / 4) < InnerProductGeometry.angle p v) ∧
    (Far p v ↔ Real.pi / 4 < InnerProductGeometry.angle p v ∧
      InnerProductGeometry.angle p v < 3 * (Real.pi / 4)) :=
  ⟨near_iff_angle hp hv, far_iff_angle hp hv⟩

/-! ### 4. Lemma H -/

/-- **Lemma H.**  If `p` lies in the gap of `B` and of no other base of a Kochen-Specker system,
every ray of `B` has a neighbour outside `B` less than 45 degrees from `p`. -/
theorem lemmaH {V : Type} {x : V → E} (h : IsKS x) {B : Finset V} {p : E}
    (hgap : InGap x B p) (honly : ∀ t, IsBase x t → InGap x t p → t = B) :
    ∀ b ∈ B, ∃ w, w ∉ B ∧ ⟪x b, x w⟫_ℝ = 0 ∧ Near p (x w) := fun _ hb => lemma_H h hgap honly hb

/-- **The same side.**  `a, b, d` an orthogonal base, `w ⟂ a` less than 45 degrees from `p`, `b`
and `d` not: then `⟨p,b⟩⟨p,d⟩` and `⟨w,b⟩⟨w,d⟩` have the same sign and are not 0. -/
theorem same_side {a b d p w : E} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (ab : ⟪a, b⟫_ℝ = 0)
    (ad : ⟪a, d⟫_ℝ = 0) (bd : ⟪b, d⟫_ℝ = 0) (aw : ⟪a, w⟫_ℝ = 0) (hw : Near p w)
    (pb : ¬Near p b) (pd : ¬Near p d) :
    0 < (⟪p, b⟫_ℝ * ⟪p, d⟫_ℝ) * (⟪w, b⟫_ℝ * ⟪w, d⟫_ℝ) := half_gap ha hb hd ab ad bd aw hw pb pd

/-- **Consequence.**  If all neighbours of `a` outside the base `a, b, d` are on one side (`σ` is
its sign), the gaps of the other bases and one half of the gap of this base cover the sphere. -/
theorem half_gap_covers {V : Type} {x : V → E} [DecidableEq V] (h : IsKS x) {a b d : V}
    (hB : IsBase x {a, b, d}) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) {σ : ℝ} (hσ : σ ≠ 0)
    (hside : ∀ w, w ∉ ({a, b, d} : Finset V) → ⟪x a, x w⟫_ℝ = 0 →
      0 ≤ σ * (⟪x w, x b⟫_ℝ * ⟪x w, x d⟫_ℝ)) (p : E) :
    (∃ t, IsBase x t ∧ t ≠ {a, b, d} ∧ InGap x t p) ∨
      (InGap x {a, b, d} p ∧ 0 < σ * (⟪p, x b⟫_ℝ * ⟪p, x d⟫_ℝ)) :=
  half_gap_cover h hB hab had hbd hσ hside p

end Exchange
