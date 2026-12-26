import TriangleRules.RuleV
import RuleB.Rule

/-!
# From a smallest Kochen-Specker system to its full orthogonality graph

* `IsKS x`: the vectors `x v` are a Kochen-Specker system (nonzero, on different lines, no
  colouring: every set of vertices without two orthogonal members misses an orthogonal triple).
* `HasKS m`: a system with `m` rays exists.  `IsSmallestKS x`: `x` is one and no smaller exists.
* `orthGraph x`: the full orthogonality graph.
* Combinatorial part (any graph, no geometry): `Needed`, `Critical`, every vertex in a triangle,
  a third neighbour, Theorem M.
-/

open scoped InnerProductSpace
open Classical

namespace TriangleRules

variable {V : Type}

/-! ### Kochen-Specker systems -/

/-- The vectors `x v` are a Kochen-Specker system: nonzero, pairwise on different lines, and no
set `c` of vertices (the 1s) without two orthogonal members meets every orthogonal triple. -/
structure IsKS (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  uncolourable : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) →
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪x u, x v⟫_ℝ = 0 ∧ ⟪x u, x w⟫_ℝ = 0 ∧ ⟪x v, x w⟫_ℝ = 0 ∧
      u ∉ c ∧ v ∉ c ∧ w ∉ c

/-- A Kochen-Specker system with `m` rays exists. -/
def HasKS (m : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (y : W → E), Fintype.card W = m ∧ IsKS y

/-- `x` is a Kochen-Specker system and none with fewer rays exists. -/
structure IsSmallestKS [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  least : ∀ m, m < Fintype.card V → ¬HasKS m

/-- The full orthogonality graph: different vertices with orthogonal vectors are joined. -/
def orthGraph (x : V → E) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem orthGraph_adj {x : V → E} {v w : V} :
    (orthGraph x).Adj v w ↔ v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0 := Iff.rfl

/-! ### Graphs: needed vertices -/

/-- `q` is needed: `G - q` has a colouring (triangles through `q` are not asked for). -/
def Needed [Fintype V] (G : SimpleGraph V) (q : V) : Prop :=
  ∃ c : Set V, q ∉ c ∧ (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧
    ∀ t ∈ G.cliqueFinset 3, q ∉ t → ∃ v ∈ t, v ∈ c

/-- `G` is vertex-critical: no colouring (bases = all triangles), every vertex needed. -/
structure Critical [Fintype V] (G : SimpleGraph V) : Prop where
  uncol : GraphUncolourable G (G.cliqueFinset 3)
  needed : ∀ q, Needed G q

/-- A triangle through `q` is `{q, a, b}`. -/
theorem tri_mem {G : SimpleGraph V} {t : Finset V} (ht : G.IsNClique 3 t) {q : V} (hq : q ∈ t) :
    ∃ a b, G.Adj q a ∧ G.Adj q b ∧ G.Adj a b ∧ t = {q, a, b} := by
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with e | e | e
  · subst e; exact ⟨b, d, hab, had, hbd, rfl⟩
  · subst e; exact ⟨a, d, hab.symm, hbd, had, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
  · subst e; exact ⟨a, b, had.symm, hbd.symm, hab, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩

theorem tri_of_adj [Fintype V] {G : SimpleGraph V} {a b d : V} (hab : G.Adj a b) (had : G.Adj a d)
    (hbd : G.Adj b d) : ({a, b, d} : Finset V) ∈ G.cliqueFinset 3 :=
  SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨a, b, d, hab, had, hbd, rfl⟩)

/-- **Every vertex of a vertex-critical graph is in a triangle.** -/
theorem Critical.in_triangle [Fintype V] {G : SimpleGraph V} (h : Critical G) (q : V) :
    ∃ a b, G.Adj q a ∧ G.Adj q b ∧ G.Adj a b := by
  obtain ⟨c, -, hc, ht⟩ := h.needed q
  obtain ⟨t, htT, hnot⟩ := h.uncol c hc
  by_cases hqt : q ∈ t
  · obtain ⟨a, b, h1, h2, h3, -⟩ := tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 htT) hqt
    exact ⟨a, b, h1, h2, h3⟩
  · obtain ⟨v, hv, hvc⟩ := ht t htT hqt
    exact absurd hvc (hnot v hv)

/-- **Degree at least 3, with the place of the third neighbour**: a vertex `q` of a vertex-critical
graph in a triangle `{q, a, b}` has a neighbour other than `a`, `b`. -/
theorem Critical.third [Fintype V] {G : SimpleGraph V} (h : Critical G) {q a b : V}
    (qa : G.Adj q a) (qb : G.Adj q b) (ab : G.Adj a b) : ∃ y, G.Adj q y ∧ y ≠ a ∧ y ≠ b := by
  by_contra hy
  have hy' : ∀ y, G.Adj q y → y = a ∨ y = b := by
    intro y qy
    by_contra hn
    exact hy ⟨y, qy, fun e => hn (Or.inl e), fun e => hn (Or.inr e)⟩
  obtain ⟨c, hqc, hc, ht⟩ := h.needed q
  by_cases hab : a ∈ c ∨ b ∈ c
  · -- `c` is a colouring of `G`
    obtain ⟨t, htT, hnot⟩ := h.uncol c hc
    by_cases hqt : q ∈ t
    · obtain ⟨a', b', h1, h2, h3, rfl⟩ := tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 htT) hqt
      have ha : a ∈ ({q, a', b'} : Finset V) ∧ b ∈ ({q, a', b'} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hy' a' h1 with e1 | e1 <;> rcases hy' b' h2 with e2 | e2
        · exact absurd (e1.trans e2.symm) h3.ne
        · exact ⟨Or.inr (Or.inl e1.symm), Or.inr (Or.inr e2.symm)⟩
        · exact ⟨Or.inr (Or.inr e2.symm), Or.inr (Or.inl e1.symm)⟩
        · exact absurd (e1.trans e2.symm) h3.ne
      rcases hab with e | e
      · exact hnot a ha.1 e
      · exact hnot b ha.2 e
    · obtain ⟨v, hv, hvc⟩ := ht t htT hqt
      exact hnot v hv hvc
  · -- `c` with `q` is a colouring of `G`
    have hnb : ∀ w ∈ c, ¬G.Adj q w := by
      intro w hw qw
      rcases hy' w qw with rfl | rfl
      · exact hab (Or.inl hw)
      · exact hab (Or.inr hw)
    have hc' : ∀ v ∈ insert q c, ∀ w ∈ insert q c, ¬G.Adj v w := by
      intro v hv w hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · exact G.loopless.irrefl _
      · exact hnb w hw
      · exact fun e => hnb v hv e.symm
      · exact hc v hv w hw
    obtain ⟨t, htT, hnot⟩ := h.uncol _ hc'
    have hqt : q ∉ t := fun e => hnot q e (Set.mem_insert _ _)
    obtain ⟨v, hv, hvc⟩ := ht t htT hqt
    exact hnot v hv (Set.mem_insert_of_mem _ hvc)

/-- Every vertex of a vertex-critical graph has degree at least 3. -/
theorem Critical.three_le_degree [Fintype V] {G : SimpleGraph V} (h : Critical G) (q : V) :
    3 ≤ G.degree q := by
  obtain ⟨a, b, qa, qb, ab⟩ := h.in_triangle q
  obtain ⟨y, qy, ya, yb⟩ := h.third qa qb ab
  have hs : ({a, b, y} : Finset V) ⊆ G.neighborFinset q := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, y} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, y, ab.ne, fun e => ya e.symm, fun e => yb e.symm, rfl⟩
  have := Finset.card_le_card hs
  rw [h3] at this
  exact this

/-! ### Theorem M (theory/D2/PROOF.md) -/

/-- **Theorem M, the form that is proved.**  `G` vertex-critical, `{a, p, q}` a triangle, the only
one through `q`.  Then some neighbour `w ≠ p` of `a` lies in a triangle that does not contain `a`.
(`G` uncolourable and `q` needed are all that is used.) -/
theorem theoremM_core [Fintype V] {G : SimpleGraph V}
    (hU : GraphUncolourable G (G.cliqueFinset 3)) {a p q : V} (hN : Needed G q)
    (ap : G.Adj a p) (aq : G.Adj a q) (pq : G.Adj p q)
    (hq : ∀ t ∈ G.cliqueFinset 3, q ∈ t → a ∈ t ∧ p ∈ t) :
    ∃ w, G.Adj a w ∧ w ≠ p ∧ ∃ t ∈ G.cliqueFinset 3, w ∈ t ∧ a ∉ t := by
  by_contra hH
  have H : ∀ w, G.Adj a w → w ≠ p → ∀ t ∈ G.cliqueFinset 3, w ∈ t → a ∈ t := by
    intro w aw wp t ht wt
    by_contra hat
    exact hH ⟨w, aw, wp, t, ht, wt, hat⟩
  obtain ⟨c, hqc, hc, ht⟩ := hN
  by_cases hap : a ∈ c ∨ p ∈ c
  · -- `c` is a colouring of `G`
    obtain ⟨t, htT, hnot⟩ := hU c hc
    by_cases hqt : q ∈ t
    · obtain ⟨h1, h2⟩ := hq t htT hqt
      rcases hap with e | e
      · exact hnot a h1 e
      · exact hnot p h2 e
    · obtain ⟨v, hv, hvc⟩ := ht t htT hqt
      exact hnot v hv hvc
  · -- put `a` to 1 and its neighbours to 0
    let c' : Set V := insert a {v | v ∈ c ∧ ¬G.Adj a v}
    have hc' : ∀ v ∈ c', ∀ w ∈ c', ¬G.Adj v w := by
      intro v hv w hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · exact G.loopless.irrefl _
      · exact hw.2
      · exact fun e => hv.2 e.symm
      · exact hc v hv.1 w hw.1
    obtain ⟨t, htT, hnot⟩ := hU c' hc'
    have hat : a ∉ t := fun e => hnot a e (Set.mem_insert _ _)
    have hqt : q ∉ t := fun e => hat (hq t htT e).1
    obtain ⟨v, hv, hvc⟩ := ht t htT hqt
    by_cases av : G.Adj a v
    · have vp : v ≠ p := by rintro rfl; exact hap (Or.inr hvc)
      exact hat (H v av vp t htT hv)
    · exact hnot v hv (Set.mem_insert_of_mem _ ⟨hvc, av⟩)

/-- `v` is loose: in exactly one triangle. -/
def Loose [Fintype V] (G : SimpleGraph V) (v : V) : Prop := ∃! t, t ∈ G.cliqueFinset 3 ∧ v ∈ t

/-- `y` is a partner of `a`: joined, in no common triangle. -/
def Partner (G : SimpleGraph V) (a y : V) : Prop := G.Adj a y ∧ ¬∃ z, G.Adj a z ∧ G.Adj y z

/-- **Theorem M** as in theory/D2/PROOF.md.  `G` vertex-critical, `{a, p, q}` a triangle with `q`
loose, and every mate of `a` other than `p` loose (so at most one mate of `a` lies in two or more
triangles).  Then `a` has a partner.  (The number of triangles through `a` plays no role.) -/
theorem theoremM [Fintype V] {G : SimpleGraph V} (h : Critical G) {a p q : V}
    (ap : G.Adj a p) (aq : G.Adj a q) (pq : G.Adj p q)
    (hl : ∀ w z, G.Adj a w → G.Adj a z → G.Adj w z → w ≠ p → Loose G w) :
    ∃ y, Partner G a y := by
  have key : ∀ w z, G.Adj a w → G.Adj a z → G.Adj w z → w ≠ p →
      ∀ t ∈ G.cliqueFinset 3, w ∈ t → t = {a, w, z} := by
    intro w z aw az wz wp t ht wt
    obtain ⟨t0, -, huniq⟩ := hl w z aw az wz wp
    have e1 := huniq t ⟨ht, wt⟩
    have e2 := huniq {a, w, z} ⟨tri_of_adj aw az wz, by simp⟩
    rw [e1, e2]
  have hq : ∀ t ∈ G.cliqueFinset 3, q ∈ t → a ∈ t ∧ p ∈ t := by
    intro t ht qt
    have e := key q p aq ap pq.symm pq.ne' t ht qt
    rw [e]; simp
  obtain ⟨w, aw, wp, t, ht, wt, hat⟩ := theoremM_core h.uncol (h.needed q) ap aq pq hq
  refine ⟨w, aw, ?_⟩
  rintro ⟨z, az, wz⟩
  have e := key w z aw az wz wp t ht wt
  exact hat (by rw [e]; simp)

end TriangleRules
