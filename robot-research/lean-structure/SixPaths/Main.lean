import SixPaths.Many
import SixPaths.Transport

/-!
# Alternating paths that determine rays: main theorems (math-model 060h, sections 1 to 4)

`IsKS x`: the vectors `x v` are a Kochen-Specker system; `IsRays x`: nonzero vectors on different lines; `orthGraph x`: the graph of all right
angles.  No theorem has a hypothesis that is not in the text.  What needs only a graph is said for a graph `G`; what needs space uses it only
through `NoSquare G` (no ring of four right angles), except the labelling by octants and the turning of section 4.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings

namespace SixPaths

section graph
variable {V : Type*} {G : SimpleGraph V} {T : Set (Finset V)} {A B : Set V}

/-! ### Section 1 -/

/-- **The path test (any graph, bases = cliques of any size).**  `A`, `B` are disjoint independent sets, each base has a point in `A ∪ B`, and no
independent set meets every base.  Then there is a shortest alternating path from a base without points of `B` to a base without points of
`A`; and for EVERY alternating path: its bases are different, it has `2 k` different points, a contact that lies in a base uses a base
outside the list.  On a shortest one every chord goes backwards and lies in no base. -/
theorem path_test (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) (hAB : Disjoint A B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B)
    (hu : Uncolourable G T) :
    (∃ k a b F, IsShortest G T A B k a b F) ∧
    (∀ k a b F, IsPath G T A B k a b F → (∀ i ≤ k, ∀ j ≤ k, F i = F j → i = j) ∧ (pathPoints k a b).ncard = 2 * k ∧
      ∀ i < k, ∀ t, a i ∈ t → b i ∈ t → ∀ j ≤ k, F j ≠ t) ∧
    ∀ k a b F, IsShortest G T A B k a b F → ∀ i < k, ∀ j < k, G.Adj (a i) (b j) →
      j = i ∨ j + 1 = i ∨ j + 1 < i ∧ ∀ t ∈ T, a i ∈ t → b j ∉ t :=
  ⟨exists_shortest (exists_path hA hB hm fun c _ ic => hu c ic),
    fun _ _ _ _ h => ⟨h.bases_ne hT hA, h.card_points hAB, fun _ hi _ h1 h2 => h.contact_base hT hA hB hi h1 h2⟩,
    fun _ _ _ _ h _ hi _ hj o => IsPath.chord h hi hj o⟩

/-- **The path test is exact** (not in the text): a path exists if and only if no independent set inside `A ∪ B` meets every base. -/
theorem path_iff (hT : Cliques G T) (hA : Independent G A) (hB : Independent G B) (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) :
    (∃ k a b F, IsPath G T A B k a b F) ↔ UncolourableIn G T A B := by
  refine ⟨fun ⟨k, a, b, F, h⟩ c hc ic => ?_, exists_path hA hB hm⟩
  obtain ⟨i, hi, h1⟩ := h.toIsWalk.missed hT hA hB hc ic
  exact ⟨F i, h.base i hi, h1⟩

/-- **With space**: next bases of a path are disjoint, and the contact is the only right angle between them.  (Bases with at least three
points in a graph without rings of four.) -/
theorem next_disjoint (hG : NoSquare G) (hT : Cliques G T) (h3 : ∀ t ∈ T, 3 ≤ t.card) (hA : Independent G A) (hB : Independent G B) {k : ℕ}
    {a b : ℕ → V} {F : ℕ → Finset V} (h : IsPath G T A B k a b F) {i : ℕ} (hi : i < k) :
    Disjoint (F i) (F (i + 1)) ∧ ∀ u ∈ F i, ∀ w ∈ F (i + 1), G.Adj u w → u = a i ∧ w = b i :=
  ⟨h.disjoint hG hT h3 hA hB hi, fun _ hu _ hw o => h.contact_unique hG hT h3 hA hB hi hu hw o⟩

/-- The pairs `i < j` of labels. -/
abbrev Pairs (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem pairs_ne {n : ℕ} {p q : Pairs n} (h : p ≠ q) : s(p.1.1, p.1.2) ≠ s(q.1.1, q.1.2) := fun e => h (Subtype.ext (by
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Prod.ext e1 e2
  · have := p.2; rw [e1, e2] at this; exact absurd this (not_lt.2 q.2.le)))

/-- **A path for each pair of `n` labels** (graph only): bases are cliques with at least `n - 1` points.  The paths of different pairs have no
edge in common; and for paths for all pairs, twice the number of contacts is at most `n - 1` times the number of points. -/
theorem paths_of_labels [Fintype V] (hT : Cliques G T) (hu : Uncolourable G T) {n : ℕ} (hc : ∀ t ∈ T, n ≤ t.card + 1) (l : G.Coloring (Fin n)) :
    (∀ p : Pairs n, ∃ k a b F, IsPath G T (cls l p.1.1) (cls l p.1.2) k a b F) ∧
    ∀ (k : Pairs n → ℕ) (a b : Pairs n → ℕ → V) (F : Pairs n → ℕ → Finset V),
      (∀ p, IsPath G T (cls l p.1.1) (cls l p.1.2) (k p) (a p) (b p) (F p)) →
      (∀ p, pathEdges (k p) (a p) (b p) ⊆ G.edgeSet) ∧
      (∀ p q, p ≠ q → Disjoint (pathEdges (k p) (a p) (b p)) (pathEdges (k q) (a q) (b q))) ∧ 2 * ∑ p, k p ≤ (n - 1) * Fintype.card V := by
  refine ⟨fun p => exists_path_labels (l := l) hu hT hc p.2.ne, fun k a b F h => ⟨fun p e he => ((h p).edge_labels hT p.2.ne he).1,
    fun p q ne => edges_disjoint hT p.2.ne q.2.ne (pairs_ne ne) (h p) (h q), ?_⟩⟩
  have h1 := sum_length_le (G := G) (T := T) (l := l) (k := fun i j => if c : i < j then k ⟨(i, j), c⟩ else 0) fun i j c =>
    ⟨a ⟨(i, j), c⟩, b ⟨(i, j), c⟩, F ⟨(i, j), c⟩, by simpa [c] using h ⟨(i, j), c⟩⟩
  rw [Finset.sum_subtype (p := fun p : Fin n × Fin n => p.1 < p.2) _ (by simp)] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [dite_eq_left p.2]

/-! ### Section 2 -/

section many
variable {T : Finset (Finset V)}

/-- **At least `D = |T| - α` paths with disjoint lists of bases** (graph only): if every independent set misses at least `D` bases. -/
theorem many (hT : Cliques G (T : Set (Finset V))) (hA : Independent G A) (hB : Independent G B) (hAB : Disjoint A B)
    (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) {D : ℕ} (hD : ∀ c, Independent G c → met T c + D ≤ T.card) :
    ∃ (k : Fin D → ℕ) (a b : Fin D → ℕ → V) (F : Fin D → ℕ → Finset V), (∀ m, IsPath G (T : Set (Finset V)) A B (k m) (a m) (b m) (F m)) ∧
      ∀ m m', m ≠ m' → ∀ i ≤ k m, ∀ j ≤ k m', F m i ≠ F m' j :=
  many_paths hT hA hB hAB hm fun c _ ic => hD c ic

/-- **The exact number** (not in the text): there are `D` paths from `A` to `B` with disjoint lists of bases if AND ONLY IF every independent set
inside `A ∪ B` misses at least `D` bases. -/
theorem many_iff (hT : Cliques G (T : Set (Finset V))) (hA : Independent G A) (hB : Independent G B) (hAB : Disjoint A B)
    (hm : ∀ t ∈ T, ∃ u ∈ t, u ∈ A ∨ u ∈ B) (D : ℕ) :
    (∃ (k : Fin D → ℕ) (a b : Fin D → ℕ → V) (F : Fin D → ℕ → Finset V), (∀ m, IsPath G (T : Set (Finset V)) A B (k m) (a m) (b m) (F m)) ∧
      ∀ m m', m ≠ m' → ∀ i ≤ k m, ∀ j ≤ k m', F m i ≠ F m' j) ↔ ∀ c, c ⊆ A ∪ B → Independent G c → met T c + D ≤ T.card := by
  classical
  refine ⟨?_, fun h => many_paths hT hA hB hAB hm h⟩
  rintro ⟨k, a, b, F, h, hd⟩ c hc ic
  choose i hi hn using fun m => (h m).toIsWalk.missed hT hA hB hc ic
  have h1 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin D))) (t := T.filter fun t => ¬∃ u ∈ t, u ∈ c) (fun m => F m (i m))
    (fun m _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(h m).base _ (hi m), fun ⟨u, hu, uc⟩ => hn m u hu uc⟩)) fun m _ m' _ e => by
      by_contra ne; exact hd m m' ne _ (hi m) _ (hi m') e
  have h2 : met T c + (T.filter fun t => ¬∃ u ∈ t, u ∈ c).card = T.card := by
    unfold met; convert Finset.card_filter_add_card_filter_not (s := T) (fun t => ∃ u ∈ t, u ∈ c)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- **`D ≤ r(v)`**: if some independent set meets all bases without `v`, then `D` is at most the number of bases that contain `v`. -/
theorem le_degree [DecidableEq V] {v : V} (hv : ∃ c, Independent G c ∧ ∀ t ∈ T, v ∉ t → ∃ u ∈ t, u ∈ c) {D : ℕ}
    (hD : ∀ c, Independent G c → met T c + D ≤ T.card) : D ≤ (T.filter fun t => v ∈ t).card := by
  obtain ⟨c, ic, h⟩ := hv
  have h1 := hD c ic
  have h2 : (T.filter fun t => v ∉ t).card ≤ met T c := le_met fun t ht => by
    rw [Finset.mem_filter] at ht; exact ⟨ht.1, h t ht.1 ht.2⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := T) (fun t => v ∈ t)
  omega

/-- Uncolourable says `D ≥ 1`: every independent set misses at least one base. -/
theorem one_le (hu : Uncolourable G (T : Set (Finset V))) : ∀ c, Independent G c → met T c + 1 ≤ T.card := fun c ic => by
  classical
  obtain ⟨t, ht, h⟩ := hu c ic
  have : met T c < T.card := by
    unfold met
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, ht, fun ⟨u, hu, uc⟩ => h u hu uc⟩)
  omega

end many

/-! ### Section 3 -/

/-- **Two odd cycles through `v` for each pair of labels.**  `G` is a graph without rings of four, uncolourable for all its triangles, `l` a proper
labelling with three labels of all points but `v`.  Both path problems have solutions.  For every solution of P: `k ≥ 2`, both end bases
contain `v`, the end points are not joined, and P is a simple incidence ring of length `2 k + 1`.  For every solution of Q: a cycle of
length `2 k + 3`; a simple incidence ring if `h`, `h'` are not joined; otherwise `k ≥ 2` and without `v` it is a simple ring of length `2 k + 2`. -/
theorem two_cycles (hG : NoSquare G) (hu : Uncolourable G (allBases G)) {v : V} {l : V → Fin 3} (hl : ProperOff G v l) {i j : Fin 3} (hij : i ≠ j) :
    (∃ k a b F, PathP G v l i j k a b F) ∧ (∃ k a b F h h', PathQ G v l i j k a b F h h') ∧
    (∀ k a b F, PathP G v l i j k a b F → 2 ≤ k ∧ v ∈ F 0 ∧ v ∈ F k ∧ ¬G.Adj (a 0) (b (k - 1)) ∧ IsSimpleRing G (2 * k + 1) (cycP v k a b)) ∧
    ∀ k a b F h h', PathQ G v l i j k a b F h h' → IsCycle G (2 * k + 3) (cycQ v h h' k a b) ∧
      (¬G.Adj h h' → IsSimpleRing G (2 * k + 3) (cycQ v h h' k a b)) ∧
      (G.Adj h h' → 2 ≤ k ∧ ¬IsSimpleRing G (2 * k + 3) (cycQ v h h' k a b) ∧
        IsSimpleRing G (2 * k + 2) fun m => if m = 2 * k + 2 then h else cycQ v h h' k a b (m + 1)) := by
  classical
  refine ⟨exists_P hu hl hij, exists_Q hG hu hl hij, fun k a b F H => ⟨H.two_le hG hl, H.start_mem hl, H.stop_mem hl, fun o => ?_, H.ring hG hl hij⟩,
    fun k a b F h h' H => ⟨H.cycle hij, H.ring hl hij, H.even_ring hG hl hij⟩⟩
  have k2 := H.two_le hG hl
  have a0 := H.inA 0 (by omega)
  have b0 := H.inB (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at b0
  have v0 := (H.base 0 (by omega)).isClique (H.start_mem hl) a0.2 a0.1.1.symm
  have v1 := (H.base k le_rfl).isClique (H.stop_mem hl) b0.2 b0.1.1.symm
  have := hG.common (t := {v, a 0, b (k - 1)}) (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, v0, v1, o, rfl⟩) (H.base 0 (by omega)) a0.1.1.symm
    (by simp) (by simp) (H.start_mem hl) a0.2
  exact H.first (b (k - 1)) (this ▸ by simp) b0.1

/-- **Cycles for different pairs of labels.**  Two cycles P have no common edge at all, also at `v`, and their mates `a 0`, `b (k - 1)` of `v` are
four different rays (so three cycles P use six).  A common edge of any other two of the cycles contains `v`. -/
theorem different_pairs (hG : NoSquare G) {v : V} {l : V → Fin 3} (hl : ProperOff G v l) {i j i' j' : Fin 3} (hij : i ≠ j)
    (ne : s(i, j) ≠ s(i', j')) {k k' : ℕ} {a b a' b' : ℕ → V} {F F' : ℕ → Finset V} :
    (∀ (_ : PathP G v l i j k a b F) (_ : PathP G v l i' j' k' a' b' F'), Disjoint (cycleEdges (2 * k + 1) (cycP v k a b)) (cycleEdges (2 * k' + 1) (cycP v k' a' b')) ∧
      a 0 ≠ a' 0 ∧ a 0 ≠ b' (k' - 1) ∧ b (k - 1) ≠ a' 0 ∧ b (k - 1) ≠ b' (k' - 1) ∧ a 0 ≠ b (k - 1)) ∧
    (∀ h h' (_ : PathP G v l i j k a b F) (_ : PathQ G v l i' j' k' a' b' F' h h'),
      ∀ e ∈ cycleEdges (2 * k + 1) (cycP v k a b), e ∈ cycleEdges (2 * k' + 3) (cycQ v h h' k' a' b') → v ∈ e) ∧
    ∀ h h' g g' (_ : PathQ G v l i j k a b F h h') (_ : PathQ G v l i' j' k' a' b' F' g g'),
      ∀ e ∈ cycleEdges (2 * k + 3) (cycQ v h h' k a b), e ∈ cycleEdges (2 * k' + 3) (cycQ v g g' k' a' b') → v ∈ e := by
  have lP : ∀ {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}, PathP G v l i j k a b F → ∀ e ∈ cycleEdges (2 * k + 1) (cycP v k a b), v ∉ e →
      e.map l = s(i, j) := fun H e he hv => by
    have := H.pos
    exact edge_off _ _ (by omega) (fun m h1 h2 => H.labels h1 h2) cycP_end cycP_zero he hv
  have lQ : ∀ {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V} {h h' : V}, PathQ G v l i j k a b F h h' →
      ∀ e ∈ cycleEdges (2 * k + 3) (cycQ v h h' k a b), v ∉ e → e.map l = s(i, j) := fun H e he hv =>
    edge_off _ _ (by omega) (fun m h1 h2 => H.labels h1 h2) cycQ_end cycQ_zero he hv
  refine ⟨fun H H' => ?_, fun h h' H H' e he he' => by_contra fun hv => ne ((lP H e he hv).symm.trans (lQ H' e he' hv)),
    fun h h' g g' H H' e he he' => by_contra fun hv => ne ((lQ H e he hv).symm.trans (lQ H' e he' hv))⟩
  obtain ⟨m1, m2⟩ := H.mates hl
  obtain ⟨m1', m2'⟩ := H'.mates hl
  have n1 : a 0 ≠ a' 0 := fun e => ne (by obtain ⟨r, s⟩ := m1.unique hG hl (e ▸ m1'); rw [r, s])
  have n2 : a 0 ≠ b' (k' - 1) := fun e => ne (by obtain ⟨r, s⟩ := m1.unique hG hl (e ▸ m2'); rw [r, s, Sym2.eq_swap])
  have n3 : b (k - 1) ≠ a' 0 := fun e => ne (by obtain ⟨r, s⟩ := m2.unique hG hl (e ▸ m1'); rw [r, s, Sym2.eq_swap])
  have n4 : b (k - 1) ≠ b' (k' - 1) := fun e => ne (by obtain ⟨r, s⟩ := m2.unique hG hl (e ▸ m2'); rw [r, s])
  refine ⟨Set.disjoint_left.2 fun e he he' => ?_, n1, n2, n3, n4, fun e => hij (by rw [← m1.2.1, ← m2.2.1, e])⟩
  by_cases hv : v ∈ e
  · -- an edge at `v` leads to one of the two mates
    have at' : ∀ {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}, PathP G v l i j k a b F → e ∈ cycleEdges (2 * k + 1) (cycP v k a b) →
        e = s(v, a 0) ∨ e = s(v, b (k - 1)) := fun {i j k a b F} H he => by
      have pp := H.pos
      obtain ⟨m, hm, rfl⟩ := he
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · exact Or.inl (by rw [cycP_zero, show 0 + 1 = 2 * 0 + 1 by rfl, cycP_a pp])
      by_cases c : m = 2 * k
      · subst c
        refine Or.inr ?_
        rw [cycP_end]
        conv_lhs => rw [show 2 * k = 2 * (k - 1) + 2 by omega, cycP_b (by omega)]
        exact Sym2.eq_swap
      · rcases Sym2.mem_iff.1 hv with q | q
        · exact ((H.labels h0 (by omega)).1 q.symm).elim
        · exact ((H.labels (m := m + 1) (by omega) (by omega)).1 q.symm).elim
    rcases at' H he with q | q <;> rcases at' H' he' with q' | q' <;> rw [q] at q' <;> have q' := Sym2.congr_right.1 q'
    exacts [n1 q', n2 q', n3 q', n4 q']
  · exact ne ((lP H e he hv).symm.trans (lP H' e he' hv))

/-- **Overlap** of P and Q for the same pair of labels: a common edge off `v` that is in no base is travelled in opposite directions; if P and Q have the
same edges, then they are the same cycle, every edge is in a base and every point of it is in two bases. -/
theorem overlap (hG : NoSquare G) {v : V} {l : V → Fin 3} (hl : ProperOff G v l) {i j : Fin 3} (hij : i ≠ j) {k k' : ℕ} {a b a' b' : ℕ → V}
    {F F' : ℕ → Finset V} {h h' : V} (H : PathP G v l i j k a b F) (H' : PathQ G v l i j k' a' b' F' h h') :
    (∀ m m', 0 < m → m < 2 * k → 0 < m' → m' < 2 * k' + 2 →
      s(cycP v k a b m, cycP v k a b (m + 1)) = s(cycQ v h h' k' a' b' m', cycQ v h h' k' a' b' (m' + 1)) →
      (∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t) ∨
        cycP v k a b m = cycQ v h h' k' a' b' (m' + 1) ∧ cycP v k a b (m + 1) = cycQ v h h' k' a' b' m') ∧
    (cycleEdges (2 * k + 1) (cycP v k a b) = cycleEdges (2 * k' + 3) (cycQ v h h' k' a' b') →
      (∀ m < 2 * k + 1, cycP v k a b m = cycQ v h h' k' a' b' m) ∧
      (∀ m < 2 * k + 1, ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t) ∧ ∀ m < 2 * k + 1, Shared G (cycP v k a b m)) := by
  refine ⟨fun m m' h0 hm h0' hm' e => ?_, coincide H H' hG hl hij⟩
  by_cases c : ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t
  · exact Or.inl c
  · exact Or.inr (overlap_opposite H H' hij h0 hm h0' hm' e c)

end graph

/-! ### Systems of rays -/

variable {V : Type} {x : V → E}

theorem uncolourable_of_isKS (hx : IsKS x) : Uncolourable (orthGraph x) (allBases (orthGraph x)) := by
  classical
  intro c ic
  by_contra! hn
  exact (isKS_iff_not_colourable hx.isRays).1 hx ⟨c, ic, fun t ht => hn t ht⟩

/-- **Section 1 for rays: six edge-disjoint paths.**  `x` finitely many different real rays, `T` a list of bases (not necessarily all) such that no
selection exists.  There is a proper labelling with four labels: the octants, up to sign, of any generic frame `f`.  For EVERY proper labelling
with four labels there is a path for each of the six pairs of labels; and for all such choices the paths have no common edge, next bases are
disjoint with the contact as the only right angle, no pair of bases is a contact of two paths, and `2 Σ k ≤ 3 |X|`. -/
theorem six_paths [Fintype V] (hx : IsRays x) {T : Set (Finset V)} (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hu : Uncolourable (orthGraph x) T) :
    (∃ f : Fin 3 → E, IsAxes f ∧ ∃ l : (orthGraph x).Coloring (Fin 4), ∀ v, l v = octant f (x v)) ∧ Fintype.card (Pairs 4) = 6 ∧
    ∀ l : (orthGraph x).Coloring (Fin 4),
      (∀ p : Pairs 4, ∃ k a b F, IsPath (orthGraph x) T (cls l p.1.1) (cls l p.1.2) k a b F) ∧
      ∀ (k : Pairs 4 → ℕ) (a b : Pairs 4 → ℕ → V) (F : Pairs 4 → ℕ → Finset V),
        (∀ p, IsPath (orthGraph x) T (cls l p.1.1) (cls l p.1.2) (k p) (a p) (b p) (F p)) →
        (∀ p, pathEdges (k p) (a p) (b p) ⊆ (orthGraph x).edgeSet) ∧
        (∀ p q, p ≠ q → Disjoint (pathEdges (k p) (a p) (b p)) (pathEdges (k q) (a q) (b q))) ∧
        (∀ p, ∀ i < k p, Disjoint (F p i) (F p (i + 1)) ∧ ∀ u ∈ F p i, ∀ w ∈ F p (i + 1), (orthGraph x).Adj u w → u = a p i ∧ w = b p i) ∧
        (∀ p q, p ≠ q → Disjoint (pathJumps (k p) (F p)) (pathJumps (k q) (F q))) ∧ 2 * ∑ p, k p ≤ 3 * Fintype.card V := by
  have cl : Cliques (orthGraph x) T := fun t ht => (hT t ht).isClique
  have hG := noSquare hx
  have h3 : ∀ t ∈ T, 3 ≤ t.card := fun t ht => (hT t ht).card_eq.ge
  obtain ⟨f, hf, h⟩ := exists_octants (x := x) hx.ne_zero
  refine ⟨⟨f, hf, SimpleGraph.Coloring.mk (fun v => octant f (x v)) fun {v w} o => h v w o, fun v => rfl⟩, by decide, fun l => ?_⟩
  obtain ⟨h1, h2⟩ := paths_of_labels cl hu (fun t ht => by have := h3 t ht; omega) l
  refine ⟨h1, fun k a b F H => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h2 k a b F H
  exact ⟨e1, e2, fun p i hi => next_disjoint hG cl h3 (cls_independent l _) (cls_independent l _) (H p) hi,
    fun p q ne => jumps_disjoint hG cl h3 (pairs_ne ne) (H p) (H q), e3⟩

/-- **A proper labelling with four labels exists for every set of rays, also an infinite one** (the text: finite sets). -/
theorem four_labels (hx : IsRays x) : Nonempty ((orthGraph x).Coloring (Fin 4)) := exists_labelling hx.ne_zero

/-- **If just one base `t` misses the label `i`**, each of its three rays makes a right angle with a ray of label `i` in a base disjoint from `t`. -/
theorem each_slot (hx : IsRays x) {T : Set (Finset V)} (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hu : Uncolourable (orthGraph x) T)
    (l : (orthGraph x).Coloring (Fin 4)) {i : Fin 4} {t : Finset V} (ht : ∀ u ∈ t, l u ≠ i) (one : ∀ t' ∈ T, (∀ u ∈ t', l u ≠ i) → t' = t) :
    ∀ u ∈ t, ∃ w, l w = i ∧ (orthGraph x).Adj u w ∧ ∃ t' ∈ T, w ∈ t' ∧ Disjoint t t' := fun _ hut =>
  slot_contacts (noSquare hx) hu (fun t ht => (hT t ht).isClique) (fun t ht => by have := (hT t ht).card_eq; omega)
    (fun t ht => (hT t ht).card_eq.ge) ht one hut

open Classical in
theorem exists_without [Fintype V] {v : V} (h : Needed (orthGraph x) v) :
    ∃ c, Independent (orthGraph x) c ∧ ∀ t, (orthGraph x).IsNClique 3 t → v ∉ t → ∃ u ∈ t, u ∈ c := by
  obtain ⟨c, -, h1, h2⟩ := h
  exact ⟨c, h1, fun t ht hv => h2 t (SimpleGraph.mem_cliqueFinset_iff.2 ht) hv⟩

/-- **Ray-critical systems: `D ≤ r(v)` at every ray.**  `T` is the list of all bases.  If every selection misses at least `D` bases, then `D` is at most the number of
bases through any ray.  With a ray in one base only, `D = 1` is the largest number. -/
theorem critical_degree [Fintype V] [DecidableEq V] (hx : OneCut.RayCritical x) {T : Finset (Finset V)}
    (mT : ∀ t, t ∈ T ↔ (orthGraph x).IsNClique 3 t) :
    (∀ D, (∀ c, Independent (orthGraph x) c → met T c + D ≤ T.card) → ∀ v, D ≤ (T.filter fun t => v ∈ t).card) ∧
      ∀ v, (T.filter fun t => v ∈ t).card = 1 → ∀ D, (∀ c, Independent (orthGraph x) c → met T c + D ≤ T.card) ↔ D ≤ 1 := by
  have key : ∀ D, (∀ c, Independent (orthGraph x) c → met T c + D ≤ T.card) → ∀ v, D ≤ (T.filter fun t => v ∈ t).card := by
    intro D hD v
    refine le_degree (G := orthGraph x) ?_ hD
    obtain ⟨c, h1, h2⟩ := exists_without (hx.needed v)
    exact ⟨c, h1, fun t ht hv => h2 t ((mT t).1 ht) hv⟩
  have hu : Uncolourable (orthGraph x) (T : Set (Finset V)) := fun c ic => by
    obtain ⟨t, ht, h⟩ := uncolourable_of_isKS hx.ks c ic
    exact ⟨t, Finset.mem_coe.2 ((mT t).2 ht), h⟩
  refine ⟨key, fun v hv D => ⟨fun h => hv ▸ key D h v, fun h c ic => ?_⟩⟩
  have := one_le hu c ic
  omega

/-- **Section 3 for rays.**  `x` a Kochen-Specker system and `l` a proper labelling with three labels of all rays but `v`: at least three bases contain
`v`; at least three bases without `v` contain a ray at a right angle to `v`; and with `z` shared mates of `v` there are at least `6 - min 3 (z / 2)`
different odd cycles through `v`, six if no odd simple ring through `v` consists of bases alone.  (The cycles themselves: `two_cycles`, `overlap`.) -/
theorem section_three [Finite V] (hx : IsKS x) {v : V} {l : V → Fin 3} (hl : ProperOff (orthGraph x) v l) :
    (∃ t : Fin 3 → Finset V, Function.Injective t ∧ ∀ p, t p ∈ allBases (orthGraph x) ∧ v ∈ t p ∧ ∀ w ∈ t p, w ≠ v → l w ≠ p) ∧
    (∃ t : Fin 3 → Finset V, Function.Injective t ∧ ∀ p, t p ∈ basesOff (orthGraph x) v ∧ ∃ w ∈ t p, (orthGraph x).Adj v w ∧ l w = p) ∧
    6 - min 3 ((sharedMates (orthGraph x) v).ncard / 2) ≤ (oddCycles (orthGraph x) v).ncard ∧
    ((¬∃ n c, IsSimpleRing (orthGraph x) n c ∧ Odd n ∧ c 0 = v ∧ ∀ m < n, ∃ t ∈ allBases (orthGraph x), c m ∈ t ∧ c (m + 1) ∈ t) →
      6 ≤ (oddCycles (orthGraph x) v).ncard) := by
  have hG := noSquare hx.isRays
  have hu := uncolourable_of_isKS hx
  exact ⟨three_at_v hu hl, three_off_v hG hu hl, count_cycles hG hu hl⟩

/-- **The return on any simple incidence ring through `v`** (any graph; `lab` any admissible labels of the slots, with free choice for `v` in frames of
two rays).  The turns `turnAt (labelMaps ..)` about one ray fit together, and the return along the ring moves all three axes if and only if the
two frames at `v` give `v` different labels; otherwise it is the identity. -/
theorem return_iff {G : SimpleGraph V} {v : V} {l : V → Fin 3} {L : Slots G} {lab : Frame G → Equiv.Perm (Fin 3)} (hL : FrameLabels L v l lab) :
    (∀ u F F' F'', turnAt (labelMaps L lab) u F' F'' * turnAt (labelMaps L lab) u F F' = turnAt (labelMaps L lab) u F F'') ∧
    ∀ n c, IsSimpleRing G n c → c 0 = v → (∃ F, IsFrameRing (G := G) n F c) ∧ ∀ F, IsFrameRing (G := G) n F c →
      let r := around (fun k => turnAt (labelMaps L lab) (c k) (F k) (F (k + 1))) n
      (MovesAll r ↔ lab (F 1) (L.place (F 1) v) ≠ lab (F 0) (L.place (F 0) v)) ∧
        (lab (F 1) (L.place (F 1) v) = lab (F 0) (L.place (F 0) v) → r = 1) := by
  refine ⟨fun u F F' F'' => turnAt_trans _ u F F' F'', fun n c h c0 => ⟨?_, fun F hF => ?_⟩⟩
  · obtain ⟨F, hF, -⟩ := h.frames; exact ⟨F, hF⟩
  · exact moves_iff hL (by have := h.1.three; omega) hF c0

/-- **Section 4: one coherent system of turns for all rings P.**  For every choice of axes `L` for the frames there are maps `m` (one bijection for each
ray in a frame, so all turns about one ray fit together) such that for every pair of labels and every solution of the path problem P the frames
of the ring, with the turns from `m`, move all three axes round; the total is more than 180 degrees and every turn is less than 90. -/
theorem simultaneous (hx : IsKS x) {v : V} {l : V → Fin 3} (hl : ProperOff (orthGraph x) v l) (L : Axes x) :
    ∃ m : V → Frame (orthGraph x) → Equiv.Perm (Fin 3), IsIncidence L.toSlots m ∧
      ∀ i j, i ≠ j → (∃ k a b F, PathP (orthGraph x) v l i j k a b F) ∧ ∀ k a b F, PathP (orthGraph x) v l i j k a b F →
        ∃ F', IsFrameRing (2 * k + 1) F' (cycP v k a b) ∧ (F' 1).1 = F 0 ∧ (F' 0).1 = F k ∧
          let β := fun q => turnAt m (cycP v k a b q) (F' q) (F' (q + 1))
          IsRing L.toSlots (2 * k + 1) F' (cycP v k a b) β ∧ Real.pi < L.total (2 * k + 1) F' β ∧
            ∀ q < 2 * k + 1, L.turn (F' q) (F' (q + 1)) (β q) < Real.pi / 2 := by
  obtain ⟨lab, hL⟩ := exists_frameLabels hl L.toSlots
  exact ⟨labelMaps L.toSlots lab, labelMaps_incidence _ _, fun i j hij => ⟨exists_P (uncolourable_of_isKS hx) hl hij,
    fun k a b F H => transport hx.isRays hl L hL hij H⟩⟩

end SixPaths
