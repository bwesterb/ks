import TwoCycles.Rings

/-!
# Two cycles for one common system of matchings: main theorems (math-model 060l)

`G` is any finite graph (no coordinates), its triangles are the bases, its other edges the extra pairs.  `¬Colourable G`: no independent set of points
meets every triangle.  `O : Orientation G` directs every edge so that every triangle is a directed triangle; `gain O.arrow c` counts the steps of `c`
forward minus backward modulo 3.  `L : Slots G` with `Fits O L` numbers the slots of every frame in the prescribed cyclic order; such numberings exist
(`exists_slots`).  There is no hypothesis on connectivity, criticality or size, and an edge may lie in several triangles.
-/

open SimpleGraph FrameRings

namespace TwoCycles

/-! ### Section 2: the three-choice lemma -/

/-- **The three-choice lemma.**  A finite multigraph with gains in the field of three elements; every edge `e` forbids one pair of values `(a e, b e)`
at its ends, and this pair violates `value (t e) - value (s e) = g e`.  If there are no two edge-disjoint unbalanced cycles, all values can be chosen,
even after one more arbitrary forbidden pair `(a', b')` at `(p, r)`.  With `p = r` and `a' = b'` this is one more forbidden value. -/
theorem three_choice {V E : Type*} [Finite V] [Finite E] (s t : E → V) (g a b : E → ZMod 3) (hab : ∀ e, b e - a e ≠ g e)
    (h2 : ¬∃ l l', IsUnbalancedCycle s t g l ∧ IsUnbalancedCycle s t g l' ∧ ∀ e ∈ l.map Prod.snd, e ∉ l'.map Prod.snd)
    (p r : V) (a' b' : ZMod 3) : ∃ h : V → ZMod 3, (∀ e, ¬(h (s e) = a e ∧ h (t e) = b e)) ∧ ¬(h p = a' ∧ h r = b') := by
  have := Fintype.ofFinite E
  obtain ⟨h, -, h3, h4⟩ := choice hab (X := Unit) (p := fun _ => p) (r := fun _ => r) (a' := fun _ => a') (b' := fun _ => b') (m := 2)
    (by rw [ZMod.card]; norm_num) (by rw [ZMod.card]; norm_num) Finset.univ ∅ ⟨0, fun _ _ _ h => h.elim⟩ (by
      rintro ⟨S, -, h3, h4⟩
      simp only [Set.empty_union] at h4
      obtain ⟨l, hl, e1⟩ := not_balanced_iff.1 (h4 0)
      obtain ⟨l', hl', e2⟩ := not_balanced_iff.1 (h4 1)
      exact h2 ⟨l, l', hl, hl', fun e he he' => Set.disjoint_left.1 (h3 (show (0 : Fin 2) ≠ 1 by decide)) (e1 e he) (e2 e he')⟩)
  exact ⟨h, fun e => h3 e (Finset.mem_univ _), h4 ()⟩

/-! ### Section 1 -/

variable {V : Type} {G : SimpleGraph V}

/-- For every cyclic orientation there are slots in its cyclic order. -/
theorem exists_slots (O : Orientation G) : ∃ L : Slots G, Fits O L := by
  classical
  have hne : ∀ F : FrameRings.Frame G, ∃ v, v ∈ F := fun F => by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by have := F.two_le; omega : 0 < F.1.card); exact ⟨a, ha⟩
  choose f hf using hne
  let pl : FrameRings.Frame G → V → ZMod 3 := fun F v => if v = f F then 0 else O.arrow (f F) v
  have key : ∀ F : FrameRings.Frame G, ∀ v ∈ F, ∀ w ∈ F, v ≠ w → pl F w - pl F v = O.arrow v w := by
    intro F v hv w hw hvw
    by_cases h1 : v = f F
    · have h2 : w ≠ f F := fun h => hvw (h1.trans h.symm)
      simp [pl, h1, h2]
    · have a1 := F.adj (hf F) hv (Ne.symm h1)
      by_cases h2 : w = f F
      · simp only [pl, h1, h2, ite_true, ite_false, zero_sub]; exact (O.anti _ _ a1).symm
      · have a2 := F.adj hv hw hvw
        have a3 := F.adj hw (hf F) h2
        have e1 := O.cyclic _ _ _ a1 a2 a3
        have e2 := O.cyclic _ _ _ a2 a3 a1
        simp only [pl, h1, h2, ite_false]
        rw [O.anti _ _ a3, ← e2, e1]
        generalize O.arrow v w = c
        revert c; decide
  refine ⟨⟨pl, fun F v hv w hw e => ?_⟩, key⟩
  by_contra hvw
  refine arrow_ne O (F.adj hv hw hvw) ?_
  rw [← key F v hv w hw hvw, sub_eq_zero]; exact e.symm

/-- **Unbalanced rings and cycling the axes.**  The transport around a simple cycle of rays and frames moves all three axes exactly if the gain is not 0;
a simple cycle with nonzero gain is a coherent ring. -/
theorem coherent_ring_of_cycle {L : Slots G} {a : V ⊕ FrameRings.Frame G} {c : (rayFrameGraph G).Walk a a} (hc : c.IsCycle)
    (hg : gain (slotGain L) c ≠ 0) : ∃ n F v, IsCoherentRing L n F v :=
  let ⟨n, F, v, h, _⟩ := ring_of_gain hc hg
  ⟨n, F, v, h⟩

/-! ### Section 3, part 1 -/

/-- **Part 1, with an extra pair deleted.**  The two cycles can be chosen away from any one extra pair. -/
theorem two_cycles_avoiding [Finite V] (O : Orientation G) (hG : ¬Colourable G) (Z : Finset (ExtraEdge G)) (hZ : Z.card ≤ 1) :
    ∃ (a b : V) (p : G.Walk a a) (q : G.Walk b b), p.IsCycle ∧ q.IsCycle ∧ gain O.arrow p ≠ 0 ∧ gain O.arrow q ≠ 0 ∧ (∀ e ∈ p.edges, e ∉ q.edges) ∧
      ∀ e ∈ Z, e.1 ∉ p.edges ∧ e.1 ∉ q.edges := by
  obtain ⟨S, h1, h2, h3⟩ := packs_extra O hG Z (m := 2) (by norm_num) (by omega)
  obtain ⟨a, p, p1, p2, p3⟩ := exists_reduced O (h3 0)
  obtain ⟨b, q, q1, q2, q3⟩ := second_cycle O (h2 (show (0 : Fin 2) ≠ 1 by decide)) (h3 1) p3
  have hZ' : ∀ i, ∀ e ∈ Z, ∀ {a : V} (r : (partGraph (S i)).Walk a a), e.1 ∉ r.edges := by
    intro i e he a r hr
    obtain ⟨v, w, e1, e2⟩ := e.2
    rw [e1] at hr
    rcases r.adj_of_mem_edges hr with h | ⟨e', h4, h5⟩
    · exact e2.2 h.2
    · exact h1 i h4 (by rwa [show e' = e from Subtype.ext (h5.trans e1.symm)])
  refine ⟨a, b, p.mapLe (partGraph_le _), q.mapLe (partGraph_le _), (Walk.isCycle_mapLe _).2 p1, (Walk.isCycle_mapLe _).2 q1, by rwa [gain_mapLe],
    by rwa [gain_mapLe], fun e he he' => ?_, fun e he => ?_⟩
  · rw [Walk.edges_mapLe_eq_edges] at he he'; exact q3 e he' he
  · rw [Walk.edges_mapLe_eq_edges, Walk.edges_mapLe_eq_edges]; exact ⟨hZ' 0 e he p, hZ' 1 e he q⟩

/-- **Theorem, part 1.**  For every cyclic orientation of an uncolourable finite graph there are two edge-disjoint simple cycles with nonzero gain. -/
theorem two_edge_disjoint_cycles [Finite V] (O : Orientation G) (hG : ¬Colourable G) :
    ∃ (a b : V) (p : G.Walk a a) (q : G.Walk b b), p.IsCycle ∧ q.IsCycle ∧ gain O.arrow p ≠ 0 ∧ gain O.arrow q ≠ 0 ∧ ∀ e ∈ p.edges, e ∉ q.edges := by
  obtain ⟨a, b, p, q, h1, h2, h3, h4, h5, -⟩ := two_cycles_avoiding O hG ∅ (by simp)
  exact ⟨a, b, p, q, h1, h2, h3, h4, h5⟩

/-- **No two extra pairs meet all unbalanced cycles.** -/
theorem cycle_avoiding_two [Finite V] (O : Orientation G) (hG : ¬Colourable G) (Z : Finset (ExtraEdge G)) (hZ : Z.card ≤ 2) :
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ gain O.arrow p ≠ 0 ∧ ∀ e ∈ Z, e.1 ∉ p.edges := by
  obtain ⟨S, h1, -, h3⟩ := packs_extra O hG Z (m := 1) (by norm_num) (by omega)
  obtain ⟨a, p, p1, p2, -⟩ := exists_reduced O (h3 0)
  refine ⟨a, p.mapLe (partGraph_le _), (Walk.isCycle_mapLe _).2 p1, by rwa [gain_mapLe], fun e he hr => ?_⟩
  rw [Walk.edges_mapLe_eq_edges] at hr
  obtain ⟨v, w, e1, e2⟩ := e.2
  rw [e1] at hr
  rcases p.adj_of_mem_edges hr with h | ⟨e', h4, h5⟩
  · exact e2.2 h.2
  · exact h1 0 h4 (by rwa [show e' = e from Subtype.ext (h5.trans e1.symm)])

/-! ### Section 3, part 2 -/

variable {O : Orientation G} {L : Slots G}

/-- All cycles made of basis edges are balanced: then there are potentials for them. -/
theorem balanced_base (hb : ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0) : Balanced (baseEqs O) := by
  by_contra hc
  obtain ⟨a, p, h1, h2⟩ := (not_balanced_graph_iff (H := baseGraph G) (γ := O.arrow) fun a b h => O.anti a b h.1).1 fun ⟨h, hh⟩ =>
    hc ⟨h, fun u v g hg => (hh u v hg.1).trans hg.2.symm⟩
  exact h2 (hb a p h1)

/-- A ring that uses only bases and extra pairs of `S`. -/
theorem exists_ring (hL : Fits O L) {S : Set (ExtraEdge G)} (h : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) S)) :
    ∃ n F v, IsCoherentRing L n F v ∧ ∀ k < n, Allowed S (F k) := by
  obtain ⟨a, c, c1, c2, c3⟩ := exists_frame_cycle hL h
  obtain ⟨n, F, v, r1, r2⟩ := ring_of_gain c1 c2
  exact ⟨n, F, v, r1, fun k hk => c3 (v k) (F k) ((r2 _ _).2 ⟨k, hk, Or.inl rfl⟩)⟩

/-- If the bases alone are balanced, every coherent ring has an extra frame. -/
theorem exists_extra_frame (hL : Fits O L) (hD : Balanced (baseEqs O)) {n : ℕ} {F : ℕ → FrameRings.Frame G} {v : ℕ → V} (h : IsCoherentRing L n F v) :
    ∃ k < n, ¬Frame.IsBase (F k) := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ := potential_frames hL (S := ∅) (hD.imp fun h hh => sat_union.2 ⟨hh, by rw [sat_eqs]; exact fun e he => he.elim⟩)
  have hb : ∀ j ≤ n, Frame.IsBase (F j) := fun j hj => by
    rcases hj.lt_or_eq with h1 | rfl
    · exact hc j h1
    · rw [h.ring.closed]; exact hc 0 (by have := h.ring.two_le; omega)
  have key : ∀ j < n, ∀ F' : FrameRings.Frame G, Frame.IsBase F' → v j ∈ F' → k (.inl (v j)) - k (.inr F') = slotGain L (.inr F') (.inl (v j)) := by
    intro j hj F' hF hv
    refine hk _ _ ⟨hv, ?_⟩
    rintro F'' (e | e) <;> simp at e; rw [← e]; exact Or.inl hF
  refine (movesAll_shift F v n).1 h.ring.moves ?_
  have e : ∀ m ≤ n, ∑ j ∈ Finset.range m, (slotGain L (.inr (F (j + 1))) (.inl (v j)) - slotGain L (.inr (F j)) (.inl (v j))) =
      k (.inr (F 0)) - k (.inr (F m)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), ← key m hm _ (hb _ hm) (h.ring.pivot m hm).2, ← key m hm _ (hb _ (by omega)) (h.ring.pivot m hm).1]
      ring
  have := e n le_rfl
  rw [h.ring.closed, sub_self] at this
  exact this

/-- **Theorem, part 2.**  For every cyclic orientation of an uncolourable finite graph, and slots in its order, there are two coherent rings: simple rings
of frames with different pivots within each ring, all matchings keep the cyclic order, all three axes are moved.  No extra frame occurs in both, and
the rings are different: the first passes between a ray and a frame where the second does not. -/
theorem two_rings [Finite V] (hG : ¬Colourable G) (hL : Fits O L) : ∃ n F v n' F' v', IsCoherentRing L n F v ∧ IsCoherentRing L n' F' v' ∧
    ShareOnlyBases n F n' F' ∧ ¬incidences n F v ⊆ incidences n' F' v' := by
  by_cases hD : Balanced (baseEqs O)
  · obtain ⟨S, h1, h2, h3⟩ := packs_extra O hG ∅ (m := 2) (by norm_num) (by simp)
    obtain ⟨n, F, v, r1, r2⟩ := exists_ring hL (h3 0)
    obtain ⟨n', F', v', r1', r2'⟩ := exists_ring hL (h3 1)
    have hs : ShareOnlyBases n F n' F' := fun k hk l hl e =>
      allowed_disjoint (h2 (show (0 : Fin 2) ≠ 1 by decide)) (r2 k hk) (by rw [e]; exact r2' l hl)
    refine ⟨n, F, v, n', F', v', r1, r1', hs, fun hsub => ?_⟩
    obtain ⟨k, hk, hb⟩ := exists_extra_frame hL hD r1
    obtain ⟨l, hl, e⟩ := hsub ⟨k, hk, Or.inl rfl⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨-, e⟩ | ⟨-, e⟩
    · exact hb (hs k hk l hl e)
    · by_cases hl' : l + 1 < n'
      · exact hb (hs k hk _ hl' e)
      · rw [show l + 1 = n' by omega, r1'.ring.closed] at e
        exact hb (hs k hk 0 (by omega) e)
  · obtain ⟨a, c, c1, c2, c3⟩ := exists_frame_cycle hL (S := ∅) fun hb => hD (hb.imp fun h hh => hh.mono Set.subset_union_left)
    obtain ⟨n, F, v, r1, r2⟩ := ring_of_gain c1 c2
    have hn := r1.ring.two_le
    obtain ⟨a', c', c1', c2', c3'⟩ := avoid_incidence hG L (v 0) (F 0)
    obtain ⟨n', F', v', r1', r2'⟩ := ring_of_gain c1' c2'
    refine ⟨n, F, v, n', F', v', r1, r1', fun k hk _ _ _ => ?_, fun hsub => c3' ((r2' _ _).2 (hsub ⟨0, by omega, Or.inl rfl⟩))⟩
    rcases c3 (v k) (F k) ((r2 _ _).2 ⟨k, hk, Or.inl rfl⟩) with h | ⟨e, he, -⟩
    · exact h
    · exact he.elim

/-- **The second ring can avoid any prescribed incidence** (any uncolourable graph, finite or not, any slots, no orientation). -/
theorem ring_avoiding_incidence (hG : ¬Colourable G) (L : Slots G) (v₀ : V) (F₀ : FrameRings.Frame G) :
    ∃ n F v, IsCoherentRing L n F v ∧ (v₀, F₀) ∉ incidences n F v := by
  obtain ⟨a, c, c1, c2, c3⟩ := avoid_incidence hG L v₀ F₀
  obtain ⟨n, F, v, r1, r2⟩ := ring_of_gain c1 c2
  exact ⟨n, F, v, r1, fun h => c3 ((r2 _ _).2 h)⟩

/-- **Part 2 with an extra pair deleted**, if all cycles made of basis edges are balanced: the two rings can be chosen without a prescribed extra pair
`{v₀, w₀}` as a frame. -/
theorem two_rings_avoiding [Finite V] (hG : ¬Colourable G) (hL : Fits O L)
    (hb : ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0) {v₀ w₀ : V} (hx : ExtraPair G v₀ w₀) :
    ∃ (n : Fin 2 → ℕ) (F : Fin 2 → ℕ → FrameRings.Frame G) (v : Fin 2 → ℕ → V), (∀ i, IsCoherentRing L (n i) (F i) (v i)) ∧
      (∀ i, ∃ k < n i, ¬Frame.IsBase (F i k)) ∧ ShareOnlyBases (n 0) (F 0) (n 1) (F 1) ∧ ∀ i, ∀ k < n i, ¬(v₀ ∈ F i k ∧ w₀ ∈ F i k ∧ ¬Frame.IsBase (F i k)) := by
  let e₀ : ExtraEdge G := ⟨s(v₀, w₀), v₀, w₀, rfl, hx⟩
  obtain ⟨S, s1, s2, s3⟩ := packs_extra O hG {e₀} (m := 2) (by norm_num) (by simp)
  choose n F v r1 r2 using fun i => exists_ring hL (s3 i)
  refine ⟨n, F, v, r1, fun i => exists_extra_frame hL (balanced_base hb) (r1 i),
    fun k hk l hl e => allowed_disjoint (s2 (show (0 : Fin 2) ≠ 1 by decide)) (r2 0 k hk) (by rw [e]; exact r2 1 l hl), fun i k hk => ?_⟩
  rintro ⟨h1, h2, h3⟩
  have hn : Disjoint {e₀} (S i) := Set.disjoint_singleton_left.2 fun h => by simpa using s1 i h
  refine h3 (allowed_disjoint hn (Or.inr ⟨e₀, rfl, fun u hu => ?_⟩) (r2 i k hk))
  rcases Sym2.mem_iff.1 hu with rfl | rfl <;> assumption

/-! ### Section 3, part 3 -/

/-- **Theorem, part 3.**  If all cycles made of basis edges are balanced and some simple cycle with nonzero gain has just one extra pair `{v₀, w₀}`, then
there are three coherent rings, each with an extra frame, no two with a common extra frame.  The first has `{v₀, w₀}` as its only extra frame. -/
theorem three_rings [Finite V] (hG : ¬Colourable G) (hL : Fits O L)
    (hb : ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0) {v₀ w₀ : V} (hx : ExtraPair G v₀ w₀)
    (h1 : ∃ (a : V) (c : G.Walk a a), c.IsCycle ∧ gain O.arrow c ≠ 0 ∧ ∀ v w, s(v, w) ∈ c.edges → ExtraPair G v w → s(v, w) = s(v₀, w₀)) :
    ∃ (n : Fin 3 → ℕ) (F : Fin 3 → ℕ → FrameRings.Frame G) (v : Fin 3 → ℕ → V), (∀ i, IsCoherentRing L (n i) (F i) (v i)) ∧
      (∀ i, ∃ k < n i, ¬Frame.IsBase (F i k)) ∧ (∀ i j, i ≠ j → ShareOnlyBases (n i) (F i) (n j) (F j)) ∧
      ∀ k < n 0, Frame.IsBase (F 0 k) ∨ v₀ ∈ F 0 k ∧ w₀ ∈ F 0 k := by
  have hD := balanced_base hb
  let e₀ : ExtraEdge G := ⟨s(v₀, w₀), v₀, w₀, rfl, hx⟩
  have h0 : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) {e₀}) := by
    rintro ⟨h, hh⟩
    rw [sat_part] at hh
    obtain ⟨a, c, -, c2, c3⟩ := h1
    refine c2 ?_
    rw [← gain_sat (h := h) c fun u v huv => hh u v ?_, sub_self]
    rcases adj_iff.1 (c.adj_of_mem_edges huv) with h4 | h4
    · exact Or.inl h4
    · exact Or.inr ⟨e₀, rfl, (c3 u v huv h4).symm⟩
  obtain ⟨S, s1, s2, s3⟩ := packs_extra O hG {e₀} (m := 2) (by norm_num) (by simp)
  let T : Fin 3 → Set (ExtraEdge G) := ![{e₀}, S 0, S 1]
  have hT : ∀ i, ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) (T i)) := by
    intro i; fin_cases i
    exacts [h0, s3 0, s3 1]
  have hn : ∀ i, Disjoint {e₀} (S i) := fun i => Set.disjoint_singleton_left.2 fun h => by simpa using s1 i h
  have hd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    exacts [hn 0, hn 1, (hn 0).symm, s2 (by decide), (hn 1).symm, s2 (by decide)]
  choose n F v r1 r2 using fun i => exists_ring hL (hT i)
  refine ⟨n, F, v, r1, fun i => exists_extra_frame hL hD (r1 i), fun i j hij k hk l hl e => allowed_disjoint (hd i j hij) (r2 i k hk) (by rw [e]; exact r2 j l hl),
    fun k hk => (r2 0 k hk).imp id ?_⟩
  rintro ⟨e, he, h⟩
  have he : e = e₀ := he
  subst he
  exact ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _)⟩

/-! ### Section 4 -/

/-- **A forest of rays and bases is balanced for every orientation.** -/
theorem balanced_of_forest (O : Orientation G) (hf : (ringGraph (∅ : Set (ExtraEdge G))).IsAcyclic) :
    ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0 := by
  intro a c _
  obtain ⟨L, hL⟩ := exists_slots O
  have hD : Balanced (baseEqs O ∪ eqs src tgt (extraGain O) ∅) := by
    by_contra hc
    obtain ⟨a, c, h1, -⟩ := exists_shortest (H := ringGraph (∅ : Set (ExtraEdge G))) (fun a b h => anti_slots L a b h.1) (not_potential_frames hL hc)
    exact hf c h1
  obtain ⟨h, hh⟩ := hD
  rw [sat_part] at hh
  rw [← gain_sat c fun u v huv => hh u v (Or.inl (c.adj_of_mem_edges huv)), sub_self]

/-- **Three different extra pairs, when the bases are connected and balanced.**  There are potentials `h`, right for all bases, such that for every
value `i` some extra pair `(v i, w i)` has the value `i` at both ends.  These three pairs are different, and each of them closes up to a coherent ring
with no other extra frame. -/
theorem three_extra_pairs (hG : ¬Colourable G) (hL : Fits O L) (hc : (baseGraph G).Preconnected)
    (hb : ∀ (a : V) (c : (baseGraph G).Walk a a), c.IsCycle → gain O.arrow c = 0) :
    ∃ (h : V → ZMod 3) (v w : ZMod 3 → V), (∀ a b, InBase G a b → h b - h a = O.arrow a b) ∧ (∀ i, ExtraPair G (v i) (w i) ∧ h (v i) = i ∧ h (w i) = i) ∧
      (∀ i j, i ≠ j → s(v i, w i) ≠ s(v j, w j)) ∧
      ∀ i, ∃ n F u, IsCoherentRing L n F u ∧ ∀ k < n, Frame.IsBase (F k) ∨ v i ∈ F k ∧ w i ∈ F k := by
  obtain ⟨h, hh⟩ := balanced_base hb
  have h1 : ∀ i : ZMod 3, ∃ e : ExtraEdge G, h (src e) = i ∧ h (tgt e) = i := by
    intro i
    by_contra hn
    push Not at hn
    refine hG (colourable_of_potential O (h := fun v => h v - i) (fun u v g hg => ?_) fun e he => ?_)
    · rw [← hh u v g hg]; ring
    · exact hn e (sub_eq_zero.1 he.1) (sub_eq_zero.1 he.2)
  choose e e1 e2 using h1
  refine ⟨h, fun i => src (e i), fun i => tgt (e i), fun a b hab => hh _ _ _ ⟨hab, rfl⟩, fun i => ⟨extra_ends _, e1 i, e2 i⟩, fun i j hij he => hij ?_, fun i => ?_⟩
  · rcases Sym2.eq_iff.1 he with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact (e1 i).symm.trans ((congrArg h h3).trans (e1 j))
    · exact (e1 i).symm.trans ((congrArg h h3).trans (e2 j))
  · have h0 : ¬Balanced (baseEqs O ∪ eqs src tgt (extraGain O) {e i}) := by
      rintro ⟨k, hk⟩
      rw [sat_union, sat_eqs] at hk
      obtain ⟨p⟩ := hc (src (e i)) (tgt (e i))
      have k1 := gain_sat (h := k) (γ := O.arrow) p fun u v huv => hk.1 _ _ _ ⟨p.adj_of_mem_edges huv, rfl⟩
      have k2 := gain_sat (h := h) (γ := O.arrow) p fun u v huv => hh _ _ _ ⟨p.adj_of_mem_edges huv, rfl⟩
      refine arrow_ne O (extra_ends (e i)).1 ?_
      have k3 := hk.2 (e i) rfl
      rw [extraGain] at k3
      rw [← k3, k1, ← k2, e1, e2, sub_self]
    obtain ⟨n, F, u, r1, r2⟩ := exists_ring hL h0
    refine ⟨n, F, u, r1, fun k hk => (r2 k hk).imp id ?_⟩
    rintro ⟨e', he, h⟩
    have he : e' = e i := he
    subst he
    exact ⟨h _ (by rw [← ends_eq]; simp), h _ (by rw [← ends_eq]; simp)⟩

end TwoCycles
