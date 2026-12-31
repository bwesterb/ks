import ExtremeEights.Statement

/-!
# What is done by hand for the outside rays (056bp35, sections 1 and 2; 056bp39, sections 2 and 3)

READ THIS.  `Test.extend`: an old colouring and a set of outside rays that pass the three tests give a colouring.  `reduce`: without a colouring, the outside rays can be reduced until each is in a base and has at
least three right angles (a ray in no base is restored at zero; a ray with two right angles only, those to its two mates, at the value that its mates need).  For any graph.
-/

open TriangleRules SevenAndThree Finset

namespace ExtremeEights

variable {V : Type*} {G : SimpleGraph V} {Q O : Finset V}

/-- **The three tests suffice.** -/
theorem Test.extend [DecidableEq V] {c I : Set V} (h : Test G Q O c I) : Colours G (Q ∪ O) (c ∪ I) := by
  classical
  have ind := h.old.2.1
  refine ⟨?_, fun T hT cl => ?_⟩
  · rintro v (hv | hv) w (hw | hw) a
    · exact ind v hv w hw a
    · exact h.zero w hw v hv a.symm
    · exact h.zero v hv w hw a
    · exact h.independent v hv w hw a
  by_contra no; push Not at no
  have nc : ∀ v ∈ T, v ∉ c := fun v hv k => no v hv (Or.inl k)
  have nI : ∀ v ∈ T, v ∉ I := fun v hv k => no v hv (Or.inr k)
  have side : ∀ v ∈ T, v ∈ Q ∨ v ∈ O := fun v hv => mem_union.1 (hT hv)
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := SimpleGraph.is3Clique_iff.1 cl
  have nc : u ∉ c ∧ v ∉ c ∧ w ∉ c := ⟨nc u (by simp), nc v (by simp), nc w (by simp)⟩
  have nI : u ∉ I ∧ v ∉ I ∧ w ∉ I := ⟨nI u (by simp), nI v (by simp), nI w (by simp)⟩
  have all : ∀ {W : Finset V}, u ∈ W → v ∈ W → w ∈ W → ({u, v, w} : Finset V) ⊆ W := fun a b c => by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨a, b, c⟩
  have one : ∀ {u v w}, u ∈ O → u ∉ I → v ∈ Q → w ∈ Q → G.Adj u v → G.Adj u w → G.Adj v w → v ∉ c → w ∉ c → False := fun hu iu hv hw a b d e f => (h.anchor _ hu iu _ hv _ hw a b d).elim e f
  have two : ∀ {u v p}, u ∈ O → v ∈ O → u ∉ I → v ∉ I → p ∈ Q → G.Adj u v → G.Adj p u → G.Adj p v → p ∉ c → False := fun hu hv iu iv hp a b d e => e (h.edge _ hu _ hv iu iv a _ hp b d)
  rcases side u (by simp) with hu | hu <;> rcases side v (by simp) with hv | hv <;> rcases side w (by simp) with hw | hw
  · obtain ⟨z, hz, k⟩ := h.old.2.2 _ (all hu hv hw) cl; exact no z hz (Or.inl k)
  · exact one hw nI.2.2 hu hv uw.symm vw.symm uv nc.1 nc.2.1
  · exact one hv nI.2.1 hu hw uv.symm vw uw nc.1 nc.2.2
  · exact two hv hw nI.2.1 nI.2.2 hu vw uv uw nc.1
  · exact one hu nI.1 hv hw uv uw vw nc.2.1 nc.2.2
  · exact two hu hw nI.1 nI.2.2 hv uw uv.symm vw nc.2.1
  · exact two hu hv nI.1 nI.2.1 hw uv uw.symm vw.symm nc.2.2
  · obtain ⟨z, hz, k⟩ := h.triangle _ (all hu hv hw) cl; exact no z hz (Or.inr k)

/-- Restoring a vertex that is in no triangle, or has at most two neighbours. -/
theorem restore_vertex [DecidableEq V] [DecidableRel G.Adj] {W : Finset V} {v : V} (hv : v ∈ W) (bad : (∃ T ⊆ W, v ∈ T ∧ G.IsNClique 3 T) → (W.filter fun w => G.Adj v w).card ≤ 2) {S : Set V} (h : Colours G (W.erase v) S) :
    ∃ S, Colours G W S := by
  -- the colouring without members outside `W`, and without `v`
  let S' : Set V := {u | u ∈ S ∧ u ∈ W ∧ u ≠ v}
  have ind : Independent G S' := fun a ha b hb => h.1 a ha.1 b hb.1
  have hit : ∀ T ⊆ W, G.IsNClique 3 T → v ∉ T → ∃ u ∈ T, u ∈ S' := fun T hT cl hv => by
    obtain ⟨u, hu, k⟩ := h.2 T (fun u hu => mem_erase.2 ⟨fun e => hv (e ▸ hu), hT hu⟩) cl
    exact ⟨u, hu, k, hT hu, fun e => hv (e ▸ hu)⟩
  by_cases good : ∀ T ⊆ W, G.IsNClique 3 T → v ∈ T → ∃ u ∈ T, u ∈ S'
  · exact ⟨S', ind, fun T hT cl => if k : v ∈ T then good T hT cl k else hit T hT cl k⟩
  push Not at good
  obtain ⟨T, hT, cl, vT, no⟩ := good
  -- the neighbours of `v` are its two mates in `T`, and both are zero
  have sub : T.erase v ⊆ W.filter fun w => G.Adj v w := fun u hu => by
    obtain ⟨ne, hu⟩ := mem_erase.1 hu
    exact mem_filter.2 ⟨hT hu, cl.isClique vT hu ne.symm⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem vT, cl.card_eq]; exact bad ⟨T, hT, vT, cl⟩)
  have free : ∀ u ∈ S', ¬G.Adj v u := fun u hu a => by
    have : u ∈ T.erase v := eq ▸ mem_filter.2 ⟨hu.2.1, a⟩
    exact no u (mem_of_mem_erase this) hu
  refine ⟨insert v S', ?_, fun T' hT' cl' => ?_⟩
  · rintro a (rfl | ha) b (rfl | hb) k
    · exact G.loopless.irrefl _ k
    · exact free b hb k
    · exact free a ha k.symm
    · exact ind a ha b hb k
  · by_cases k : v ∈ T'
    · exact ⟨v, k, Set.mem_insert _ _⟩
    · obtain ⟨u, hu, k⟩ := hit T' hT' cl' k; exact ⟨u, hu, Set.mem_insert_of_mem _ k⟩

/-- **Reduction of the outside set.** -/
theorem reduce [DecidableEq V] (Q : Finset V) (O : Finset V) (dis : Disjoint Q O) (un : ¬∃ S, Colours G (Q ∪ O) S) : ∃ O' ⊆ O, Disjoint Q O' ∧ (¬∃ S, Colours G (Q ∪ O') S) ∧ Covered G Q O' := by
  classical
  induction O using Finset.strongInduction with
  | H O ih =>
    by_cases c : Covered G Q O
    · exact ⟨O, Subset.rfl, dis, un, c⟩
    unfold Covered at c; push Not at c
    obtain ⟨v, hv, bad⟩ := c
    have vQ : v ∉ Q := fun k => disjoint_left.1 dis k hv
    have er : (Q ∪ O).erase v = Q ∪ O.erase v := by rw [erase_union_distrib, erase_eq_of_notMem vQ]
    obtain ⟨O', h1, h2⟩ := ih (O.erase v) (erase_ssubset hv) (disjoint_of_subset_right (erase_subset _ _) dis) fun ⟨S, hS⟩ => un (by
      refine restore_vertex (S := S) (mem_union_right _ hv) (fun ⟨T, t1, t2, t3⟩ => ?_) (by convert hS)
      have := bad ⟨T, by convert t1, t2, t3⟩
      refine Nat.lt_succ_iff.1 (lt_of_le_of_lt (le_of_eq ?_) this); congr!)
    exact ⟨O', h1.trans (erase_subset _ _), by convert h2⟩

/-- **The argument of both texts**: an old colouring, and the tests for each reduced outside set with at most `n` vertices, give a colouring. -/
theorem by_search [DecidableEq V] {W : Finset V} (sub : Q ⊆ W) (good : ∃ S, Colours G Q S) {n : ℕ} (hn : W.card ≤ Q.card + n)
    (test : ∀ O, Disjoint Q O → 1 ≤ O.card → O.card ≤ n → Covered G Q O → (¬∃ S, Colours G (Q ∪ O) S) → ∃ c I, Test G Q O c I) : ∃ S, Colours G W S := by
  classical
  by_contra un
  have e : Q ∪ W \ Q = W := union_sdiff_of_subset sub
  obtain ⟨O, h1, h2, h3, h4⟩ := reduce (G := G) Q (W \ Q) disjoint_sdiff (by rw [e]; exact un)
  have c := card_le_card h1
  rw [card_sdiff_of_subset sub] at c
  have ne : 1 ≤ O.card := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]; rintro rfl
    exact h3 (by rw [union_empty]; exact good)
  obtain ⟨c, I, t⟩ := test O h2 ne (by omega) h4 h3
  exact h3 ⟨_, t.extend⟩

end ExtremeEights
