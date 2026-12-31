import FlexibleEighteen.Statement

/-! # Section 1: no proper three-colouring, and one after leaving out any edge (search and tables checked by the kernel) -/

open RigidFifteen (listGraph not_colorable)

namespace FlexibleEighteen

/-- Colours of the graph without the edge number `k` of the list: row `k` of the table. -/
theorem edge_deleted {n : ℕ} {L : List (ℕ × ℕ)} (c : List (List ℕ))
    (h : (List.range L.length).all (fun k => L.all fun e => e == L.getD k (0, 0) || (c.getD k []).getD e.1 0 % 3 != (c.getD k []).getD e.2 0 % 3) = true) (a b : Fin n)
    (hab : (listGraph n L).Adj a b) : ((listGraph n L).deleteEdges {s(a, b)}).Colorable 3 := by
  obtain ⟨k, hk, ek⟩ : ∃ k, k < L.length ∧ (L.getD k (0, 0) = (a.val, b.val) ∨ L.getD k (0, 0) = (b.val, a.val)) := by
    rcases hab.2 with m | m
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
      exact ⟨k, hk, Or.inl (by rw [List.getD_eq_getElem _ _ hk, e])⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem m
      exact ⟨k, hk, Or.inr (by rw [List.getD_eq_getElem _ _ hk, e])⟩
  have key : ∀ i j : Fin n, (i.val, j.val) ∈ L → s(i, j) ≠ s(a, b) → (c.getD k []).getD i 0 % 3 ≠ (c.getD k []).getD j 0 % 3 := fun i j hL ne => by
    have := List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk)) _ hL
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
    rcases this with q | q
    · exfalso; apply ne
      rcases ek with e | e
      · rw [e] at q; obtain ⟨q1, q2⟩ := Prod.mk.inj q
        rw [Fin.ext q1, Fin.ext q2]
      · rw [e] at q; obtain ⟨q1, q2⟩ := Prod.mk.inj q
        rw [Fin.ext q1, Fin.ext q2]; exact Sym2.eq_swap
    · exact q
  refine ⟨SimpleGraph.Coloring.mk (fun w => ⟨(c.getD k []).getD w.1 0 % 3, Nat.mod_lt _ (by norm_num)⟩) fun {u w} huw e => ?_⟩
  rw [SimpleGraph.deleteEdges_adj] at huw
  obtain ⟨adj, ne⟩ := huw
  have ne : s(u, w) ≠ s(a, b) := fun q => ne (by rw [q]; rfl)
  have e := Fin.val_eq_of_eq e
  rcases adj.2 with m | m
  exacts [key u w m ne e, key w u m (fun q => ne (Sym2.eq_swap.trans q)) e.symm]

def col18 : List (List ℕ) :=
  [[0, 1, 0, 0, 1, 2, 2, 1, 0, 0, 2, 1, 2, 0, 1, 2, 1, 2],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 2, 1, 2, 0, 1, 2, 1, 2],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 2, 2, 1, 0, 1, 2, 1],
    [0, 0, 1, 2, 1, 0, 2, 1, 0, 2, 0, 1, 1, 0, 2, 2, 1, 2],
    [0, 1, 1, 0, 1, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 1, 2],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 0, 1, 2, 0, 1, 2, 1, 2],
    [0, 1, 0, 0, 0, 1, 2, 2, 0, 1, 2, 2, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 2, 2, 0, 1, 1, 2, 1],
    [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 0, 1, 2, 2, 0, 2],
    [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 1, 0, 2, 2, 1, 2],
    [0, 1, 0, 0, 2, 1, 0, 2, 0, 1, 2, 2, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 2, 1, 2, 2, 0, 1, 2, 2, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 2],
    [0, 1, 0, 2, 1, 0, 2, 1, 0, 2, 1, 1, 2, 0, 2, 2, 1, 2],
    [0, 1, 0, 0, 2, 2, 1, 2, 0, 1, 2, 2, 2, 0, 1, 1, 2, 1],
    [0, 1, 0, 0, 2, 1, 1, 2, 0, 1, 2, 2, 2, 0, 1, 1, 2, 1],
    [0, 1, 0, 0, 2, 1, 1, 2, 0, 1, 2, 2, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 2, 2, 0, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 0, 1],
    [0, 1, 0, 1, 1, 2, 2, 1, 0, 2, 1, 1, 2, 1, 0, 2, 0, 2],
    [0, 1, 0, 0, 2, 0, 1, 2, 0, 1, 2, 2, 2, 0, 1, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 1, 0, 2, 0, 2],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 1, 0, 2, 1, 2],
    [0, 1, 0, 0, 1, 2, 2, 1, 2, 2, 1, 0, 2, 1, 0, 0, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 1, 2, 2, 1, 0, 2, 1, 0, 2, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 2, 2],
    [0, 1, 0, 0, 1, 2, 2, 0, 2, 2, 1, 0, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 1, 2, 2, 1, 0, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 0, 2, 1, 0, 1, 2, 1],
    [0, 1, 0, 0, 1, 2, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 2, 0],
    [0, 1, 0, 0, 1, 2, 2, 1, 0, 2, 1, 1, 2, 0, 0, 2, 1, 2],
    [0, 1, 0, 0, 1, 2, 2, 2, 2, 2, 1, 0, 2, 1, 0, 1, 2, 1]]

/-- **No proper three-colouring** (the search follows the order of the text: 0, 4, 9, 1, 12, 13, 14, …). -/
theorem not_colorable18 : ¬graph18.Colorable 3 :=
  not_colorable (M := [(0,1), (0,2), (1,2), (0,3), (0,4), (3,4), (4,5), (4,6), (5,6), (2,7), (6,7), (1,8), (5,8), (3,9), (7,9), (8,9), (1,10), (6,10), (3,11), (10,11), (5,12), (11,12),
    (0,13), (12,13), (0,14), (13,14), (2,15), (12,16), (15,16), (14,17), (15,17), (16,17)]) [0, 4, 9, 1, 12, 13, 14, 10, 6, 2, 5, 3, 16, 15, 7, 11, 17, 8] (by decide +kernel) (by decide +kernel)

/-- **Every edge is essential.** -/
theorem edgeCritical18 : EdgeCritical graph18 := ⟨not_colorable18, edge_deleted col18 (by decide +kernel)⟩

/-- A graph in which every edge is essential and every vertex has a neighbour is inclusion-minimal. -/
theorem EdgeCritical.critical {V : Type} {G : SimpleGraph V} (h : EdgeCritical G) (hd : ∀ v, ∃ w, G.Adj v w) : RigidFifteen.Critical G := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨w, hw⟩ := hd v
  refine (h.2 v w hw).of_hom ⟨fun u => u.1, fun {a b} hab => ?_⟩
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hab, fun q => ?_⟩
  rcases Sym2.eq_iff.1 (show s(a.1, b.1) = s(v, w) from q) with ⟨q1, _⟩ | ⟨_, q2⟩
  exacts [a.2 q1, b.2 q2]

/-- **Inclusion-minimal**: every proper part of the eighteen has a proper three-colouring. -/
theorem critical18 : RigidFifteen.Critical graph18 := edgeCritical18.critical (by decide +kernel)

/-- 32 edges; five triangles; least degree three. -/
theorem card_edges18 : graph18.edgeFinset.card = 32 := by decide +kernel

end FlexibleEighteen
