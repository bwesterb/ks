import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic
import FourBlockers.Steps

/-!
# The finite part of 057m: graphs on ten vertices with at most seven edges

`canon`: every graph on ten vertices with at most seven edges, no vertex of degree four, no triangle and no ring of four is, up to the names of
the vertices, in the lists `graphs0, …, graphs7` (checked in the kernel: one edge is added at a time).
The last table of 057m: `Final.lean`.
-/

namespace FourBlockers

/-- The list of the graphs with `w` edges. -/
def graphs : ℕ → List (ℕ × List ℕ)
  | 0 => graphs0 | 1 => graphs1 | 2 => graphs2 | 3 => graphs3 | 4 => graphs4 | 5 => graphs5 | 6 => graphs6 | 7 => graphs7 | _ => []

/-- `G` is the graph `M`, up to the names of the vertices. -/
def Is (G : SimpleGraph (Fin 10)) (M : ℕ) : Prop := ∃ s : Equiv.Perm (Fin 10), ∀ i j : Fin 10, G.Adj (s i) (s j) ↔ adj M i j = true

/-- The conditions of 057m. -/
structure Good (G : SimpleGraph (Fin 10)) : Prop where
  deg : ∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d → a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d
  tri : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False
  sq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

theorem Good.mono {G H : SimpleGraph (Fin 10)} (h : G ≤ H) (g : Good H) : Good G :=
  ⟨fun v a b c d h1 h2 h3 h4 => g.deg v a b c d (h h1) (h h2) (h h3) (h h4), fun a b c h1 h2 h3 => g.tri a b c (h h1) (h h2) (h h3),
    fun a b c d n1 n2 h1 h2 h3 h4 => g.sq a b c d n1 n2 (h h1) (h h2) (h h3) (h h4)⟩

theorem mem_r10 (i : Fin 10) : (i : ℕ) ∈ r10 := by revert i; decide

theorem mem_pairs {a b : Fin 10} (h : a < b) : ((a : ℕ), (b : ℕ)) ∈ pairs := by revert a b; decide

open Classical in
theorem step {gs next : List (ℕ × List ℕ)} {cs : List (List (ℕ × ℕ))} (hc : okStep gs next cs = true) {G : SimpleGraph (Fin 10)} (g : Good G) {u v : Fin 10}
    (huv : G.Adj u v) (ih : ∃ M ∈ gs, Is (G.deleteEdges {s(u, v)}) M.1) : ∃ M ∈ next, Is G M.1 := by
  obtain ⟨M, hM, s, hs⟩ := ih
  -- the names of `u`, `v` in the smaller graph
  obtain ⟨a, b, hab, huv', e⟩ : ∃ a b : Fin 10, a < b ∧ G.Adj (s a) (s b) ∧ s(u, v) = s(s a, s b) := by
    rcases lt_trichotomy (s.symm u) (s.symm v) with h | h | h
    · exact ⟨_, _, h, by simpa using huv, by simp⟩
    · exact absurd (s.symm.injective h) huv.ne
    · exact ⟨_, _, h, by simpa using huv.symm, by simp [Sym2.eq_swap]⟩
  rw [e] at hs
  have hs' : ∀ i j : Fin 10, adj M.1 i j = true ↔ G.Adj (s i) (s j) ∧ ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
    intro i j
    rw [← hs, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have ad : ∀ {i j : Fin 10}, adj M.1 i j = true → G.Adj (s i) (s j) := fun h => ((hs' _ _).1 h).1
  have n0 : ¬adj M.1 a b = true := fun h => ((hs' _ _).1 h).2 (Or.inl ⟨rfl, rfl⟩)
  have n1 : ¬adj M.1 b a = true := fun h => ((hs' _ _).1 h).2 (Or.inr ⟨rfl, rfl⟩)
  have lift : ∀ {P : ℕ → Prop}, (∃ x ∈ r10, P x) → ∃ x : Fin 10, P x := by
    rintro P ⟨x, hx, hP⟩
    have : x < 10 := by simp only [r10, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    exact ⟨⟨x, this⟩, hP⟩
  have inj := s.injective
  -- not blocked
  have hdeg : ∀ c d : Fin 10, G.Adj (s c) (s d) → ¬adj M.1 c d = true → ¬3 ≤ deg M.1 c := by
    intro c d hcd hn h3
    have h4 : (r10.filter fun j => adj M.1 c j).Nodup := List.Nodup.filter _ (by decide)
    obtain ⟨l, hl⟩ : ∃ l, l = r10.filter fun j => adj M.1 c j := ⟨_, rfl⟩
    unfold deg at h3
    rw [← hl] at h3 h4
    have mem : ∀ x ∈ l, ∃ y : Fin 10, (y : ℕ) = x ∧ G.Adj (s c) (s y) ∧ y ≠ d := by
      intro x hx
      rw [hl, List.mem_filter] at hx
      obtain ⟨y, hy⟩ := lift (P := fun z => z = x) ⟨x, hx.1, rfl⟩
      refine ⟨y, hy, ad (by rw [hy]; exact hx.2), ?_⟩
      rintro rfl
      exact hn (by rw [hy]; exact hx.2)
    match l, h3, h4, mem with
    | x :: y :: z :: _, _, h4, mem =>
      obtain ⟨x', rfl, hx, nx⟩ := mem x (by simp)
      obtain ⟨y', rfl, hy, ny⟩ := mem y (by simp)
      obtain ⟨z', rfl, hz, nz⟩ := mem z (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at h4
      have := g.deg _ _ _ _ _ hcd hx hy hz
      simp only [EmbeddingLike.apply_eq_iff_eq] at this
      rcases this with h | h | h | h | h | h
      · exact nx h.symm
      · exact ny h.symm
      · exact nz h.symm
      · exact h4.1.1 (by rw [h])
      · exact h4.1.2.1 (by rw [h])
      · exact h4.2.1.1 (by rw [h])
  have hb : blocked M.1 a b = false := by
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    simp only [blocked, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hcon
    rcases hcon with (((h | h) | h) | h) | h
    · exact n0 h
    · exact hdeg a b huv' n0 h
    · exact hdeg b a huv'.symm n1 h
    · obtain ⟨x, h1, h2⟩ := lift h
      exact g.tri _ _ _ (ad h1) (ad h2) huv'.symm
    · obtain ⟨x, h1, h2⟩ := lift h
      obtain ⟨y, h3, h4⟩ := lift h2
      refine g.sq (s a) (s x) (s y) (s b) (fun h => ?_) (fun h => ?_) (ad h1) (ad h3) (ad h4) huv'.symm
      · rw [inj h] at n0; exact n0 h4
      · rw [← inj h] at n0; exact n0 h1
  -- the certificate
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hM
  have h1 := List.all_eq_true.1 hc (M, k) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hk, hk'])
  obtain ⟨n, hn, hn'⟩ := List.getElem_of_mem (mem_pairs hab)
  have h2 := List.all_eq_true.1 h1 (((a : ℕ), (b : ℕ)), n) (by rw [List.mem_zipIdx_iff_getElem?]; simp [hn, hn'])
  simp only [hb, Bool.false_or] at h2
  set q := (cs.getD k []).getD n (0, 0)
  rcases hq : next[q.1]? with _ | M'
  · rw [hq] at h2; simp at h2
  rw [hq] at h2
  refine ⟨M', List.mem_of_getElem? hq, ?_⟩
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h2
  obtain ⟨h3, h4⟩ := h2
  let t : Fin 10 → Fin 10 := fun i => ⟨dg q.2 i, Nat.mod_lt _ (by norm_num)⟩
  have ht : Function.Injective t := by
    intro i j hij
    have hij' : dg q.2 i = dg q.2 j := congrArg Fin.val hij
    exact Fin.ext (List.inj_on_of_nodup_map h3 (mem_r10 i) (mem_r10 j) hij')
  let τ : Equiv.Perm (Fin 10) := Equiv.ofBijective t (Finite.injective_iff_bijective.1 ht)
  refine ⟨τ.trans s, fun i j => ?_⟩
  rw [← h4 i (mem_r10 i) j (mem_r10 j)]
  show G.Adj (s (t i)) (s (t j)) ↔ adj' M.1 a b (t i : ℕ) (t j : ℕ) = true
  simp only [adj', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.val_inj]
  rw [hs']
  constructor
  · intro h; by_cases h' : (t i = a ∧ t j = b) ∨ (t i = b ∧ t j = a) <;> tauto
  · rintro ((h | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact h.1
    · rw [h, h']; exact huv'
    · rw [h, h']; exact huv'.symm

open Classical in
/-- **The list is complete.** -/
theorem canon : ∀ w ≤ 7, ∀ G : SimpleGraph (Fin 10), Good G → G.edgeFinset.card = w → ∃ M ∈ graphs w, Is G M.1 := by
  intro w
  induction w with
  | zero =>
    intro _ G _ h
    refine ⟨(0, []), by simp [graphs, graphs0], Equiv.refl _, fun i j => ?_⟩
    have : G = ⊥ := by rwa [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty] at h
    simp [this, adj]
  | succ w ih =>
    intro hw G g h
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < G.edgeFinset.card)
    induction e with | _ u v =>
    have huv : G.Adj u v := by simpa using he
    have h1 := ih (by omega) (G.deleteEdges {s(u, v)}) (g.mono (SimpleGraph.deleteEdges_le _)) (by
      have : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
        ext e; simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
      have h2 := congrArg Finset.card this
      rw [Finset.card_erase_of_mem he, h] at h2
      rw [Nat.add_sub_cancel] at h2
      convert h2)
    have : w ≤ 6 := by omega
    interval_cases w
    exacts [step step0 g huv h1, step step1 g huv h1, step step2 g huv h1, step step3 g huv h1, step step4 g huv h1, step step5 g huv h1,
      step step6 g huv h1]

end FourBlockers
