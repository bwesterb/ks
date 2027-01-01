import Mathlib

/-! # Odd cycles and labellings with two labels (math-model 107g, section 1)

`Mark K v`: every odd cycle of `K` passes through `v`; `Common K v w`: `v w` is an edge of every odd cycle.  A labelling with two labels is a function to `Bool`. -/

open scoped Classical
open SimpleGraph

namespace OddCycleMoves

variable {W : Type} {K H : SimpleGraph W}

/-- `K` is bipartite: two labels, different on adjacent vertices. -/
def Two (K : SimpleGraph W) : Prop := ∃ c : W → Bool, ∀ a b, K.Adj a b → c a ≠ c b

/-- **A partner**, by the theorem `mark_iff`: a vertex of every odd cycle. -/
def Mark (K : SimpleGraph W) (v : W) : Prop := ∀ u (p : K.Walk u u), p.IsCycle → Odd p.length → v ∈ p.support

/-- **A move**, by the theorem `common_iff`: an edge of every odd cycle. -/
def Common (K : SimpleGraph W) (v w : W) : Prop := K.Adj v w ∧ ∀ u (p : K.Walk u u), p.IsCycle → Odd p.length → s(v, w) ∈ p.edges

/-- A walk that is not a path has a closed part. -/
theorem closed_part {u v : W} (q : K.Walk u v) (h : ¬q.IsPath) : ∃ (w : W) (a : K.Walk u w) (b : K.Walk w w) (c : K.Walk w v), q = a.append (b.append c) ∧ 0 < b.length := by
  induction q with
  | nil => exact absurd Walk.IsPath.nil h
  | @cons u x v e r ih =>
    by_cases hr : r.IsPath
    · have hu : u ∈ r.support := by by_contra k; exact h (hr.cons k)
      refine ⟨u, .nil, .cons e (r.takeUntil u hu), r.dropUntil u hu, ?_, by simp⟩
      simp
    · obtain ⟨w, a, b, c, rfl, pos⟩ := ih hr
      exact ⟨w, .cons e a, b, c, by simp, pos⟩

/-- **An odd closed walk contains an odd cycle.** -/
theorem odd_cycle : ∀ (n : ℕ) {u : W} (p : K.Walk u u), p.length = n → Odd n →
    ∃ (w : W) (q : K.Walk w w), q.IsCycle ∧ Odd q.length ∧ (∀ e ∈ q.edges, e ∈ p.edges) ∧ ∀ v ∈ q.support, v ∈ p.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u p hn odd
    match p, hn with
    | .nil, hn => rw [Walk.length_nil] at hn; subst hn; exact absurd odd (by decide)
    | @Walk.cons _ _ _ x _ e r, hn =>
      by_cases hr : r.IsPath
      · refine ⟨u, .cons e r, ?_, by rw [hn]; exact odd, fun _ h => h, fun _ h => h⟩
        rw [Walk.isCycle_iff_isPath_tail_and_le_length]
        refine ⟨by simpa using hr, ?_⟩
        rw [hn]
        have n1 : n ≠ 1 := by
          intro h1; rw [h1, Walk.length_cons] at hn
          have : r.length = 0 := by omega
          exact e.ne (Walk.eq_of_length_eq_zero this).symm
        obtain ⟨k, hk⟩ := odd; omega
      · obtain ⟨w, a, b, c, hq, pos⟩ := closed_part r hr
        have len : (a.append c).length + b.length + 1 = n := by rw [← hn, Walk.length_cons, hq]; simp only [Walk.length_append]; omega
        have sub1 : ∀ e' ∈ b.edges, e' ∈ (Walk.cons e r).edges := fun e' h => by rw [hq]; simp [Walk.edges_append, h]
        have sub2 : ∀ v ∈ b.support, v ∈ (Walk.cons e r).support := fun e' h => by rw [hq]; simp [Walk.mem_support_append_iff, h]
        have sub3 : ∀ e' ∈ (Walk.cons e (a.append c)).edges, e' ∈ (Walk.cons e r).edges := fun e' h => by
          rw [hq]; simp only [Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append] at h ⊢; tauto
        have sub4 : ∀ v ∈ (Walk.cons e (a.append c)).support, v ∈ (Walk.cons e r).support := fun e' h => by
          rw [hq]; simp only [Walk.support_cons, Walk.mem_support_append_iff, List.mem_cons] at h ⊢; tauto
        by_cases ob : Odd b.length
        · obtain ⟨w', q, h1, h2, h3, h4⟩ := ih b.length (by omega) b rfl ob
          exact ⟨w', q, h1, h2, fun e' h => sub1 e' (h3 e' h), fun v h => sub2 v (h4 v h)⟩
        · obtain ⟨w', q, h1, h2, h3, h4⟩ := ih (Walk.cons e (a.append c)).length (by rw [Walk.length_cons]; omega) _ rfl (by
            rw [Walk.length_cons]; rw [Nat.odd_iff] at *; omega)
          exact ⟨w', q, h1, h2, fun e' h => sub3 e' (h3 e' h), fun v h => sub4 v (h4 v h)⟩

theorem two_iff_colorable : Two K ↔ K.Colorable 2 := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨⟨fun v => if c v then 0 else 1, fun {a b} e => by have := h a b e; cases ha : c a <;> cases hb : c b <;> simp_all⟩⟩
  · rintro ⟨c⟩
    have key : ∀ i j : Fin 2, i ≠ j → decide (i = 0) ≠ decide (j = 0) := by decide
    exact ⟨fun v => decide (c v = 0), fun a b e => key _ _ (c.valid e)⟩

/-- **A subgraph is bipartite exactly if every odd cycle has an edge that is not in it.** -/
theorem two_sub (h : H ≤ K) : Two H ↔ ∀ u (p : K.Walk u u), p.IsCycle → Odd p.length → ∃ e ∈ p.edges, e ∉ H.edgeSet := by
  rw [two_iff_colorable, two_colorable_iff_forall_loop_even]
  constructor
  · intro hh u p _ odd
    by_contra k
    push Not at k
    have := hh u (p.transfer H k)
    rw [Walk.length_transfer] at this
    exact Nat.not_even_iff_odd.2 odd this
  · intro hh u p
    by_contra k
    obtain ⟨w, q, h1, h2, -, -⟩ := odd_cycle _ p rfl (Nat.not_even_iff_odd.1 k)
    obtain ⟨e, he, n⟩ := hh w (q.mapLe h) (h1.mapLe h) (by simpa using h2)
    rw [Walk.edges_mapLe_eq_edges] at he
    exact n (q.edges_subset_edgeSet he)

theorem two_iff : Two K ↔ ∀ u (p : K.Walk u u), p.IsCycle → ¬Odd p.length := by
  rw [two_sub le_rfl]
  refine forall_congr' fun u => forall_congr' fun p => forall_congr' fun _ => ⟨fun h o => ?_, fun h o => absurd o h⟩
  obtain ⟨e, he, n⟩ := h o
  exact n (p.edges_subset_edgeSet he)

/-- `c` is a labelling off `v`. -/
def Off (K : SimpleGraph W) (v : W) (c : W → Bool) : Prop := ∀ a b, K.Adj a b → a ≠ v → b ≠ v → c a ≠ c b

/-- `c` is a labelling in which only `v w` has equal labels at its ends. -/
def Only (K : SimpleGraph W) (v w : W) (c : W → Bool) : Prop := ∀ a b, K.Adj a b → (c a = c b ↔ s(a, b) = s(v, w))

/-- **The partners are the common vertices of all odd cycles.** -/
theorem mark_iff (v : W) : Mark K v ↔ ∃ c, Off K v c := by
  let H : SimpleGraph W := { Adj := fun a b => K.Adj a b ∧ a ≠ v ∧ b ≠ v, symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩, loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hH : H ≤ K := fun a b h => h.1
  have e : (∃ c, Off K v c) ↔ Two H := exists_congr fun c => ⟨fun h a b k => h a b k.1 k.2.1 k.2.2, fun h a b k a' b' => h a b ⟨k, a', b'⟩⟩
  rw [e, two_sub hH]
  refine forall_congr' fun u => forall_congr' fun p => forall_congr' fun cyc => forall_congr' fun _ => ⟨fun h => ?_, fun ⟨e, he, n⟩ => ?_⟩
  · have : ∃ e ∈ p.edges, v ∈ e := by
      rcases Walk.mem_support_iff_exists_mem_edges.1 h with rfl | h
      · cases p with
        | nil => exact absurd cyc Walk.not_isCycle_nil
        | @cons _ y _ a q => exact ⟨s(v, y), by simp, Sym2.mem_mk_left _ _⟩
      · exact h
    obtain ⟨e, he, hv⟩ := this
    refine ⟨e, he, fun k => ?_⟩
    induction e using Sym2.ind with
    | _ a b => rcases Sym2.mem_iff.1 hv with rfl | rfl; exacts [k.2.1 rfl, k.2.2 rfl]
  · by_contra k
    refine n ?_
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨Walk.adj_of_mem_edges _ he, fun e => k (e ▸ Walk.fst_mem_support_of_mem_edges _ he), fun e => k (e ▸ Walk.snd_mem_support_of_mem_edges _ he)⟩

/-- **The moves are the common edges of all odd cycles**: then, and only then, there is a labelling in which only this edge has equal labels at its ends. -/
theorem common_iff (n : ¬Two K) {v w : W} (a : K.Adj v w) : Common K v w ↔ ∃ c, Only K v w c := by
  have hH : K.deleteEdges {s(v, w)} ≤ K := deleteEdges_le _
  have e : (∃ c, Only K v w c) ↔ Two (K.deleteEdges {s(v, w)}) := by
    constructor
    · rintro ⟨c, h⟩
      exact ⟨c, fun a b k e => by rw [deleteEdges_adj] at k; exact k.2 ((h a b k.1).1 e)⟩
    · rintro ⟨c, h⟩
      refine ⟨c, fun a b k => ⟨fun e => ?_, fun e => ?_⟩⟩
      · by_contra q; exact h a b (by rw [deleteEdges_adj]; exact ⟨k, q⟩) e
      · by_contra q
        have q' : c v ≠ c w := by
          rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [q, fun z => q z.symm]
        refine n ⟨c, fun x y k' => ?_⟩
        by_cases e' : s(x, y) = s(v, w)
        · rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [q', q'.symm]
        · exact h x y (by rw [deleteEdges_adj]; exact ⟨k', e'⟩)
  rw [e, two_sub hH, Common, and_iff_right a]
  refine forall_congr' fun u => forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => ⟨fun h => ⟨_, h, fun k => ?_⟩, fun ⟨e, he, k⟩ => ?_⟩
  · rw [mem_edgeSet, deleteEdges_adj] at k; exact k.2 rfl
  · have : e = s(v, w) := by
      by_contra q
      refine k ?_
      rw [edgeSet_deleteEdges]; exact ⟨p.edges_subset_edgeSet he, q⟩
    exact this ▸ he

theorem Common.symm {v w : W} (h : Common K v w) : Common K w v := ⟨h.1.symm, fun u p a b => Sym2.eq_swap ▸ h.2 u p a b⟩
theorem Common.mark {v w : W} (h : Common K v w) : Mark K v := fun u p a b => Walk.fst_mem_support_of_mem_edges _ (h.2 u p a b)

/-- From a labelling in which only `v w` has equal labels, erasing `v` or `w` gives the labellings before and after the move. -/
theorem Only.off {v w : W} {c : W → Bool} (h : Only K v w c) : Off K v c ∧ Off K w c :=
  ⟨fun a b k a' b' e => by rcases Sym2.eq_iff.1 ((h a b k).1 e) with ⟨q, -⟩ | ⟨-, q⟩; exacts [a' q, b' q],
   fun a b k a' b' e => by rcases Sym2.eq_iff.1 ((h a b k).1 e) with ⟨-, q⟩ | ⟨q, -⟩; exacts [b' q, a' q]⟩

/-- **The move**: in a labelling off `v` the hole `v` can take the label of its neighbour `w`, if no other neighbour has this label. -/
def Free (K : SimpleGraph W) (v w : W) (c : W → Bool) : Prop := K.Adj v w ∧ ∀ z, K.Adj v z → c z = c w → z = w

/-- A move and the labelling with one equal edge are the same. -/
theorem free_iff {v w : W} (a : K.Adj v w) {c : W → Bool} (o : Off K v c) : Free K v w c ↔ Only K v w (Function.update c v (c w)) := by
  constructor
  · intro f x y k
    by_cases xv : x = v
    · subst xv
      rw [Function.update_self, Function.update_of_ne k.ne.symm]
      refine ⟨fun e => by rw [f.2 y k e.symm], fun e => ?_⟩
      rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · by_cases yv : y = v
      · subst yv
        rw [Function.update_self, Function.update_of_ne xv]
        refine ⟨fun e => by rw [f.2 x k.symm e, Sym2.eq_swap], fun e => ?_⟩
        rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> rfl
      · rw [Function.update_of_ne xv, Function.update_of_ne yv]
        refine iff_of_false (o x y k xv yv) fun e => ?_
        rcases Sym2.eq_iff.1 e with ⟨q, -⟩ | ⟨-, q⟩
        exacts [xv q, yv q]
  · intro h
    refine ⟨a, fun z k e => ?_⟩
    have := (h v z k).1 (by rw [Function.update_self, Function.update_of_ne k.ne.symm, e])
    rcases Sym2.eq_iff.1 this with ⟨-, q⟩ | ⟨q, -⟩
    exacts [q, absurd q a.ne]

/-- **A common edge is exactly a move that some labelling allows.** -/
theorem common_iff_free (n : ¬Two K) {v w : W} (a : K.Adj v w) : Common K v w ↔ ∃ c, Off K v c ∧ Free K v w c := by
  rw [common_iff n a]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, h.off.1, a, fun z k e => ?_⟩
    have vw : c v = c w := (h v w a).2 rfl
    have := (h v z k).1 (vw.trans e.symm)
    rcases Sym2.eq_iff.1 this with ⟨-, q⟩ | ⟨q, -⟩
    exacts [q, absurd q a.ne]
  · rintro ⟨c, o, f⟩
    exact ⟨_, (free_iff a o).1 f⟩

/-- **Both directions at once**: if `u v` and `v w` are moves, `u ≠ w`, then a labelling off `v` allows both exactly if `v` has no other neighbour. -/
theorem both_iff (n : ¬Two K) {u v w : W} (uw : u ≠ w) (hu : Common K v u) (hw : Common K v w) :
    (∃ c, Off K v c ∧ Free K v u c ∧ Free K v w c) ↔ ∀ z, K.Adj v z → z = u ∨ z = w := by
  constructor
  · rintro ⟨c, o, f, g⟩ z k
    have ne : c u ≠ c w := fun e => uw (g.2 u f.1 e)
    by_cases e : c z = c u
    · exact Or.inl (f.2 z k e)
    · refine Or.inr (g.2 z k ?_)
      revert ne e; cases c z <;> cases c u <;> cases c w <;> decide
  · intro h
    obtain ⟨c, o, f⟩ := (common_iff_free n hu.1).1 hu
    have ne : c w ≠ c u := fun e => uw (f.2 w hw.1 e).symm
    refine ⟨c, o, f, hw.1, fun z k e => ?_⟩
    rcases h z k with rfl | rfl
    · exact absurd e.symm ne
    · rfl

end OddCycleMoves
