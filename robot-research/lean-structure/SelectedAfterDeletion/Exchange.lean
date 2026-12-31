import SelectedAfterDeletion.Statement

/-!
# 068, section 1: relations between the rows
-/

namespace SelectedAfterDeletion

open Classical TriangleRules
open TwoThreefold (bases)

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma mem_bases {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := SixUntouched.mem_clique
lemma mem_missed {S : Set V} {t : Finset V} : t ∈ missed G S ↔ t ∈ bases G ∧ ∀ a ∈ t, a ∉ S := by simp [missed]
lemma mem_H {u v : V} : v ∈ H G u ↔ ∃ S, Row G v S ∧ u ∈ S := by simp [H]
lemma not_self (u : V) : u ∉ H G u := fun h => by obtain ⟨S, h1, h2⟩ := mem_H.1 h; exact h1.off h2
lemma mem_nbr {u a : V} : a ∈ nbr G u ↔ G.Adj u a := by simp [nbr]
lemma mem_through {u : V} {t : Finset V} : t ∈ through G u ↔ t ∈ bases G ∧ u ∈ t := by simp [through]
lemma mem_avoid {u : V} {t : Finset V} : t ∈ avoid G u ↔ t ∈ bases G ∧ u ∉ t := by simp [avoid]

/-- Two different bases share at most one ray. -/
lemma OneCommon.eq_of_two (h1 : OneCommon G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  have third : ∀ {r : Finset V}, r ∈ bases G → a ∈ r → b ∈ r → ∃ c, c ≠ a ∧ c ≠ b ∧ r = {a, b, c} := by
    intro r hr ar br
    have c := (mem_bases.1 hr).card_eq
    have h : ((r.erase a).erase b).card = 1 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ab.symm, br⟩), Finset.card_erase_of_mem ar, c]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h
    have zm : z ∈ (r.erase a).erase b := hz ▸ Finset.mem_singleton_self z
    simp only [Finset.mem_erase] at zm
    refine ⟨z, zm.2.1, zm.1, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [ar, br, zm.2.2]
    · rw [c, Finset.card_eq_three.2 ⟨a, b, z, ab, zm.2.1.symm, zm.1.symm, rfl⟩]
  obtain ⟨c, ca, cb, rfl⟩ := third hs as bs
  obtain ⟨d, da, db, rfl⟩ := third ht at' bt
  have k1 := (mem_bases.1 hs).isClique
  have k2 := (mem_bases.1 ht).isClique
  rw [h1 a b ab c d (k1 (by simp) (by simp) ca) (k1 (by simp) (by simp) cb) (k2 (by simp) (by simp) da) (k2 (by simp) (by simp) db)]

/-- Restoring the deleted ray at 0 fails: some base is missed. -/
lemma Row.missed_nonempty (hU : GraphUncolourable G (bases G)) {v : V} {S : Set V} (h : Row G v S) : (missed G S).Nonempty := by
  obtain ⟨t, ht, n⟩ := hU S h.ind
  exact ⟨t, mem_missed.2 ⟨ht, n⟩⟩

/-- Every missed base contains the deleted ray. -/
lemma Row.mem_of_missed {v : V} {S : Set V} (h : Row G v S) {t : Finset V} (ht : t ∈ missed G S) : v ∈ t := by
  obtain ⟨h1, h2⟩ := mem_missed.1 ht
  by_contra n
  obtain ⟨a, h3, h4⟩ := h.hit t h1 n
  exact h2 a h3 h4

/-- Some selected ray is joined to the deleted one. -/
lemma Row.exists_nbr (hU : GraphUncolourable G (bases G)) {v : V} {S : Set V} (h : Row G v S) : ∃ a ∈ S, G.Adj v a := by
  by_contra n
  push Not at n
  obtain ⟨t, ht, m⟩ := hU (insert v S) (by
    rintro a (rfl | ha) b (rfl | hb) ab
    exacts [ab.ne rfl, n b hb ab, n a ha ab.symm, h.ind a ha b hb ab])
  by_cases vt : v ∈ t
  · exact m v vt (Set.mem_insert v S)
  · obtain ⟨a, h1, h2⟩ := h.hit t ht vt
    exact m a h1 (Set.mem_insert_of_mem v h2)

/-- **Exact repetitions**: `S` is a row for exactly the deletions in all the bases it misses. -/
theorem row_iff (hU : GraphUncolourable G (bases G)) {v : V} {S : Set V} (h : Row G v S) (w : V) : Row G w S ↔ ∀ t ∈ missed G S, w ∈ t := by
  refine ⟨fun k t ht => k.mem_of_missed ht, fun k => ⟨fun wS => ?_, h.ind, fun t ht wt => ?_⟩⟩
  · obtain ⟨t, ht⟩ := h.missed_nonempty hU
    exact (mem_missed.1 ht).2 w (k t ht) wS
  · by_contra n
    push Not at n
    exact wt (k t (mem_missed.2 ⟨ht, n⟩))

/-- **Either one missed base and exactly its three deletions, or at least two and exactly one deletion.** -/
theorem repetitions (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {v : V} {S : Set V} (h : Row G v S) :
    (∃ B, missed G S = {B} ∧ ∀ w, Row G w S ↔ w ∈ B) ∨ (2 ≤ (missed G S).card ∧ ∀ w, Row G w S ↔ w = v) := by
  have p := (h.missed_nonempty hU).card_pos
  rcases Nat.lt_or_ge (missed G S).card 2 with c | c
  · obtain ⟨B, hB⟩ := Finset.card_eq_one.1 (by omega : (missed G S).card = 1)
    exact Or.inl ⟨B, hB, fun w => by rw [row_iff hU h, hB]; simp⟩
  · refine Or.inr ⟨c, fun w => ⟨fun k => ?_, fun k => k ▸ h⟩⟩
    obtain ⟨s, hs, t, ht, st⟩ := Finset.one_lt_card.1 c
    by_contra n
    exact st (h1.eq_of_two (mem_missed.1 hs).1 (mem_missed.1 ht).1 n (k.mem_of_missed hs) (h.mem_of_missed hs) (k.mem_of_missed ht) (h.mem_of_missed ht))

/-- **Common rows of two deletions**: exactly the independent sets that miss one base only, a base through both rays. -/
theorem common_rows (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {v w : V} (vw : v ≠ w) (S : Set V) :
    (Row G v S ∧ Row G w S) ↔ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ ∃ B, v ∈ B ∧ w ∈ B ∧ missed G S = {B} := by
  constructor
  · rintro ⟨h, k⟩
    refine ⟨h.ind, ?_⟩
    rcases repetitions h1 hU h with ⟨B, hB, e⟩ | ⟨-, e⟩
    · exact ⟨B, (e v).1 h, (e w).1 k, hB⟩
    · exact absurd ((e w).1 k).symm vw
  · rintro ⟨hi, B, vB, wB, e⟩
    have hm := mem_missed.1 (e ▸ Finset.mem_singleton_self B)
    have key : ∀ z ∈ B, Row G z S := fun z zB => ⟨hm.2 z zB, hi, fun t ht zt => by
      by_contra n; push Not at n
      have := e ▸ mem_missed.2 ⟨ht, n⟩
      exact zt (Finset.mem_singleton.1 this ▸ zB)⟩
    exact ⟨key v vB, key w wB⟩

/-- **The reversible exchange**: if `u` is the only selected ray joined to the deleted ray `v`, then `u` can be deleted instead and `v` selected; `v` is then the only selected ray joined to `u`. -/
theorem swap {u v : V} {S : Set V} (h : Row G v S) (hu : ∀ a, (a ∈ S ∧ G.Adj v a) ↔ a = u) :
    Row G u (insert v (S \ {u})) ∧ (∀ a, (a ∈ insert v (S \ {u}) ∧ G.Adj u a) ↔ a = v) ∧ insert u (insert v (S \ {u}) \ {v}) = S := by
  obtain ⟨uS, vu⟩ := (hu u).2 rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun a => ⟨?_, ?_⟩, ?_⟩
  · rintro (e | ⟨-, e⟩)
    exacts [vu.ne e.symm, e rfl]
  · rintro a (rfl | ⟨ha, na⟩) b (rfl | ⟨hb, nb⟩) ab
    exacts [ab.ne rfl, nb ((hu b).1 ⟨hb, ab⟩), na ((hu a).1 ⟨ha, ab.symm⟩), h.ind a ha b hb ab]
  · intro t ht ut
    by_cases vt : v ∈ t
    · exact ⟨v, vt, Set.mem_insert v _⟩
    · obtain ⟨a, h1, h2⟩ := h.hit t ht vt
      exact ⟨a, h1, Set.mem_insert_of_mem v ⟨h2, fun e => ut (e ▸ h1)⟩⟩
  · rintro ⟨rfl | ⟨ha, -⟩, ua⟩
    exacts [rfl, (h.ind u uS a ha ua).elim]
  · rintro rfl; exact ⟨Set.mem_insert a _, vu.symm⟩
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨rfl | ⟨ha, -⟩, n⟩)
      exacts [uS, (n rfl).elim, ha]
    · intro ha
      by_cases e : a = u
      exacts [Or.inl e, Or.inr ⟨Or.inr ⟨ha, e⟩, fun e' => h.off (e' ▸ ha)⟩]

/-- **The same rows, seen from the pair**: selections that meet all bases and violate only the exclusion `u v`. -/
theorem swap_iff {u v : V} (S : Set V) (vS : v ∉ S) :
    (Row G v S ∧ ∀ a, (a ∈ S ∧ G.Adj v a) ↔ a = u) ↔ (u ∈ S ∧ G.Adj u v ∧ (∀ a ∈ insert v S, ∀ b ∈ insert v S, G.Adj a b → (a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧
      ∀ t ∈ bases G, ∃ a ∈ t, a ∈ insert v S) := by
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨uS, vu⟩ := (hu u).2 rfl
    refine ⟨uS, vu.symm, ?_, fun t ht => ?_⟩
    · rintro a (rfl | ha) b (rfl | hb) ab
      exacts [(ab.ne rfl).elim, Or.inr ⟨rfl, (hu b).1 ⟨hb, ab⟩⟩, Or.inl ⟨(hu a).1 ⟨ha, ab.symm⟩, rfl⟩, (h.ind a ha b hb ab).elim]
    · by_cases vt : v ∈ t
      · exact ⟨v, vt, Set.mem_insert v S⟩
      · obtain ⟨a, h1, h2⟩ := h.hit t ht vt; exact ⟨a, h1, Set.mem_insert_of_mem v h2⟩
  · rintro ⟨uS, uv, h1, h2⟩
    refine ⟨⟨vS, fun a ha b hb ab => ?_, fun t ht vt => ?_⟩, fun a => ⟨?_, ?_⟩⟩
    · rcases h1 a (Or.inr ha) b (Or.inr hb) ab with ⟨-, e⟩ | ⟨e, -⟩
      exacts [vS (e ▸ hb), vS (e ▸ ha)]
    · obtain ⟨a, k1, rfl | k2⟩ := h2 t ht
      exacts [(vt k1).elim, ⟨a, k1, k2⟩]
    · rintro ⟨ha, va⟩
      rcases h1 v (Or.inl rfl) a (Or.inr ha) va with ⟨e, -⟩ | ⟨-, e⟩
      exacts [(vS (e ▸ uS)).elim, e]
    · rintro rfl; exact ⟨uS, uv.symm⟩

/-- If `H(u)` is empty, every row of `D_u` has at least two selected neighbours of `u`. -/
theorem two_blockers (hU : GraphUncolourable G (bases G)) {u : V} (h0 : H G u = ∅) {S : Set V} (h : Row G u S) : 2 ≤ ({a ∈ nbr G u | a ∈ S} : Finset V).card := by
  obtain ⟨a, aS, ua⟩ := h.exists_nbr hU
  by_contra c
  have e : ∀ b, (b ∈ S ∧ G.Adj u b) ↔ b = a := fun b => ⟨fun ⟨h1, h2⟩ => Finset.card_le_one.1 (by omega : ({a ∈ nbr G u | a ∈ S} : Finset V).card ≤ 1) b
    (Finset.mem_filter.2 ⟨mem_nbr.2 h2, h1⟩) a (Finset.mem_filter.2 ⟨mem_nbr.2 ua, aS⟩), fun e => e ▸ ⟨aS, ua⟩⟩
  have := mem_H.2 ⟨_, (swap h e).1, Set.mem_insert u _⟩
  rw [h0] at this
  exact absurd this (Finset.notMem_empty a)

/-- **The count of blockers**: at most `r - 1 + d - 2r` neighbours of the deleted ray are selected. -/
theorem blockers_le (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {u : V} {S : Set V} (h : Row G u S) :
    ({a ∈ nbr G u | a ∈ S} : Finset V).card + (through G u).card + 1 ≤ (nbr G u).card := by
  obtain ⟨B, hB⟩ := h.missed_nonempty hU
  have hB' := mem_missed.1 hB
  have hBt : B ∈ through G u := mem_through.2 ⟨hB'.1, h.mem_of_missed hB⟩
  have adj : ∀ t ∈ through G u, ∀ a ∈ t.erase u, G.Adj u a := fun t ht a ha => by
    obtain ⟨n, ha⟩ := Finset.mem_erase.1 ha
    obtain ⟨t1, t2⟩ := mem_through.1 ht
    exact (mem_bases.1 t1).isClique t2 ha (Ne.symm n)
  -- unselected mates: at least one per base, two in `B`
  let Z := (through G u).biUnion fun t => (t.erase u).filter fun a => a ∉ S
  have dis : (↑(through G u) : Set (Finset V)).PairwiseDisjoint fun t => (t.erase u).filter fun a => a ∉ S := by
    intro s hs t ht st
    refine Finset.disjoint_left.2 fun a as at' => ?_
    obtain ⟨n, as⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 as).1
    obtain ⟨-, at'⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 at').1
    exact st (h1.eq_of_two (mem_through.1 hs).1 (mem_through.1 ht).1 n as (mem_through.1 hs).2 at' (mem_through.1 ht).2)
  have c1 : (through G u).card + 1 ≤ Z.card := by
    rw [Finset.card_biUnion dis, ← Finset.add_sum_erase _ _ hBt, ← Finset.card_erase_add_one hBt]
    have hb : ((B.erase u).filter fun a => a ∉ S).card = 2 := by
      rw [Finset.filter_true_of_mem fun a ha => hB'.2 a (Finset.mem_of_mem_erase ha), Finset.card_erase_of_mem (mem_through.1 hBt).2, (mem_bases.1 hB'.1).card_eq]
    have : ((through G u).erase B).card ≤ ∑ t ∈ (through G u).erase B, ((t.erase u).filter fun a => a ∉ S).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht := Finset.mem_of_mem_erase ht
      have c : (t.erase u).card = 2 := by rw [Finset.card_erase_of_mem (mem_through.1 ht).2, (mem_bases.1 (mem_through.1 ht).1).card_eq]
      obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 c
      by_contra z
      have z := Finset.card_eq_zero.1 (by omega : ((t.erase u).filter fun a => a ∉ S).card = 0)
      have sel : ∀ y ∈ t.erase u, y ∈ S := fun y hy => by
        by_contra n; exact absurd (z ▸ Finset.mem_filter.2 ⟨hy, n⟩) (Finset.notMem_empty y)
      have ha := e ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ t.erase u := e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      exact h.ind a (sel a ha) b (sel b hb) ((mem_bases.1 (mem_through.1 ht).1).isClique (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) ab)
    omega
  have dj : Disjoint ({a ∈ nbr G u | a ∈ S} : Finset V) Z := Finset.disjoint_left.2 fun a ha hz => by
    obtain ⟨t, -, k⟩ := Finset.mem_biUnion.1 hz
    exact (Finset.mem_filter.1 k).2 (Finset.mem_filter.1 ha).2
  have sub : ({a ∈ nbr G u | a ∈ S} : Finset V) ∪ Z ⊆ nbr G u := Finset.union_subset (Finset.filter_subset _ _) fun a ha => by
    obtain ⟨t, ht, k⟩ := Finset.mem_biUnion.1 ha
    exact mem_nbr.2 (adj t ht a (Finset.mem_filter.1 k).1)
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dj] at this
  omega

/-- **`d ≥ r + 3` when `H(u)` is empty.** -/
theorem degree_of_empty (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {u : V} (hn : ∃ S, Row G u S) (h0 : H G u = ∅) : (through G u).card + 3 ≤ (nbr G u).card := by
  obtain ⟨S, h⟩ := hn
  have := two_blockers hU h0 h
  have := blockers_le h1 hU h
  omega

/-- Every ray is in a base and has at least three neighbours. -/
theorem covered_and_three (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {u : V} (hn : ∃ S, Row G u S) : 1 ≤ (through G u).card ∧ 3 ≤ (nbr G u).card := by
  obtain ⟨S, h⟩ := hn
  obtain ⟨B, hB⟩ := h.missed_nonempty hU
  have c : 1 ≤ (through G u).card := Finset.card_pos.2 ⟨B, mem_through.2 ⟨(mem_missed.1 hB).1, h.mem_of_missed hB⟩⟩
  obtain ⟨a, aS, ua⟩ := h.exists_nbr hU
  have : 1 ≤ ({a ∈ nbr G u | a ∈ S} : Finset V).card := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨mem_nbr.2 ua, aS⟩⟩
  have := blockers_le h1 hU h
  exact ⟨c, by omega⟩

/-- **A private ray of degree four with `H(u)` empty**: both neighbours outside its base are selected in every colouring without `u`. -/
theorem both_forced (h1 : OneCommon G) (hU : GraphUncolourable G (bases G)) {u : V} (h0 : H G u = ∅) {B : Finset V} (hB : through G u = {B}) (h4 : (nbr G u).card = 4) {S : Set V} (h : Row G u S) :
    ∀ a, G.Adj u a → a ∉ B → a ∈ S := by
  have hBt := mem_through.1 (hB ▸ Finset.mem_singleton_self B)
  obtain ⟨B', hB'⟩ := h.missed_nonempty hU
  have e : B' = B := Finset.mem_singleton.1 (hB ▸ mem_through.2 ⟨(mem_missed.1 hB').1, h.mem_of_missed hB'⟩)
  subst e
  have sub : ({a ∈ nbr G u | a ∈ S} : Finset V) ⊆ nbr G u \ B'.erase u := fun a ha => by
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_sdiff.2 ⟨k1, fun k => (mem_missed.1 hB').2 a (Finset.mem_of_mem_erase k) k2⟩
  have c : (nbr G u \ B'.erase u).card = 2 := by
    rw [Finset.card_sdiff_of_subset fun a ha => mem_nbr.2 ((mem_bases.1 hBt.1).isClique hBt.2 (Finset.mem_of_mem_erase ha) (Ne.symm (Finset.ne_of_mem_erase ha))), h4,
      Finset.card_erase_of_mem hBt.2, (mem_bases.1 hBt.1).card_eq]
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [c]; exact two_blockers hU h0 h)
  intro a ua aB
  exact (Finset.mem_filter.1 (eq ▸ Finset.mem_sdiff.2 ⟨mem_nbr.2 ua, fun k => aB (Finset.mem_of_mem_erase k)⟩ : a ∈ ({a ∈ nbr G u | a ∈ S} : Finset V))).2

end SelectedAfterDeletion
