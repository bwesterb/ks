import FourGapGraphs.Bridge

/-! # The graphs with four gaps (math-model 107h, sections 1 and 2) -/

open scoped Classical
open SimpleGraph Finset
open OddCycleMoves

namespace FourGapGraphs

variable {W : Type} [Fintype W] {K : SimpleGraph W} {n : ℕ} {f : ℕ → W}

/-- The vertices of `U` outside the starting graph. -/
noncomputable def Rest (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (U : Finset W) : Finset W := {y ∈ U | ¬Mark K y ∧ ∀ i ∈ gaps K n f, y ∉ Ins K n f i}

/-- **Sections 1 and 2**: `K` has `ℓ` marks on the odd cycle `f`, and `U` contains all vertices with a neighbour. -/
structure Starting (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (U : Finset W) : Prop where
  four : #(gaps K n f) = 4
  /-- four six-cycles and at most two further vertices; or none, and one block with eight vertices: an eight-cycle, or three paths of length three -/
  size : ((∀ i ∈ gaps K n f, Cyc K (Blk K n f i) 6) ∧ #U = #{v | Mark K v} + 16 + #(Rest K n f U) ∧ #(Rest K n f U) ≤ 2) ∨
    (#U = #{v | Mark K v} + 18 ∧ Rest K n f U = ∅ ∧ ∃ i ∈ gaps K n f, #(Blk K n f i) = 8 ∧ (Cyc K (Blk K n f i) 8 ∨ Theta K (Blk K n f i)) ∧ ∀ j ∈ gaps K n f, j ≠ i → Cyc K (Blk K n f j) 6)
  /-- different blocks have only marks in common -/
  meet : ∀ i ∈ gaps K n f, ∀ j ∈ gaps K n f, i ≠ j → ∀ v, v ∈ Blk K n f i → v ∈ Blk K n f j → Mark K v
  /-- every other edge is a common edge or has an end in the rest -/
  edges : ∀ v w, K.Adj v w → (∃ i ∈ gaps K n f, v ∈ Blk K n f i ∧ w ∈ Blk K n f i) ∨ Common K v w ∨ v ∈ Rest K n f U ∨ w ∈ Rest K n f U
  /-- a vertex of the rest has at most one neighbour outside it -/
  one : ∀ r ∈ Rest K n f U, ∀ a b, a ∉ Rest K n f U → b ∉ Rest K n f U → K.Adj r a → K.Adj r b → a = b
  /-- two linked vertices of the rest with neighbours outside it: these are opposite on a six-cycle -/
  linked : ∀ r ∈ Rest K n f U, ∀ r' ∈ Rest K n f U, K.Adj r r' → ∀ a b, a ∉ Rest K n f U → b ∉ Rest K n f U → K.Adj r a → K.Adj r' b →
    ∃ i ∈ gaps K n f, ∃ g : Fin 6 → W, Function.Injective g ∧ (∀ v, v ∈ Blk K n f i ↔ ∃ k, g k = v) ∧ (∀ a b, K.Adj (g a) (g b) ↔ b = a + 1 ∨ a = b + 1) ∧ ∃ k, a = g k ∧ b = g (k + 3)
  /-- in each block choose a path between the two marks: the sum of the four lengths and `ℓ - 4` is odd -/
  parity : ∀ p : ∀ i, K.Walk (f i) (f (nxt K n f i)), (∀ i ∈ gaps K n f, ∀ v ∈ (p i).support, v ∈ Blk K n f i) → (∑ i ∈ gaps K n f, (p i).length + (#{v | Mark K v} - 4)) % 2 = 1

/-- The gaps and the common edges make up the cycle. -/
theorem sum_next (R : Ring K n f) (m0 : Mark K (f 0)) : ∑ i ∈ places K n f, (nxt K n f i - i) = n := by
  have e : range n = (places K n f).biUnion fun i => Ico i (nxt K n f i) := by
    ext k
    simp only [mem_range, mem_biUnion, mem_Ico]
    constructor
    · intro hk
      obtain ⟨i, hi, mx⟩ := exists_max_image ({i ∈ places K n f | i ≤ k}) id ⟨0, mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by have := R.three; omega), m0⟩, Nat.zero_le _⟩⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      refine ⟨i, h1, h2, ?_⟩
      by_contra l
      have hn := mem_range.1 (mem_filter.1 h1).1
      obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hn
      have := mx (nxt K n f i) (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), mark_nxt R m0 hn⟩, by omega⟩)
      simp only [id] at this; omega
    · rintro ⟨i, hi, h1, h2⟩
      have := (nxt_spec (K := K) (f := f) (mem_range.1 (mem_filter.1 hi).1)).2.1; omega
  have dj : ∀ i ∈ places K n f, ∀ j ∈ places K n f, i ≠ j → Disjoint (Ico i (nxt K n f i)) (Ico j (nxt K n f j)) := by
    have key : ∀ i ∈ places K n f, ∀ j ∈ places K n f, i < j → ∀ k, k < nxt K n f i → j ≤ k → False := fun i hi j hj ij k h1 h2 =>
      (nxt_spec (K := K) (f := f) (mem_range.1 (mem_filter.1 hi).1)).2.2.2 j ij (by omega) (mem_filter.1 hj).2
    intro i hi j hj ij
    refine Finset.disjoint_left.2 fun k h1 h2 => ?_
    have h1 := mem_Ico.1 h1; have h2 := mem_Ico.1 h2
    rcases Nat.lt_or_gt_of_ne ij with h | h
    exacts [key i hi j hj h k h1.2 h2.1, key j hj i hi h k h2.2 h1.1]
  have c := congrArg card e
  rw [card_biUnion dj, card_range] at c
  simpa using c.symm

theorem starting (g : Girth K) (R : Ring K n f) (m0 : Mark K (f 0)) (U : Finset W) (hU : ∀ v w, K.Adj v w → v ∈ U) (g4 : 4 ≤ #(gaps K n f)) (few : #U ≤ #{v | Mark K v} + 18) : Starting K n f U := by
  have cp := card_places R
  have gp : #(gaps K n f) ≤ #(places K n f) := card_le_card (filter_subset _ _)
  have two : 1 < #(places K n f) := by omega
  have le := gaps_le g R m0 U hU
  have four : #(gaps K n f) = 4 := by omega
  -- a mark outside a given block
  have out : ∀ i ∈ gaps K n f, ∃ m, Mark K m ∧ m ∉ Blk K n f i := fun i hi => by
    obtain ⟨m, hm, nm⟩ := exists_mem_notMem_of_card_lt_card (s := {f i, f (nxt K n f i)}) (t := ({v | Mark K v} : Finset W)) (by have := card_le_two (a := f i) (b := f (nxt K n f i)); omega)
    have M := (mem_filter.1 hm).2
    simp only [mem_insert, mem_singleton, not_or] at nm
    refine ⟨m, M, fun h => ?_⟩
    rcases mem_insert.1 h with h | h; exacts [nm.1 h, (mem_insert.1 h).elim nm.2 fun h => ins_not h M]
  have bU : ∀ i ∈ gaps K n f, ∀ v ∈ Blk K n f i, v ∈ U := fun i hi v hv => by
    obtain ⟨a, -, -, -, -, h, -⟩ := blk_two R m0 two hi v hv; exact hU _ _ h
  have cB : ∀ i ∈ gaps K n f, #(Blk K n f i) = #(Ins K n f i) + 2 := fun i hi => by
    obtain ⟨hn, mi, -⟩ := gap_spec hi
    unfold Blk
    rw [card_insert_of_notMem, card_insert_of_notMem fun h => ins_not h (mark_nxt R m0 hn)]
    rw [mem_insert, not_or]; exact ⟨ne_nxt R two hn mi, fun h => ins_not h mi⟩
  have col : ∀ i ∈ gaps K n f, ∃ c : W → Bool, ∃ m, m ∉ Blk K n f i ∧ Mark K m ∧ Off K m c := fun i hi => by
    obtain ⟨m, M, hm⟩ := out i hi
    obtain ⟨c, o⟩ := (mark_iff m).1 M; exact ⟨c, m, hm, M, o⟩
  have shapes : ∀ i ∈ gaps K n f, (#(Blk K n f i) = 6 ∧ Cyc K (Blk K n f i) 6) ∨ (8 ≤ #(Blk K n f i) ∧ (#(Blk K n f i) = 8 → Cyc K (Blk K n f i) 8 ∨ Theta K (Blk K n f i))) := fun i hi => by
    obtain ⟨c, m, hm, -, o⟩ := col i hi
    exact block g ⟨_, left_mem i⟩ (c := c) (fun a ha b hb k => o a b k (fun e => hm (e ▸ ha)) fun e => hm (e ▸ hb)) (blk_two R m0 two hi)
  have dj : ∀ i ∈ gaps K n f, ∀ j ∈ gaps K n f, i ≠ j → Disjoint (Ins K n f i) (Ins K n f j) := by
    have key : ∀ i ∈ gaps K n f, ∀ j ∈ gaps K n f, i < j → ∀ y, y ∈ Ins K n f i → y ∈ Ins K n f j → False := fun i hi j hj ij y h1 h2 =>
      apart R m0 two (gap_spec hi).1 (gap_spec hj).1 (gap_spec hi).2.1 (gap_spec hj).2.1 ij h1 h2 .nil fun v h _ => Or.inl (by simpa using h)
    intro i hi j hj ij
    refine Finset.disjoint_left.2 fun y h1 h2 => ?_
    rcases Nat.lt_or_gt_of_ne ij with h | h
    exacts [key i hi j hj h y h1 h2, key j hj i hi h y h2 h1]
  -- the count of the vertices
  have mU : ({v | Mark K v} : Finset W) ⊆ U := fun v hv => by
    obtain ⟨i, hi, e⟩ := R.marks v (mem_filter.1 hv).2
    exact e ▸ hU _ _ (R.adj i hi)
  have tot : #U = #{v | Mark K v} + ∑ i ∈ gaps K n f, #(Ins K n f i) + #(Rest K n f U) := by
    have e : U = (({v | Mark K v} : Finset W) ∪ (gaps K n f).biUnion (Ins K n f)) ∪ Rest K n f U := by
      ext v
      simp only [Rest, mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
      constructor
      · intro h; by_cases m : Mark K v
        · exact Or.inl (Or.inl m)
        by_cases k : ∃ i ∈ gaps K n f, v ∈ Ins K n f i
        · exact Or.inl (Or.inr k)
        · push Not at k; exact Or.inr ⟨h, m, k⟩
      · rintro ((h | ⟨i, hi, h⟩) | h)
        exacts [mU (mem_filter.2 ⟨mem_univ _, h⟩), bU i hi v (ins_mem h), h.1]
    have d1 : Disjoint ({v | Mark K v} : Finset W) ((gaps K n f).biUnion (Ins K n f)) := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨i, -, h⟩ := mem_biUnion.1 h2; exact ins_not h (mem_filter.1 h1).2
    have d2 : Disjoint (({v | Mark K v} : Finset W) ∪ (gaps K n f).biUnion (Ins K n f)) (Rest K n f U) := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨-, k1, k2⟩ := mem_filter.1 h2
      rcases mem_union.1 h1 with h1 | h1
      · exact k1 (mem_filter.1 h1).2
      · obtain ⟨i, hi, h⟩ := mem_biUnion.1 h1; exact k2 i hi h
    conv_lhs => rw [e]
    rw [card_union_of_disjoint d2, card_union_of_disjoint d1, card_biUnion dj]
  have c4 : ∀ i ∈ gaps K n f, 4 ≤ #(Ins K n f i) := fun i hi => by have := cB i hi; rcases shapes i hi with h | h <;> omega
  have size : ((∀ i ∈ gaps K n f, Cyc K (Blk K n f i) 6) ∧ #U = #{v | Mark K v} + 16 + #(Rest K n f U) ∧ #(Rest K n f U) ≤ 2) ∨
      (#U = #{v | Mark K v} + 18 ∧ Rest K n f U = ∅ ∧ ∃ i ∈ gaps K n f, #(Blk K n f i) = 8 ∧ (Cyc K (Blk K n f i) 8 ∨ Theta K (Blk K n f i)) ∧ ∀ j ∈ gaps K n f, j ≠ i → Cyc K (Blk K n f j) 6) := by
    by_cases all : ∀ i ∈ gaps K n f, #(Blk K n f i) = 6
    · left
      have : ∑ i ∈ gaps K n f, #(Ins K n f i) = 16 := by
        rw [sum_congr rfl fun i hi => show #(Ins K n f i) = 4 by have := cB i hi; have := all i hi; omega, sum_const, four]; rfl
      refine ⟨fun i hi => ?_, by omega, by omega⟩
      have := all i hi
      rcases shapes i hi with h | h; exacts [h.2, by omega]
    · right
      push Not at all
      obtain ⟨i, hi, n6⟩ := all
      have h := (shapes i hi).resolve_left fun h => n6 h.1
      have s1 := add_sum_erase (gaps K n f) (fun i => #(Ins K n f i)) hi
      have s2 := card_nsmul_le_sum ((gaps K n f).erase i) (fun i => #(Ins K n f i)) 4 fun j hj => c4 j (mem_erase.1 hj).2
      rw [card_erase_of_mem hi, four, smul_eq_mul] at s2
      have ci := cB i hi
      refine ⟨by omega, card_eq_zero.1 (by omega), i, hi, by omega, h.2 (by omega), fun j hj ji => ?_⟩
      have s3 := add_sum_erase ((gaps K n f).erase i) (fun i => #(Ins K n f i)) (mem_erase.2 ⟨ji, hj⟩)
      have s4 := card_nsmul_le_sum (((gaps K n f).erase i).erase j) (fun i => #(Ins K n f i)) 4 fun k hk => c4 k (mem_erase.1 (mem_erase.1 hk).2).2
      rw [card_erase_of_mem (mem_erase.2 ⟨ji, hj⟩), card_erase_of_mem hi, four, smul_eq_mul] at s4
      have cj := cB j hj
      rcases shapes j hj with h | h; exacts [h.2, by omega]
  have six : (Rest K n f U).Nonempty → ∀ i ∈ gaps K n f, Cyc K (Blk K n f i) 6 := fun h => by
    rcases size with k | k; exacts [k.1, absurd k.2.1 h.ne_empty]
  have st : ∀ r ∈ Rest K n f U, ∀ a, a ∉ Rest K n f U → K.Adj r a → Start K n f a := fun r hr a ha h => by
    by_contra k
    refine ha (mem_filter.2 ⟨hU _ _ h.symm, fun m => k (Or.inl m), fun i hi m => k (Or.inr ⟨i, hi, m⟩)⟩)
  have rm : ∀ r ∈ Rest K n f U, ¬Mark K r := fun r hr => (mem_filter.1 hr).2.1
  -- even walks join equal colours in a block
  have par : ∀ i ∈ gaps K n f, ∀ a ∈ Blk K n f i, ∀ b ∈ Blk K n f i, ∀ Q : K.Walk a b, (∀ v ∈ Q.support, Mark K v → v = a ∨ v = b) → ∀ P : K.Walk a b, (∀ v ∈ P.support, v ∈ Blk K n f i) →
      Q.length % 2 = P.length % 2 := fun i hi a ha b hb Q q P p => by
    obtain ⟨m, M, hm⟩ := out i hi
    exact M.even Q P (fun h => by rcases q m h M with rfl | rfl; exacts [hm ha, hm hb]) fun h => hm (p m h)
  refine ⟨four, size, fun i hi j hj ij v h1 h2 => ?_, fun v w h => ?_, fun r hr a b ha hb h1 h2 => ?_, fun r hr r' hr' h a b ha hb h1 h2 => ?_, fun p hp => ?_⟩
  · by_contra m
    have z : ∀ i ∈ gaps K n f, v ∈ Blk K n f i → v ∈ Ins K n f i := fun i hi h => by
      rcases mem_insert.1 h with h | h
      · exact absurd (h ▸ (gap_spec hi).2.1) m
      · exact (mem_insert.1 h).resolve_left fun h => m (h ▸ mark_nxt R m0 (gap_spec hi).1)
    exact Finset.disjoint_left.1 (dj i hi j hj ij) (z i hi h1) (z j hj h2)
  · by_cases hv : v ∈ Rest K n f U
    · exact Or.inr (Or.inr (Or.inl hv))
    by_cases hw : w ∈ Rest K n f U
    · exact Or.inr (Or.inr (Or.inr hw))
    have s : ∀ v w, v ∉ Rest K n f U → K.Adj v w → Start K n f v := fun v w hv h => by
      by_contra k
      exact hv (mem_filter.2 ⟨hU _ _ h, fun m => k (Or.inl m), fun i hi m => k (Or.inr ⟨i, hi, m⟩)⟩)
    rcases bridge R m0 two h.ne (s v w hv h) (s w v hw h.symm) (.cons h .nil) (fun z hz _ => by simpa using hz) with k | k
    exacts [Or.inl k, Or.inr (Or.inl k)]
  · by_contra ab
    have qq : ∀ v ∈ (Walk.cons h1.symm (.cons h2 .nil) : K.Walk a b).support, Mark K v → v = a ∨ v = b := fun v hv m => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h; exacts [Or.inl h, absurd (h ▸ m) (rm r hr), Or.inr h]
    rcases bridge R m0 two ab (st r hr a ha h1) (st r hr b hb h2) _ qq with ⟨i, hi, k1, k2⟩ | c
    · obtain ⟨g', inj, mem, adj⟩ := six ⟨r, hr⟩ i hi
      obtain ⟨s, rfl⟩ := (mem a).1 k1; obtain ⟨t, rfl⟩ := (mem b).1 k2
      have rn : ∀ k, g' k ≠ r := fun k e => by
        have := (mem r).2 ⟨k, e⟩
        rcases mem_insert.1 this with h | h
        · exact rm r hr (h ▸ (gap_spec hi).2.1)
        · rcases mem_insert.1 h with h | h
          · exact rm r hr (h ▸ mark_nxt R m0 (gap_spec hi).1)
          · exact (mem_filter.1 hr).2.2 i hi h
      -- a common neighbour on the cycle, or an odd path
      have cs : ∀ s t : Fin 6, s ≠ t → (∃ k, (k = s + 1 ∨ s = k + 1) ∧ (t = k + 1 ∨ k = t + 1)) ∨ (t = s + 1 ∨ s = t + 1) ∨ (t = s + 1 + 1 + 1) := by decide
      rcases cs s t fun e => ab (e ▸ rfl) with ⟨k, e1, e2⟩ | e | e
      · exact g.sq (g' s) (g' k) (g' t) r ab (rn k) ((adj _ _).2 e1) ((adj _ _).2 e2) h2.symm h1
      · exact g.tri r _ _ h1 ((adj _ _).2 e) h2
      · subst e
        have x1 := (adj s (s + 1)).2 (Or.inl rfl); have x2 := (adj (s + 1) (s + 1 + 1)).2 (Or.inl rfl); have x3 := (adj (s + 1 + 1) (s + 1 + 1 + 1)).2 (Or.inl rfl)
        have := par i hi _ k1 _ k2 _ qq (.cons x1 (.cons x2 (.cons x3 .nil))) fun v hv => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> exact (mem _).2 ⟨_, rfl⟩
        simp at this
    · exact g.tri r a b h1 c.1 h2
  · have ab : a ≠ b := fun e => g.tri r r' a h (e ▸ h2) h1
    have ar' : a ≠ r' := fun e => ha (e ▸ hr')
    have rb : r ≠ b := fun e => hb (e ▸ hr)
    have qq : ∀ v ∈ (Walk.cons h1.symm (.cons h (.cons h2 .nil)) : K.Walk a b).support, Mark K v → v = a ∨ v = b := fun v hv m => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h | h | h; exacts [Or.inl h, absurd (h ▸ m) (rm r hr), absurd (h ▸ m) (rm r' hr'), Or.inr h]
    rcases bridge R m0 two ab (st r hr a ha h1) (st r' hr' b hb h2) _ qq with ⟨i, hi, k1, k2⟩ | c
    · obtain ⟨g', inj, mem, adj⟩ := six ⟨r, hr⟩ i hi
      refine ⟨i, hi, g', inj, mem, adj, ?_⟩
      obtain ⟨s, rfl⟩ := (mem a).1 k1; obtain ⟨t, rfl⟩ := (mem b).1 k2
      have cs : ∀ s t : Fin 6, s ≠ t → (∃ k, (k = s + 1 ∨ s = k + 1) ∧ (t = k + 1 ∨ k = t + 1)) ∨ (t = s + 1 ∨ s = t + 1) ∨ (t = s + 3) := by decide
      rcases cs s t fun e => ab (e ▸ rfl) with ⟨k, e1, e2⟩ | e | e
      · have := par i hi _ k1 _ k2 _ qq (.cons ((adj _ _).2 e1) (.cons ((adj _ _).2 e2) .nil)) fun v hv => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> exact (mem _).2 ⟨_, rfl⟩
        simp at this
      · exact (g.sq _ _ _ _ ar' rb h1.symm h h2 ((adj _ _).2 e).symm).elim
      · exact ⟨s, rfl, by rw [e]⟩
    · exact (g.sq _ _ _ _ ar' rb h1.symm h h2 c.1.symm).elim
  · have s := sum_next R m0
    have spl := sum_filter_add_sum_filter_not (places K n f) (fun i => ¬Common K (f i) (f (i + 1))) (fun i => nxt K n f i - i)
    have spc := card_filter_add_card_filter_not (s := places K n f) (fun i => ¬Common K (f i) (f (i + 1)))
    have ones : ∑ i ∈ places K n f with ¬¬Common K (f i) (f (i + 1)), (nxt K n f i - i) = #{i ∈ places K n f | ¬¬Common K (f i) (f (i + 1))} := by
      rw [card_eq_sum_ones]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      have h2 := not_not.1 h2
      obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) (mem_range.1 (mem_filter.1 h1).1)
      have : nxt K n f i = i + 1 := by by_contra k; exact a4 (i + 1) (by omega) (by omega) h2.symm.mark
      omega
    rw [ones, s] at spl
    have spl : ∑ i ∈ gaps K n f, (nxt K n f i - i) + #{i ∈ places K n f | ¬¬Common K (f i) (f (i + 1))} = n := spl
    have spc : #(gaps K n f) + #{i ∈ places K n f | ¬¬Common K (f i) (f (i + 1))} = #(places K n f) := spc
    have mm : (∑ i ∈ gaps K n f, (p i).length) % 2 = (∑ i ∈ gaps K n f, (nxt K n f i - i)) % 2 := by
      rw [sum_nat_mod, sum_nat_mod (gaps K n f) 2 fun i => nxt K n f i - i]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hn, mi, -⟩ := gap_spec hi
      obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hn
      obtain ⟨P, p1, p2, -⟩ := R.arc a1.le a2
      rw [← p1]
      refine (par i hi _ (left_mem i) _ (right_mem i) P (fun v hv m => ?_) (p i) (hp i hi)).symm
      obtain ⟨k, k1, k2, e⟩ := p2 v hv
      rcases k1.eq_or_lt with rfl | k1
      · exact Or.inl e.symm
      rcases k2.eq_or_lt with rfl | k2
      · exact Or.inr e.symm
      · exact absurd (e ▸ m) (a4 k k1 k2)
    have := R.odd
    omega

end FourGapGraphs
