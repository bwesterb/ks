import OddCycleMoves.Gaps

/-! # The inequality (1) of section 3 -/

open scoped Classical
open SimpleGraph Finset

namespace OddCycleMoves

variable {W : Type} [Fintype W] {K : SimpleGraph W}

/-- The direct paths from `u` to `w` with the parity `q`, as a graph. -/
def Seg (K : SimpleGraph W) (u w : W) (q : ℕ) : SimpleGraph W where
  Adj a b := ∃ p : K.Walk u w, Direct K p ∧ p.length % 2 = q ∧ s(a, b) ∈ p.edges
  symm := ⟨fun _ _ ⟨p, h1, h2, h3⟩ => ⟨p, h1, h2, Sym2.eq_swap ▸ h3⟩⟩
  loopless := ⟨fun _ ⟨p, _, _, h⟩ => (p.adj_of_mem_edges h).ne rfl⟩

theorem Seg.le (u w : W) (q : ℕ) : Seg K u w q ≤ K := fun _ _ ⟨p, _, _, h⟩ => p.adj_of_mem_edges h

theorem Seg.mem {u w a b : W} {q : ℕ} (h : (Seg K u w q).Adj a b) : a = u ∨ a = w ∨ Inner K u w q a := by
  obtain ⟨p, d, e, m⟩ := h
  have ha := p.fst_mem_support_of_mem_edges m
  by_cases k : Mark K a
  · rcases d.2 a ha k with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · exact Or.inr (Or.inr ⟨k, p, d, e, ha⟩)

/-- It is bipartite. -/
theorem Seg.two {u w : W} {q : ℕ} (uw : u ≠ w) (mw : Mark K w) : Two (Seg K u w q) := by
  obtain ⟨c, o⟩ := (mark_iff w).1 mw
  let d : Bool := if q = 0 then c u else !c u
  have last : ∀ a, (Seg K u w q).Adj a w → c a ≠ d := by
    rintro a ⟨p, ⟨hp, -⟩, hq, m⟩
    have nn : ¬p.Nil := fun h => uw h.eq
    have e := hp.eq_penultimate_of_mem_edges (Sym2.eq_swap ▸ m)
    subst e
    have av : w ∉ p.dropLast.support := fun h => by
      have nd := hp.support_nodup
      rw [← Walk.support_dropLast_concat nn] at nd
      exact (List.nodup_append'.1 nd).2.2 h (by simp)
    have par := o.parity p.dropLast av
    have len : p.dropLast.length + 1 = p.length := Walk.length_dropLast_add_one nn
    have hq' : (p.dropLast.length % 2 + 1) % 2 = q := by omega
    rw [par] at hq'
    simp only [d]
    rw [← hq']
    cases c u <;> cases c p.penultimate <;> decide
  refine ⟨fun v => if v = w then d else c v, fun a b h => ?_⟩
  show (if a = w then d else c a) ≠ if b = w then d else c b
  by_cases aw : a = w
  · subst aw
    have bw := h.ne.symm
    rw [if_pos rfl, if_neg bw]; exact (last b h.symm).symm
  · by_cases bw : b = w
    · subst bw
      rw [if_pos rfl, if_neg aw]; exact last a h
    · rw [if_neg aw, if_neg bw]; exact o a b (Seg.le _ _ _ h) aw bw

/-- **With at most three further vertices it is a forest.** -/
theorem Seg.acyclic (g : Girth K) {u w : W} {q : ℕ} (uw : u ≠ w) (mw : Mark K w) (few : #{y | Inner K u w q y} ≤ 3) : (Seg K u w q).IsAcyclic := by
  intro v C hC
  have ev := two_iff.1 (Seg.two uw mw) v C hC
  rw [Nat.not_odd_iff] at ev
  have sub : C.support.tail.toFinset ⊆ insert u (insert w ({y | Inner K u w q y} : Finset W)) := by
    intro y hy
    have hy := List.mem_of_mem_tail (List.mem_toFinset.1 hy)
    obtain ⟨e, he, ye⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hC.not_nil).1 hy
    induction e using Sym2.ind with
    | _ a b =>
      have ad := C.adj_of_mem_edges he
      have : y = u ∨ y = w ∨ Inner K u w q y := by
        rcases Sym2.mem_iff.1 ye with rfl | rfl
        exacts [Seg.mem ad, Seg.mem ad.symm]
      simpa using this
  have c1 := card_le_card sub
  rw [List.toFinset_card_of_nodup hC.support_nodup, List.length_tail, Walk.length_support, Nat.add_sub_cancel] at c1
  have c2 := (card_insert_le u (insert w ({y | Inner K u w q y} : Finset W))).trans (Nat.add_le_add_right (card_insert_le w _) 1)
  have c3 := hC.three_le_length
  have l4 : C.length = 4 := by omega
  have ad : ∀ i < C.length, K.Adj (C.getVert i) (C.getVert (i + 1)) := fun i hi => Seg.le _ _ _ (C.adj_getVert_succ hi)
  have inj := hC.getVert_injOn'
  refine g.sq (C.getVert 0) (C.getVert 1) (C.getVert 2) (C.getVert 3) (fun e => ?_) (fun e => ?_) (ad 0 (by omega)) (ad 1 (by omega)) (ad 2 (by omega)) ?_
  · have := inj (by simp) (by simp; omega) e; omega
  · have := inj (by simp; omega) (by simp; omega) e; omega
  · have := ad 3 (by omega)
    have e : C.getVert (3 + 1) = C.getVert 0 := by rw [show 3 + 1 = C.length by omega]; simp
    rwa [e] at this

/-- **A gap that is not one common edge has at least four further vertices**: `P` is the arc, and some odd cycle misses an edge of it. -/
theorem four_inner (g : Girth K) {u w : W} (uw : u ≠ w) (mu : Mark K u) (mw : Mark K w) {P : K.Walk u w} (dP : Direct K P) {s : W} {C : K.Walk s s} (hC : C.IsCycle) (odd : Odd C.length)
    {e : Sym2 W} (eP : e ∈ P.edges) (eC : e ∉ C.edges) : 4 ≤ #{y | Inner K u w (P.length % 2) y} := by
  by_contra few
  have ac := Seg.acyclic g uw mw (q := P.length % 2) (by omega)
  obtain ⟨a, b, ha, hb, len, meet, ea, eb⟩ := split hC (mu s C hC odd) (mw s C hC odd) uw
  rw [Nat.odd_iff] at odd
  -- a direct path of the right parity that misses the edge
  obtain ⟨B, dB, hB, neB⟩ : ∃ B : K.Walk u w, Direct K B ∧ B.length % 2 = P.length % 2 ∧ e ∉ B.edges := by
    have main : ∀ (B B' : K.Walk u w), B.IsPath → (B.length + B'.length) % 2 = 1 → (∀ v ∈ B.support, v ∈ B'.support → v = u ∨ v = w) → B.length % 2 = P.length % 2 → Direct K B := by
      intro B B' hp o m h
      refine ⟨hp, fun v hv mv => ?_⟩
      obtain ⟨r, Q, q1, q2, -, q4⟩ := odd_cycle _ (P.append B'.reverse) rfl (by rw [Nat.odd_iff, Walk.length_append, Walk.length_reverse]; omega)
      rcases (Walk.mem_support_append_iff _ _).1 (q4 v (mv r Q q1 q2)) with k | k
      · exact dP.2 v k mv
      · rw [Walk.support_reverse, List.mem_reverse] at k; exact m v hv k
    have m' : ∀ v ∈ b.reverse.support, v ∈ a.support → v = u ∨ v = w := fun v h1 h2 => meet v h2 (by simpa using h1)
    have m'' : ∀ v ∈ a.support, v ∈ b.reverse.support → v = u ∨ v = w := fun v h1 h2 => meet v h1 (by simpa using h2)
    by_cases par : a.length % 2 = P.length % 2
    · exact ⟨a, main a b.reverse ha (by rw [Walk.length_reverse]; omega) m'' par, par, fun h => eC (ea e h)⟩
    · have par' : b.reverse.length % 2 = P.length % 2 := by rw [Walk.length_reverse]; omega
      exact ⟨b.reverse, main b.reverse a hb.reverse (by rw [Walk.length_reverse]; omega) m' par', par', fun h => eC (eb e (by simpa using h))⟩
  have tr : ∀ p : K.Walk u w, Direct K p → p.length % 2 = P.length % 2 → ∀ e ∈ p.edges, e ∈ (Seg K u w (P.length % 2)).edgeSet := fun p d h e he => by
    induction e using Sym2.ind with
    | _ x y => exact ⟨p, d, h, he⟩
  have := ac.path_unique ⟨P.transfer _ (tr P dP rfl), dP.1.transfer _⟩ ⟨B.transfer _ (tr B dB hB), dB.1.transfer _⟩
  have eq := congrArg (fun p => p.1.edges) this
  simp only [Walk.edges_transfer] at eq
  exact neB (eq ▸ eP)

/-! ### The gaps of the cycle -/

variable {n : ℕ} {f : ℕ → W}

/-- The next mark after the place `i`, or `n`. -/
noncomputable def nxt (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (i : ℕ) : ℕ := if h : ∃ j, i < j ∧ (j = n ∨ Mark K (f j)) then Nat.find h else n

theorem nxt_spec {i : ℕ} (hi : i < n) : i < nxt K n f i ∧ nxt K n f i ≤ n ∧ (nxt K n f i = n ∨ Mark K (f (nxt K n f i))) ∧ ∀ j, i < j → j < nxt K n f i → ¬Mark K (f j) := by
  have h : ∃ j, i < j ∧ (j = n ∨ Mark K (f j)) := ⟨n, hi, Or.inl rfl⟩
  unfold nxt; rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1, Nat.find_le ⟨hi, Or.inl rfl⟩, (Nat.find_spec h).2, fun j h1 h2 m => Nat.find_min h h2 ⟨h1, Or.inr m⟩⟩

/-- The places of the marks. -/
noncomputable def places (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) : Finset ℕ := {i ∈ range n | Mark K (f i)}

/-- The places of the marks where no move to the next mark starts: **the gaps counted in `g`**. -/
noncomputable def gaps (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) : Finset ℕ := {i ∈ places K n f | ¬Common K (f i) (f (i + 1))}

theorem card_places (R : Ring K n f) : #(places K n f) = #{v | Mark K v} := by
  refine card_bij (fun i _ => f i) (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩) (fun i hi j hj e => ?_) fun v hv => ?_
  · exact R.inj i (mem_range.1 (mem_filter.1 hi).1) j (mem_range.1 (mem_filter.1 hj).1) e
  · obtain ⟨i, hi, e⟩ := R.marks v (mem_filter.1 hv).2
    exact ⟨i, mem_filter.2 ⟨mem_range.2 hi, e ▸ (mem_filter.1 hv).2⟩, e⟩

/-- **The inequality (1)**, with the gaps of any odd cycle whose place 0 is a mark; `U` contains every vertex that has a neighbour. -/
theorem gaps_le (g : Girth K) (R : Ring K n f) (m0 : Mark K (f 0)) (U : Finset W) (hU : ∀ v w, K.Adj v w → v ∈ U) : #{v | Mark K v} + 4 * #(gaps K n f) ≤ #U := by
  have onU : ∀ i < n, f i ∈ U := fun i hi => hU _ _ (R.adj i hi)
  have mU : ({v | Mark K v} : Finset W) ⊆ U := fun v hv => by
    obtain ⟨i, hi, e⟩ := R.marks v (mem_filter.1 hv).2
    exact e ▸ onU i hi
  rw [← card_places R] at *
  by_cases one : #(places K n f) ≤ 1
  · -- one mark: the cycle has at least five vertices
    have g1 : #(gaps K n f) ≤ 1 := (card_le_card (filter_subset _ _)).trans one
    have n5 : 5 ≤ n := by
      have := R.odd; have := R.three
      by_contra k
      obtain rfl : n = 3 := by omega
      have a := R.adj 2 (by omega)
      rw [show 2 + 1 = 3 from rfl, R.close] at a
      exact g.tri _ _ _ (R.adj 0 (by omega)) (R.adj 1 (by omega)) a.symm
    have : #((range n).image f) ≤ #U := card_le_card fun v hv => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; exact onU i (mem_range.1 hi)
    rw [card_image_of_injOn fun i hi j hj e => R.inj i (mem_range.1 hi) j (mem_range.1 hj) e, card_range] at this
    omega
  · let S : ℕ → Finset W := fun i => {y | Inner K (f i) (f (nxt K n f i)) ((nxt K n f i - i) % 2) y}
    have pl : ∀ i ∈ gaps K n f, i < n ∧ Mark K (f i) ∧ ¬Common K (f i) (f (i + 1)) := fun i hi =>
      ⟨mem_range.1 (mem_filter.1 (mem_filter.1 hi).1).1, (mem_filter.1 (mem_filter.1 hi).1).2, (mem_filter.1 hi).2⟩
    have mn : ∀ i < n, Mark K (f (nxt K n f i)) := fun i hi => by
      rcases (nxt_spec (K := K) (f := f) hi).2.2.1 with e | m
      · rw [e, R.close]; exact m0
      · exact m
    have ne : ∀ i < n, Mark K (f i) → f i ≠ f (nxt K n f i) := by
      intro i hi mi e
      obtain ⟨h1, h2, h3, h4⟩ := nxt_spec (K := K) (f := f) hi
      rcases h2.lt_or_eq with h | h
      · have := R.inj _ hi _ h e; omega
      · rw [h, R.close] at e
        have i0 := R.inj _ hi 0 (by omega) e
        subst i0
        refine one (card_le_one.2 fun a ha b hb => ?_)
        have z : ∀ a ∈ places K n f, a = 0 := fun a ha => by
          by_contra q
          have ha := mem_filter.1 ha
          exact h4 a (by omega) (by rw [h]; exact mem_range.1 ha.1) ha.2
        rw [z a ha, z b hb]
    have four : ∀ i ∈ gaps K n f, 4 ≤ #(S i) := by
      intro i hi
      obtain ⟨hi, mi, nc⟩ := pl i hi
      obtain ⟨h1, h2, h3, h4⟩ := nxt_spec (K := K) (f := f) hi
      obtain ⟨P, p1, p2, p3, p4⟩ := R.arc h1.le h2
      have dP : Direct K P := by
        refine ⟨p4 fun ⟨a, b⟩ => ne i hi mi (by rw [b, R.close, a]), fun v hv mv => ?_⟩
        obtain ⟨k, k1, k2, e⟩ := p2 v hv
        rcases k1.lt_or_eq with k1 | rfl
        · rcases k2.lt_or_eq with k2 | rfl
          · exact absurd (e ▸ mv) (h4 k k1 k2)
          · exact Or.inr e.symm
        · exact Or.inl e.symm
      have eP := p3 i le_rfl h1
      obtain ⟨s, C, hC, odd, eC⟩ : ∃ (s : W) (C : K.Walk s s), C.IsCycle ∧ Odd C.length ∧ s(f i, f (i + 1)) ∉ C.edges := by
        by_contra k
        push Not at k
        exact nc ⟨R.adj i hi, k⟩
      have := four_inner g (ne i hi mi) mi (mn i hi) dP hC odd eP eC
      rwa [p1] at this
    have disj : ∀ i ∈ gaps K n f, ∀ j ∈ gaps K n f, i < j → Disjoint (S i) (S j) := by
      intro i hi j hj ij
      obtain ⟨hi, mi, -⟩ := pl i hi
      obtain ⟨hj, mj, -⟩ := pl j hj
      obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hi
      obtain ⟨b1, b2, b3, b4⟩ := nxt_spec (K := K) (f := f) hj
      have nij : nxt K n f i ≤ j := by by_contra k; exact a4 j ij (by omega) mj
      rw [Finset.disjoint_left]
      intro y h1 h2
      obtain ⟨p, q, hp, hq, pq⟩ := (mem_filter.1 h1).2.walks (ne i hi mi) mi (mn i hi)
      obtain ⟨p', q', hp', hq', pq'⟩ := (mem_filter.1 h2).2.walks (ne j hj mj) mj (mn j hj)
      have nf : ∀ {s t}, s < n → t < n → s ≠ t → f s ≠ f t := fun hs ht st e => st (R.inj _ hs _ ht e)
      rcases nij.lt_or_eq with nij | nij
      · exact R.three_marks a1 nij hj mi (mn i hi) mj ⟨p, hp⟩ ⟨q, hq⟩ ⟨p', hp'⟩
      · rcases b2.lt_or_eq with b2 | b2
        · exact R.three_marks ij b1 b2 mi mj (mn j hj) ⟨p, hp⟩ ⟨p', hp'⟩ ⟨q', hq'⟩
        · by_cases i0 : i = 0
          · subst i0
            -- two marks: the parities differ
            have jj : f (nxt K n f 0) = f j := by rw [nij]
            have nn : f (nxt K n f j) = f 0 := by rw [b2, R.close]
            have e1 := mj.even p (q'.copy rfl nn) (fun h => nf hj hi (by omega) (hp _ h mj)) fun h => nf hj hi (by omega) ((hq' _ (by simpa using h) mj).trans nn)
            have e2 := mi.even (q.copy rfl jj) p' (fun h => nf hi hj (by omega) ((hq _ (by simpa using h) mi).trans jj)) fun h => nf hi hj (by omega) (hp' _ h mi)
            simp only [Walk.length_copy] at e1 e2
            clear_value S
            have := R.odd
            omega
          · have nn : f (nxt K n f j) = f 0 := by rw [b2, R.close]
            exact R.three_marks (Nat.pos_of_ne_zero i0) ij hj m0 mi mj ⟨q'.copy rfl nn, fun v h m => (hq' v (by simpa using h) m).trans nn⟩ ⟨p, hp⟩ ⟨p', hp'⟩
    have sub : (gaps K n f).biUnion S ⊆ U \ ({v | Mark K v} : Finset W) := by
      intro y hy
      obtain ⟨i, hi, h⟩ := mem_biUnion.1 hy
      have h := (mem_filter.1 h).2
      have nn := ne i (pl i hi).1 (pl i hi).2.1
      refine mem_sdiff.2 ⟨?_, fun k => h.1 (mem_filter.1 k).2⟩
      obtain ⟨-, p, -, -, hy⟩ := h
      obtain ⟨e, he, ye⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (p := p) fun h => nn h.eq).1 hy
      induction e using Sym2.ind with
      | _ a b =>
        have ad := p.adj_of_mem_edges he
        rcases Sym2.mem_iff.1 ye with rfl | rfl
        exacts [hU _ _ ad, hU _ _ ad.symm]
    have c := card_le_card sub
    rw [card_biUnion fun i hi j hj ij => by
      rcases Nat.lt_or_gt_of_ne ij with h | h
      exacts [disj i hi j hj h, (disj j hj i hi h).symm], card_sdiff_of_subset mU, ← card_places R] at c
    have := sum_le_sum four
    rw [sum_const, smul_eq_mul] at this
    have := card_le_card mU
    rw [← card_places R] at this
    omega

end OddCycleMoves
