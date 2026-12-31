import SixPaths.Rings

/-! # Section 3: how the cycles P and Q can overlap, and the number of different odd cycles -/

namespace SixPaths

variable {V : Type*} {G : SimpleGraph V} {v : V} {l : V → Fin 3} {i j : Fin 3} {k : ℕ} {a b : ℕ → V} {F : ℕ → Finset V}
  {k' : ℕ} {a' b' : ℕ → V} {F' : ℕ → Finset V} {h h' : V}

namespace PathP

/-- The points `1, ..., 2 k` of `P`: not `v`, and the label is `i` at odd places and `j` at even ones. -/
theorem labels (H : PathP G v l i j k a b F) {m : ℕ} (h0 : 0 < m) (hm : m < 2 * k + 1) :
    cycP v k a b m ≠ v ∧ l (cycP v k a b m) = if m % 2 = 1 then i else j := by
  rcases casesP hm.le with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl
  · omega
  · rw [cycP_a hq]; exact ⟨(H.inA q hq).1.1, by rw [ite_eq_left (by omega)]; exact (H.inA q hq).1.2⟩
  · rw [cycP_b hq]; exact ⟨(H.inB q hq).1.1, by rw [ite_eq_right (by omega)]; exact (H.inB q hq).1.2⟩
  · omega

/-- At even places off `v` the next edge of `P` is a pair in a base. -/
theorem even_base (H : PathP G v l i j k a b F) {m : ℕ} (h0 : 0 < m) (hm : m < 2 * k) (he : m % 2 = 0) :
    ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t := by
  rcases casesP (show m ≤ 2 * k + 1 by omega) with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | rfl
  · omega
  · omega
  · have c : q + 1 < k := by omega
    refine ⟨F (q + 1), H.base _ (by omega), ?_, ?_⟩
    · rw [cycP_b hq]; exact (H.inB q hq).2
    · rw [show 2 * q + 2 + 1 = 2 * (q + 1) + 1 by ring, cycP_a c]; exact (H.inA _ c).2
  · omega

/-- The two edges of `P` at `v` are in bases. -/
theorem at_v (H : PathP G v l i j k a b F) (hl : ProperOff G v l) {m : ℕ} (hm : m = 0 ∨ m = 2 * k) :
    ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t := by
  have pp := H.pos
  rcases hm with rfl | rfl
  · refine ⟨F 0, H.base 0 (by omega), by rw [cycP_zero]; exact H.start_mem hl, ?_⟩
    rw [show 0 + 1 = 2 * 0 + 1 by rfl, cycP_a pp]; exact (H.inA 0 pp).2
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    refine ⟨F (q + 1), H.base _ le_rfl, ?_, by rw [cycP_end]; exact H.stop_mem hl⟩
    rw [show 2 * (q + 1) = 2 * q + 2 by ring, cycP_b (by omega)]; exact (H.inB q (by omega)).2

end PathP

/-- **A common edge of `P` and `Q` off `v`**: if both cycles go through it in the same direction (both start from `v` towards the label `i`),
it is in a base. -/
theorem overlap_same (H : PathP G v l i j k a b F) (H' : PathQ G v l i j k' a' b' F' h h') (hij : i ≠ j) {m m' : ℕ} (h0 : 0 < m) (hm : m < 2 * k)
    (h0' : 0 < m') (hm' : m' < 2 * k' + 2) (e : cycP v k a b m = cycQ v h h' k' a' b' m')
    (e' : cycP v k a b (m + 1) = cycQ v h h' k' a' b' (m' + 1)) : ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t := by
  by_cases c : m % 2 = 0
  · exact H.even_base h0 hm c
  · have h1 := (H.labels h0 (by omega)).2
    have h2 := (H'.labels h0' (by omega)).2
    rw [e, h2] at h1
    have : m' % 2 = 1 := by
      by_contra q
      rw [ite_eq_right q, ite_eq_left (by omega)] at h1; exact hij h1.symm
    rw [e, e']; exact (H'.next hij h0' hm').2 this

/-- **A common edge in no base is travelled in opposite directions.** -/
theorem overlap_opposite (H : PathP G v l i j k a b F) (H' : PathQ G v l i j k' a' b' F' h h') (hij : i ≠ j) {m m' : ℕ} (h0 : 0 < m)
    (hm : m < 2 * k) (h0' : 0 < m') (hm' : m' < 2 * k' + 2)
    (e : s(cycP v k a b m, cycP v k a b (m + 1)) = s(cycQ v h h' k' a' b' m', cycQ v h h' k' a' b' (m' + 1)))
    (hn : ¬∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t) :
    cycP v k a b m = cycQ v h h' k' a' b' (m' + 1) ∧ cycP v k a b (m + 1) = cycQ v h h' k' a' b' m' := by
  rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | e
  · exact (hn (overlap_same H H' hij h0 hm h0' hm' e1 e2)).elim
  · exact e

/-- **If the two cycles for `i`, `j` have the same edges, they are the same, every edge is in a base and every point of the ring is shared.** -/
theorem coincide (H : PathP G v l i j k a b F) (H' : PathQ G v l i j k' a' b' F' h h') (hG : NoSquare G) (hl : ProperOff G v l) (hij : i ≠ j)
    (e : cycleEdges (2 * k + 1) (cycP v k a b) = cycleEdges (2 * k' + 3) (cycQ v h h' k' a' b')) :
    (∀ m < 2 * k + 1, cycP v k a b m = cycQ v h h' k' a' b' m) ∧
      (∀ m < 2 * k + 1, ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t) ∧ ∀ m < 2 * k + 1, Shared G (cycP v k a b m) := by
  have cP := H.cycle hG hl hij
  have cQ := H'.cycle hij
  have k2 := H.two_le hG hl
  have big : ∀ m, 2 * k' + 3 ≤ m → cycQ v h h' k' a' b' m = v := fun m hm => by unfold cycQ; rw [ite_eq_left (by omega)]
  have same : ∀ m, m ≤ 2 * k → cycP v k a b m = cycQ v h h' k' a' b' m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases m with _ | m
      · rw [cycP_zero, cycQ_zero]
      have im := ih m (by omega) (by omega)
      have hv := H.labels (m := m + 1) (by omega) (by omega)
      obtain ⟨m', hm', q⟩ : s(cycP v k a b m, cycP v k a b (m + 1)) ∈ cycleEdges (2 * k' + 3) (cycQ v h h' k' a' b') :=
        e ▸ ⟨m, by omega, rfl⟩
      rcases Nat.eq_zero_or_pos m with rfl | h0
      · -- the first edge
        rw [cycP_zero] at q
        rcases Sym2.eq_iff.1 q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · by_cases c : m' = 0
          · subst c; exact q2
          · exact ((H'.labels (by omega) hm').1 q1.symm).elim
        · by_cases c : m' = 2 * k' + 2
          · subst c
            have h2 := (H'.labels (m := 2 * k' + 2) (by omega) (by omega)).2
            rw [← q2, hv.2, ite_eq_left (by omega), ite_eq_right (by omega)] at h2
            exact (hij h2).elim
          · exact ((H'.labels (m := m' + 1) (by omega) (by omega)).1 q1.symm).elim
      · have hv' := H.labels h0 (by omega)
        have hmQ : m < 2 * k' + 3 := by
          by_contra c; exact hv'.1 (im.trans (big m (by omega)))
        rcases Sym2.eq_iff.1 q with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · have := cQ.inj m hmQ m' hm' (im.symm.trans q1)
          rw [q2, this]
        · by_cases c : m' + 1 = 2 * k' + 3
          · rw [c, cycQ_end] at q1; exact (hv'.1 q1).elim
          · have := cQ.inj m hmQ (m' + 1) (by omega) (im.symm.trans q1)
            have := ih m' (by omega) (by omega)
            have := cP.inj (m + 1) (by omega) m' (by omega) (q2.trans this.symm)
            omega
  have hb : ∀ m < 2 * k + 1, ∃ t ∈ allBases G, cycP v k a b m ∈ t ∧ cycP v k a b (m + 1) ∈ t := by
    intro m hm
    by_cases c : m = 0 ∨ m = 2 * k
    · exact H.at_v hl c
    have hmQ : m + 1 < 2 * k' + 3 := by
      by_contra q; exact (H.labels (m := m + 1) (by omega) (by omega)).1 ((same (m + 1) (by omega)).trans (big _ (by omega)))
    exact overlap_same H H' hij (by omega) (by omega) (by omega) (by omega) (same m (by omega)) (same (m + 1) (by omega))
  exact ⟨fun m hm => same m (by omega), hb, (H.ring hG hl hij).shared hb⟩

/-! ### The bases at `v` and the horizontals -/

/-- `u` is a mate of `v` with label `i` in a base that misses the label `j`. -/
def IsMate (G : SimpleGraph V) (v : V) (l : V → Fin 3) (i j : Fin 3) (u : V) : Prop :=
  u ≠ v ∧ l u = i ∧ ∃ t ∈ allBases G, v ∈ t ∧ u ∈ t ∧ ∀ w ∈ t, w ≠ v → l w ≠ j

theorem fin3_missing : ∀ {p q j j' : Fin 3}, p ≠ q → p ≠ j → q ≠ j → p ≠ j' → q ≠ j' → j = j' := by decide

/-- **A mate determines its label and the missing label.** -/
theorem IsMate.unique (hG : NoSquare G) (hl : ProperOff G v l) {i j i' j' : Fin 3} {u : V} (h : IsMate G v l i j u) (h' : IsMate G v l i' j' u) :
    i = i' ∧ j = j' := by
  obtain ⟨n, e, t, ht, hv, hu, hj⟩ := h
  obtain ⟨-, e', t', ht', hv', hu', hj'⟩ := h'
  obtain rfl := hG.common ht ht' n.symm hv hu hv' hu'
  obtain ⟨p, q, hp, hq, h1, h2, h3, -⟩ := hl.mates ht hv
  exact ⟨e.symm.trans e', fin3_missing h3 (hj p hp h1) (hj q hq h2) (hj' p hp h1) (hj' q hq h2)⟩

theorem PathP.mates (H : PathP G v l i j k a b F) (hl : ProperOff G v l) : IsMate G v l i j (a 0) ∧ IsMate G v l j i (b (k - 1)) := by
  have pp := H.pos
  have q := H.inB (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at q
  exact ⟨⟨(H.inA 0 pp).1.1, (H.inA 0 pp).1.2, F 0, H.base 0 (by omega), H.start_mem hl, (H.inA 0 pp).2, fun w hw n e => H.first w hw ⟨n, e⟩⟩,
    q.1.1, q.1.2, F k, H.base k le_rfl, H.stop_mem hl, q.2, fun w hw n e => H.last w hw ⟨n, e⟩⟩

theorem other_label : ∀ p : Fin 3, p + 1 ≠ p ∧ p + 1 ≠ p + 2 := by decide

/-- **The bases at `v` miss all three labels**: three different bases contain `v`. -/
theorem three_at_v (hu : Uncolourable G (allBases G)) (hl : ProperOff G v l) :
    ∃ t : Fin 3 → Finset V, Function.Injective t ∧ ∀ p, t p ∈ allBases G ∧ v ∈ t p ∧ ∀ w ∈ t p, w ≠ v → l w ≠ p := by
  have h : ∀ p : Fin 3, ∃ t ∈ allBases G, v ∈ t ∧ ∀ w ∈ t, w ≠ v → l w ≠ p := fun p => by
    obtain ⟨k, a, b, F, H⟩ := exists_P hu hl (other_label p).1
    exact ⟨F 0, H.base 0 (by omega), H.start_mem hl, fun w hw n e => H.first w hw ⟨n, e⟩⟩
  choose t ht hv hw using h
  refine ⟨t, fun p q e => ?_, fun p => ⟨ht p, hv p, hw p⟩⟩
  obtain ⟨y, z, hy, hz, h1, h2, h3, -⟩ := hl.mates (ht p) (hv p)
  exact fin3_missing h3 (hw p y hy h1) (hw p z hz h2) (hw q y (e ▸ hy) h1) (hw q z (e ▸ hz) h2)

/-- **The bases without `v` that contain a horizontal use all three horizontal labels**: there are at least three of them. -/
theorem three_off_v (hG : NoSquare G) (hu : Uncolourable G (allBases G)) (hl : ProperOff G v l) :
    ∃ t : Fin 3 → Finset V, Function.Injective t ∧ ∀ p, t p ∈ basesOff G v ∧ ∃ w ∈ t p, G.Adj v w ∧ l w = p := by
  have h : ∀ p : Fin 3, ∃ t ∈ basesOff G v, ∃ w ∈ t, G.Adj v w ∧ l w = p := fun p => by
    obtain ⟨k, a, b, F, h, h', H⟩ := exists_Q hG hu hl (other_label p).1.symm
    exact ⟨F 0, H.path.base 0 (by omega), h, H.start.2.2, H.start.1, H.start.2.1⟩
  choose t ht w hw ho e using h
  refine ⟨t, fun p q et => ?_, fun p => ⟨ht p, w p, hw p, ho p, e p⟩⟩
  rw [← e p, ← e q, hG.one_horizontal (ht p) (hw p) (et ▸ hw q) (ho p) (ho q)]

/-! ### Counting cycles -/

theorem edge_off (n : ℕ) (c : ℕ → V) (h2 : 2 < n) (hc : ∀ m, 0 < m → m < n → c m ≠ v ∧ l (c m) = if m % 2 = 1 then i else j) {e : Sym2 V}
    (cy : c n = v) (c0 : c 0 = v) (he : e ∈ cycleEdges n c) (hv : v ∉ e) : e.map l = s(i, j) := by
  obtain ⟨m, hm, rfl⟩ := he
  have h0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hv (by rw [c0]; simp))
  have h1 : m + 1 < n := by
    by_contra q; obtain rfl : n = m + 1 := by omega
    exact hv (by rw [cy]; simp)
  rw [Sym2.map_mk, (hc m h0 hm).2, (hc (m + 1) (by omega) h1).2]
  rcases Nat.mod_two_eq_zero_or_one m with q | q
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Sym2.eq_swap]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem pair_inj : ∀ p q : Fin 3, s(p + 1, p + 2) = s(q + 1, q + 2) → p = q := by decide
theorem mate_inj : ∀ p q : Fin 3, p + 1 ≠ q + 2 ∨ p + 2 ≠ q + 1 := by decide

/-- **At least `6 - min 3 (z / 2)` different odd cycles through `v`**, where `z` is the number of shared mates of `v`; and at least six if no
odd simple ring through `v` consists of bases alone. -/
theorem count_cycles [Finite V] (hG : NoSquare G) (hu : Uncolourable G (allBases G)) (hl : ProperOff G v l) :
    6 - min 3 ((sharedMates G v).ncard / 2) ≤ (oddCycles G v).ncard ∧
      ((¬∃ n c, IsSimpleRing G n c ∧ Odd n ∧ c 0 = v ∧ ∀ m < n, ∃ t ∈ allBases G, c m ∈ t ∧ c (m + 1) ∈ t) → 6 ≤ (oddCycles G v).ncard) := by
  classical
  have ne := fun p : Fin 3 => (other_label p).2
  choose k a b F HP using fun p : Fin 3 => exists_P hu hl (ne p)
  choose k' a' b' F' h h' HQ using fun p : Fin 3 => exists_Q hG hu hl (ne p)
  let S : Fin 3 ⊕ Fin 3 → Set (Sym2 V) := Sum.elim (fun p => cycleEdges (2 * k p + 1) (cycP v (k p) (a p) (b p)))
    fun p => cycleEdges (2 * k' p + 3) (cycQ v (h p) (h' p) (k' p) (a' p) (b' p))
  let r : Fin 3 ⊕ Fin 3 → Fin 3 := Sum.elim id id
  have mem : ∀ q, S q ∈ oddCycles G v := by
    rintro (p | p)
    · exact ⟨_, _, (HP p).cycle hG hl (ne p), ⟨k p, rfl⟩, cycP_zero, rfl⟩
    · exact ⟨_, _, (HQ p).cycle (ne p), ⟨k' p + 1, by ring⟩, cycQ_zero, rfl⟩
  have lab : ∀ q, ∀ e ∈ S q, v ∉ e → e.map l = s(r q + 1, r q + 2) := by
    rintro (p | p) e he hv
    · have := (HP p).pos
      exact edge_off _ _ (by omega) (fun m h1 h2 => (HP p).labels h1 h2) cycP_end cycP_zero he hv
    · exact edge_off _ _ (by omega) (fun m h1 h2 => (HQ p).labels h1 h2) cycQ_end cycQ_zero he hv
  have some : ∀ q, ∃ e ∈ S q, v ∉ e := by
    rintro (p | p)
    · have := (HP p).pos
      refine ⟨_, ⟨1, by omega, rfl⟩, fun hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with e | e
      · exact ((HP p).labels (m := 1) (by omega) (by omega)).1 e.symm
      · exact ((HP p).labels (m := 2) (by omega) (by omega)).1 e.symm
    · refine ⟨_, ⟨1, by omega, rfl⟩, fun hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with e | e
      · exact ((HQ p).labels (m := 1) (by omega) (by omega)).1 e.symm
      · exact ((HQ p).labels (m := 2) (by omega) (by omega)).1 e.symm
  have cross : ∀ q q', S q = S q' → r q = r q' := fun q q' e => by
    obtain ⟨x, hx, hv⟩ := some q
    exact pair_inj _ _ ((lab q x hx hv).symm.trans (lab q' x (e ▸ hx) hv))
  -- the pairs of labels for which the two cycles agree
  let C : Finset (Fin 3) := Finset.univ.filter fun p => S (.inl p) = S (.inr p)
  have c3 : C.card ≤ 3 := by simpa using Finset.card_le_univ C
  have big : 6 - C.card ≤ (oddCycles G v).ncard := by
    let f : Fin 3 ⊕ {p // p ∉ C} → Set (Sym2 V) := Sum.elim (fun p => S (.inl p)) fun p => S (.inr p.1)
    have inj : Function.Injective f := by
      rintro (p | p) (q | q) e
      · exact congrArg _ (cross (.inl p) (.inl q) e)
      · have : p = q.1 := cross (.inl p) (.inr q.1) e
        exact (q.2 (by subst this; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)).elim
      · have : p.1 = q := cross (.inr p.1) (.inl q) e
        exact (p.2 (by subst this; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.symm⟩)).elim
      · exact congrArg _ (Subtype.ext (cross (.inr p.1) (.inr q.1) e))
    have h1 := Set.ncard_le_ncard (s := Set.range f) (t := oddCycles G v) (by
      rintro _ ⟨p | p, rfl⟩
      · exact mem (.inl p)
      · exact mem (.inr p.1)) (Set.toFinite _)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at h1
    omega
  have co : ∀ p ∈ C, (∀ m < 2 * k p + 1, ∃ t ∈ allBases G, cycP v (k p) (a p) (b p) m ∈ t ∧ cycP v (k p) (a p) (b p) (m + 1) ∈ t) ∧
      ∀ m < 2 * k p + 1, Shared G (cycP v (k p) (a p) (b p) m) := fun p hp =>
    (coincide (HP p) (HQ p) hG hl (ne p) (Finset.mem_filter.1 hp).2).2
  have small : 2 * C.card ≤ (sharedMates G v).ncard := by
    let f : C × Bool → V := fun q => if q.2 then a q.1 0 else b q.1 (k q.1 - 1)
    have mt := fun p => (HP p).mates hl
    have inj : Function.Injective f := by
      rintro ⟨p, s⟩ ⟨q, t⟩ e
      cases s <;> cases t <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] at e
      · have := (mt p).2.unique hG hl (e ▸ (mt q).2)
        exact Prod.ext (Subtype.ext (add_right_cancel this.1)) rfl
      · have := (mt p).2.unique hG hl (e ▸ (mt q).1)
        rcases mate_inj p q with c | c
        · exact (c this.2).elim
        · exact (c this.1).elim
      · have := (mt p).1.unique hG hl (e ▸ (mt q).2)
        rcases mate_inj p q with c | c
        · exact (c this.1).elim
        · exact (c this.2).elim
      · have := (mt p).1.unique hG hl (e ▸ (mt q).1)
        exact Prod.ext (Subtype.ext (add_right_cancel this.1)) rfl
    have h1 := Set.ncard_le_ncard (s := Set.range f) (t := sharedMates G v) (by
      rintro _ ⟨⟨p, s⟩, rfl⟩
      have pp := (HP p).pos
      cases s
      · obtain ⟨n, -, t, ht, h1, h2, -⟩ := (mt p).2
        refine ⟨⟨t, ht, h1, h2⟩, n, ?_⟩
        have := (co p p.2).2 (2 * (k p - 1) + 2) (by omega)
        rwa [cycP_b (by omega)] at this
      · obtain ⟨n, -, t, ht, h1, h2, -⟩ := (mt p).1
        refine ⟨⟨t, ht, h1, h2⟩, n, ?_⟩
        have := (co p p.2).2 (2 * 0 + 1) (by omega)
        rwa [cycP_a (by omega)] at this) (Set.toFinite _)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_bool] at h1
    omega
  refine ⟨by omega, fun hn => ?_⟩
  have : C.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun p hp => hn ⟨_, _, (HP p).ring hG hl (ne p), ⟨k p, rfl⟩, cycP_zero, (co p hp).1⟩
  omega

end SixPaths
