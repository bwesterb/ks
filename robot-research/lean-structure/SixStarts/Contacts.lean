import SixStarts.Run
import SixStarts.Charge

/-!
# Loose bases in the last phase (math-model 034b, "The remaining case" and "Why the priority rule matters")

`loose_ray`: a member of a loose base is in no other base and has at most one further neighbour.
`last_loose`: a full block of the last phase is a loose base.
`no_queue`: the loose bases that are left for the last phase cannot all have waited.
-/

namespace SixStarts

open Classical NoFourfold SevenStarts

section
variable {V : Type} {G : SimpleGraph V}

lemma touch_mono {S S' Q : Finset V} (h : S ⊆ S') : touch G S Q ⊆ touch G S' Q := fun v hv => by
  obtain ⟨h1, s, hs, h2⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨h1, s, h hs, h2⟩

lemma touch_union (S S' Q : Finset V) : touch G (S ∪ S') Q ⊆ touch G S Q ∪ touch G S' Q := fun v hv => by
  obtain ⟨h1, s, hs, h2⟩ := Finset.mem_filter.1 hv
  rcases Finset.mem_union.1 hs with hs | hs
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, s, hs, h2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, s, hs, h2⟩)

/-- Two members of a triangle have no common neighbour outside. -/
lemma no_common (hN : NoSquare G) {Q : Finset V} (hQ : G.IsNClique 3 Q) {p q s : V} (hp : p ∈ Q) (hq : q ∈ Q)
    (hs : s ∉ Q) (ps : G.Adj p s) (qs : G.Adj q s) : p = q := by
  by_contra h
  obtain ⟨r, pr, qr, rfl⟩ := TakeOver.third hQ hp hq h
  rcases hN p r q s pr qr.symm qs ps.symm with e | e
  · exact h e
  · exact hs (e ▸ by simp)

/-- **Between two disjoint triangles there is at most one edge.** -/
lemma touch_triangle (hN : NoSquare G) {Q Z : Finset V} (hQ : G.IsNClique 3 Q) (hZ : G.IsNClique 3 Z)
    (hd : Disjoint Q Z) : (touch G Z Q).card ≤ 1 := by
  refine Finset.card_le_one.2 fun p hp q hq => ?_
  obtain ⟨pQ, s, hs, ps⟩ := Finset.mem_filter.1 hp
  obtain ⟨qQ, r, hr, qr⟩ := Finset.mem_filter.1 hq
  by_contra h
  have nZ : ∀ v ∈ Q, v ∉ Z := fun v hv => Finset.disjoint_left.1 hd hv
  obtain rfl := same_axis hN hZ (nZ p pQ) hs hr (hQ.isClique pQ qQ h) ps qr (nZ q qQ)
  exact h (no_common hN hQ pQ qQ (fun hs' => nZ s hs' hs) ps qr)

/-- Three vertices with an edge meet at most two members of a disjoint triangle. -/
lemma touch_edge (hN : NoSquare G) {Q U : Finset V} (hQ : G.IsNClique 3 Q) (hU : U.card = 3)
    (hd : Disjoint Q U) {a b : V} (ha : a ∈ U) (hb : b ∈ U) (ab : G.Adj a b) : (touch G U Q).card ≤ 2 := by
  by_contra hc
  have e : touch G U Q = Q := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by rw [hQ.card_eq]; omega)
  have h : ∀ q ∈ Q, ∃ s ∈ U, G.Adj q s := fun q hq => by
    rw [← e] at hq; exact (Finset.mem_filter.1 hq).2
  have : Nonempty V := ⟨a⟩
  choose! f hf hf' using h
  have nU : ∀ v ∈ U, v ∉ Q := fun v hv => Finset.disjoint_right.1 hd hv
  have inj : Set.InjOn f (Q : Set V) := fun p hp q hq h =>
    no_common hN hQ hp hq (nU _ (hf p hp)) (hf' p hp) (h ▸ hf' q hq)
  have im : Q.image f = U := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hf) (by rw [Finset.card_image_of_injOn inj, hQ.card_eq, hU])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (im ▸ ha)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (im ▸ hb)
  have pq : p ≠ q := by rintro rfl; exact ab.ne rfl
  rcases hN p (f p) (f q) q (hf' p hp) ab (hf' q hq).symm (hQ.isClique hq hp pq.symm) with e | e
  · exact nU _ hb (e ▸ hp)
  · exact nU _ ha (e ▸ hq)

/-- A loose base `Z` meets the members of disjoint sets at most as often as it has members without
neighbour in `S`. -/
lemma loose_supply {Z S : Finset V} (hZ : Loose G Z) {I : Finset ℕ} {Q : ℕ → Finset V}
    (hd : ∀ i ∈ I, Disjoint (Q i) Z) (hS : ∀ i ∈ I, Disjoint (Q i) S) (hZS : Disjoint Z S)
    (hQ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) :
    ∑ i ∈ I, (touch G Z (Q i)).card + (touch G S Z).card ≤ 3 := by
  have cb := Finset.card_biUnion (s := I) (t := fun i => touch G Z (Q i)) fun i hi j hj h =>
    (hQ i hi j hj h).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← cb]
  set W := I.biUnion fun i => touch G Z (Q i) with hW
  have mem : ∀ q ∈ W, q ∉ Z ∧ q ∉ S ∧ ∃ z ∈ Z, G.Adj q z := fun q hq => by
    obtain ⟨i, hi, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    exact ⟨Finset.disjoint_left.1 (hd i hi) h1, Finset.disjoint_left.1 (hS i hi) h1, h2⟩
  rcases Finset.eq_empty_or_nonempty W with h0 | ⟨q0, -⟩
  · rw [h0, Finset.card_empty, zero_add, ← hZ.1.card_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have : Nonempty V := ⟨q0⟩
  choose! f hf hf' using fun q (hq : q ∈ W) => (mem q hq).2.2
  have one : ∀ z ∈ Z, ∀ p q, G.Adj z p → G.Adj z q → p ∉ Z → q ∉ Z → p = q := by
    intro z hz p q zp zq hp hq
    obtain ⟨c, hc⟩ := hZ.2 z hz
    exact ((hc p zp).resolve_left hp).trans ((hc q zq).resolve_left hq).symm
  have inj : Set.InjOn f (W : Set V) := fun p hp q hq h =>
    one (f p) (hf p hp) p q (hf' p hp).symm (h ▸ (hf' q hq).symm) (mem p hp).1 (mem q hq).1
  rw [← Finset.card_image_of_injOn inj, ← Finset.card_union_of_disjoint, ← hZ.1.card_eq]
  · exact Finset.card_le_card (Finset.union_subset (Finset.image_subset_iff.2 hf) (Finset.filter_subset _ _))
  · refine Finset.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨-, s, hs, zs⟩ := Finset.mem_filter.1 hz'
    have := one (f q) (hf q hq) q s (hf' q hq).symm zs (mem q hq).1 (Finset.disjoint_right.1 hZS hs)
    exact (mem q hq).2.1 (this ▸ hs)

/-- A full block of the last phase is loose. -/
lemma last_loose {S S' : Finset V} (hS : Closed G S) (hS' : Closed G S') (hSS : S ⊆ S') (hb : OnB G S)
    (hU : G.IsNClique 3 (S' \ S)) : Loose G (S' \ S) := by
  refine ⟨hU, fun v hv => ?_⟩
  obtain ⟨vS', vS⟩ := Finset.mem_sdiff.1 hv
  obtain ⟨c, hc, vc⟩ := hb v vS
  refine ⟨c, fun w vw => ?_⟩
  by_cases wS : w ∈ S
  · exact Or.inr (hS.one_neighbour vS wS hc vw vc)
  · obtain ⟨s, hs, ws⟩ := hb w wS
    exact Or.inl (Finset.mem_sdiff.2 ⟨hS' s (hSS hs) v vS' w (by rintro rfl; exact vS hs) ws vw.symm, wS⟩)

/-- `pairs U S` counts the members of `U` with a neighbour in `S`. -/
lemma touch_pairs {S U : Finset V} (hS : Closed G S) (hd : Disjoint U S) : (touch G S U).card = pairs G U S := by
  rw [pairs_dg]; unfold touch
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 := dg_known hS (Finset.disjoint_left.1 hd hv)
  split_ifs with h
  · obtain ⟨s, hs, vs⟩ := h
    have := dg_pos hs vs; omega
  · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs h' => h ⟨s, hs, h'⟩)).symm

/-- Three vertices with all six ordered pairs. -/
lemma clique_of_pairs {U : Finset V} (h3 : U.card = 3) (h : 6 ≤ pairs G U U) : G.IsNClique 3 U := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 h3
  have e : pairs G {a, b, c} {a, b, c} = 2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
      if G.Adj b c then 1 else 0) := by
    unfold pairs
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, ab, ac, bc, Finset.sum_singleton,
      not_false_eq_true, or_self, G.loopless.irrefl, ite_false, G.adj_comm b a, G.adj_comm c a, G.adj_comm c b]
    ring
  rw [e] at h
  rw [SimpleGraph.is3Clique_iff]
  refine ⟨a, b, c, ?_, ?_, ?_, rfl⟩ <;> by_contra hn <;> rw [ite_eq_right hn] at h <;> split_ifs at h <;> omega

end

section
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma loose_ray (hN : NoSquare G) {Q : Finset V} (hQ : Loose G Q) {v : V} (hv : v ∈ Q) :
    kk (G.cliqueFinset 3) v = 1 ∧ mm G (G.cliqueFinset 3) v ≤ 1 := by
  have hT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  have QT : Q ∈ G.cliqueFinset 3 := SimpleGraph.mem_cliqueFinset_iff.2 hQ.1
  obtain ⟨c, hc⟩ := hQ.2 v hv
  have : Nonempty V := ⟨v⟩
  constructor
  · refine Finset.card_eq_one.2 ⟨Q, Finset.eq_singleton_iff_unique_mem.2 ⟨FlatBudget.mem_through.2 ⟨QT, hv⟩,
      fun t ht => ?_⟩⟩
    obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 ht
    obtain ⟨a, b, va, vb, ab, e⟩ := TakeOver.others (hT t tT) vt
    by_contra htQ
    have out : ∀ u ∈ t, G.Adj v u → u = c := fun u hu vu => (hc u vu).resolve_left fun uQ =>
      htQ (two_common hN hT tT QT vu.ne vt hu hv uQ)
    exact ab.ne ((out a (e ▸ by simp) va).trans (out b (e ▸ by simp) vb).symm)
  · refine Finset.card_le_one_iff_subset_singleton.2 ⟨c, fun u hu => Finset.mem_singleton.2 ?_⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := FlatBudget.mem_ext.1 hu
    exact (hc u h1).resolve_left (h2 Q QT hv)

omit [Fintype V] in
/-- **Why the priority rule matters.**  `P` steps before the last phase, `P ≤ 3`, each with three new vertices,
the steps `1, …, P - 1` with a triangle with two contacts to the vertices before.  Then fewer than `P` loose
bases are left for the last phase. -/
theorem no_queue (hN : NoSquare G) {S : ℕ → Finset V} {P : ℕ} (hP : 1 ≤ P) (hP3 : P ≤ 3) (h0 : G.IsNClique 3 (S 0))
    (hs : ∀ a < P, Step G (S a) (S (a + 1))) (h3 : ∀ a < P, (S (a + 1) \ S a).card = 3)
    (he : ∃ a ∈ S 1 \ S 0, ∃ b ∈ S 1 \ S 0, G.Adj a b)
    (ht : ∀ a, 1 ≤ a → a < P → G.IsNClique 3 (S (a + 1) \ S a) ∧ 2 ≤ (touch G (S a) (S (a + 1) \ S a)).card)
    (hb : OnB G (S P)) {I : Finset ℕ} {Q : ℕ → Finset V} (hQ : ∀ i ∈ I, Loose G (Q i) ∧ Disjoint (Q i) (S P))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) : I.card < P := by
  have mono : ∀ b ≤ P, ∀ a ≤ b, S a ⊆ S b := by
    intro b
    induction b with
    | zero => intro _ a ha; rw [Nat.le_zero.1 ha]
    | succ b ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (b + 1) with h | h
      · exact (ih (by omega) a (by omega)).trans (hs b (by omega)).sub
      · rw [le_antisymm ha h]
  have dS : ∀ i ∈ I, ∀ a ≤ P, Disjoint (Q i) (S a) := fun i hi a ha =>
    (hQ i hi).2.mono_right (mono P le_rfl a ha)
  have dU : ∀ i ∈ I, ∀ a < P, Disjoint (Q i) (S (a + 1) \ S a) := fun i hi a ha =>
    (dS i hi (a + 1) ha).mono_right Finset.sdiff_subset
  have grow : ∀ i, ∀ a < P, (touch G (S (a + 1)) (Q i)).card ≤ (touch G (S a) (Q i)).card +
      (touch G (S (a + 1) \ S a) (Q i)).card := by
    intro i a ha
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    refine (touch_mono (G := G) (S' := S a ∪ (S (a + 1) \ S a)) ?_).trans (touch_union _ _ _)
    rw [Finset.union_sdiff_of_subset (hs a ha).sub]
  -- the priority rule: the block is a loose base
  have prio : ∀ a < P, (∃ i ∈ I, 0 < (touch G (S a) (Q i)).card ∧ (touch G (S a) (Q i)).card < 3) →
      Loose G (S (a + 1) \ S a) ∧ 0 < (touch G (S a) (S (a + 1) \ S a)).card := by
    rintro a ha ⟨i, hi, h1, h2⟩
    obtain ⟨Q', h4, h5, h6⟩ := (hs a ha).loose (Q i) (hQ i hi).1 (dS i hi a ha.le) h1 h2
    have e : Q' = S (a + 1) \ S a := Finset.eq_of_subset_of_card_le h5 (by rw [h3 a ha, h4.1.card_eq])
    exact ⟨e ▸ h4, e ▸ h6⟩
  -- all contacts at the end
  have fin : ∀ i ∈ I, (touch G (S P) (Q i)).card = 3 := by
    intro i hi
    rw [← (hQ i hi).1.1.card_eq]
    congr 1
    exact Finset.filter_true_of_mem fun v hv => hb v (Finset.disjoint_left.1 (hQ i hi).2 hv)
  -- at most two after the first step
  have two : ∀ i ∈ I, (touch G (S 1) (Q i)).card ≤ 2 := by
    intro i hi
    have z : ∀ i ∈ I, (touch G (S 0) (Q i)).card ≤ 1 := fun i hi =>
      touch_triangle hN (hQ i hi).1.1 h0 (dS i hi 0 (by omega))
    have g := grow i 0 (by omega)
    by_cases h : ∃ j ∈ I, 0 < (touch G (S 0) (Q j)).card
    · obtain ⟨j, hj, hj'⟩ := h
      have l := (prio 0 (by omega) ⟨j, hj, hj', by have := z j hj; omega⟩).1
      have := touch_triangle hN (hQ i hi).1.1 l.1 (dU i hi 0 (by omega))
      have := z i hi
      simp only [zero_add] at *; omega
    · push Not at h
      obtain ⟨a, ha, b, hb, ab⟩ := he
      have := touch_edge hN (hQ i hi).1.1 (h3 0 (by omega)) (dU i hi 0 (by omega)) ha hb ab
      have := h i hi
      simp only [zero_add] at *; omega
  -- every later step gives at most one contact in all, as long as contacts are missing
  have low : ∀ b, b < P → ∀ i ∈ I, 3 ≤ (touch G (S (P - b)) (Q i)).card + b := by
    intro b
    induction b with
    | zero => intro _ i hi; rw [Nat.sub_zero, fin i hi]
    | succ b ih =>
      intro hb i hi
      have h1 := ih (by omega) i hi
      have h2 := grow i (P - (b + 1)) (by omega)
      have h4 := touch_triangle hN (hQ i hi).1.1 (ht (P - (b + 1)) (by omega) (by omega)).1
        (dU i hi (P - (b + 1)) (by omega))
      rw [show P - (b + 1) + 1 = P - b by omega] at h2 h4
      omega
  have le3 : ∀ i ∈ I, ∀ a, (touch G (S a) (Q i)).card ≤ 3 := fun i hi a => by
    rw [← (hQ i hi).1.1.card_eq]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have sum : ∀ a, a + 1 ≤ P → ∑ i ∈ I, (touch G (S (a + 1)) (Q i)).card ≤ 2 * I.card + a := by
    intro a
    induction a with
    | zero =>
      intro _
      rw [add_zero, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun i hi => two i hi
    | succ a ih =>
      intro ha
      have h1 := ih (by omega)
      by_cases h : ∃ i ∈ I, 0 < (touch G (S (a + 1)) (Q i)).card ∧ (touch G (S (a + 1)) (Q i)).card < 3
      · have l := (prio (a + 1) (by omega) h).1
        have h2 := loose_supply l (fun i hi => dU i hi (a + 1) (by omega))
          (fun i hi => dS i hi (a + 1) (by omega)) Finset.sdiff_disjoint hd
        have h4 := (ht (a + 1) (by omega) (by omega)).2
        have h5 := Finset.sum_le_sum fun i (_ : i ∈ I) => grow i (a + 1) (by omega)
        rw [Finset.sum_add_distrib] at h5
        omega
      · have h2 : ∑ i ∈ I, (touch G (S (a + 1 + 1)) (Q i)).card ≤ ∑ i ∈ I, (touch G (S (a + 1)) (Q i)).card := by
          refine Finset.sum_le_sum fun i hi => (le3 i hi _).trans ?_
          by_contra hc
          have := low (P - (a + 1)) (by omega) i hi
          rw [show P - (P - (a + 1)) = a + 1 by omega] at this
          exact h ⟨i, hi, by omega, by omega⟩
        omega
  have h := sum (P - 1) (by omega)
  rw [show P - 1 + 1 = P by omega, Finset.sum_congr rfl fin, Finset.sum_const, smul_eq_mul] at h
  omega

end

end SixStarts
