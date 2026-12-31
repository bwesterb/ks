import NineCuts.Cut

/-!
# Nine bases that force a zero: the graph on the bases, and the number of uses (027h, sections 4 and 5)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (height_sum third_of separate)
open EightMargin (ForcesPole)

namespace NineCuts

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)}

/-- 027c: a list that forces a direction to 0 has at least nine members. -/
theorem nine_le (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) : 9 ≤ F.card := by
  by_contra h
  exact (both_self hv).1 (level_nine.zero x v F hx hv hF (by omega)) hf

/-- In a list of at most nine bases that forces `v` to 0 no ray lies on the line of `v`. -/
theorem misses (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h9 : F.card ≤ 9) {t : Finset V} (ht : t ∈ F) {a : V}
    (ha : a ∈ t) (r : ℝ) : x a ≠ r • v := by
  classical
  intro h
  have hr : r ≠ 0 := by rintro rfl; exact hx.ne_zero a (by rw [h, zero_smul])
  obtain ⟨-, c, c1, c2, c3⟩ := level_nine.zero x v (F.erase t) hx hv (fun t ht => hF t (Finset.mem_of_mem_erase ht)) (by
    rw [Finset.card_erase_of_mem ht]; have := Finset.card_pos.2 ⟨t, ht⟩; omega)
  obtain ⟨y, hy, h0⟩ := hf ({a} ∪ c) (noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne) c1 (by
      rintro q rfl y hy h0
      rw [h, real_inner_smul_left] at h0
      exact (c3 y hy).1 ((mul_eq_zero.1 h0).resolve_left hr))) fun s hs => by
    by_cases e : s = t
    · exact ⟨a, e ▸ ha, Or.inl rfl⟩
    · obtain ⟨y, h1, h2⟩ := c2 s (Finset.mem_erase.2 ⟨e, hs⟩); exact ⟨y, h1, Or.inr h2⟩
  rcases hy with rfl | hy
  · rw [h, real_inner_smul_right] at h0
    exact hv (inner_self_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hr))
  · exact (c3 y hy).1 h0

open Classical in
/-- Two parts without edges between them give a disconnected graph; here the other way round. -/
theorem connected_of {G : SimpleGraph {t // t ∈ F}} {P : {t // t ∈ F} → Prop} (h0 : ∃ t, P t)
    (h : ∀ C D : Finset (Finset V), C.Nonempty → D.Nonempty → (∀ t : {t // t ∈ F}, P t ↔ t.1 ∈ C ∨ t.1 ∈ D) → Disjoint C D → C ⊆ F → D ⊆ F →
      ∃ s t : {t // t ∈ F}, s.1 ∈ C ∧ t.1 ∈ D ∧ G.Adj s t) : (G.induce {t | P t}).Connected := by
  obtain ⟨t₀, ht₀⟩ := h0
  have : Nonempty ↑{t | P t} := ⟨⟨t₀, ht₀⟩⟩
  refine ⟨fun s₀ s₁ => ?_⟩
  by_contra hcon
  let R : Finset V → Prop := fun t => ∃ (h1 : t ∈ F) (h2 : P ⟨t, h1⟩), (G.induce {t | P t}).Reachable s₀ ⟨⟨t, h1⟩, h2⟩
  let C := F.filter R
  let D := F.filter fun t => (∃ h1 : t ∈ F, P ⟨t, h1⟩) ∧ ¬R t
  obtain ⟨s, t, hs, ht, hst⟩ := h C D ⟨s₀.1.1, Finset.mem_filter.2 ⟨s₀.1.2, s₀.1.2, s₀.2, SimpleGraph.Reachable.refl _⟩⟩
    ⟨s₁.1.1, Finset.mem_filter.2 ⟨s₁.1.2, ⟨s₁.1.2, s₁.2⟩, fun ⟨_, _, h⟩ => hcon h⟩⟩
    (fun t => by
      constructor
      · intro ht
        by_cases hR : R t.1
        · exact Or.inl (Finset.mem_filter.2 ⟨t.2, hR⟩)
        · exact Or.inr (Finset.mem_filter.2 ⟨t.2, ⟨t.2, ht⟩, hR⟩)
      · rintro (h | h)
        · obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.1 h; exact h2
        · obtain ⟨-, ⟨h1, h2⟩, -⟩ := Finset.mem_filter.1 h; exact h2)
    (Finset.disjoint_left.2 fun t h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hs
  obtain ⟨-, ⟨h4, h5⟩, h6⟩ := Finset.mem_filter.1 ht
  exact h6 ⟨h4, h5, h3.trans (SimpleGraph.Adj.reachable (show (G.induce {t | P t}).Adj ⟨s, h2⟩ ⟨t, h5⟩ from hst))⟩

theorem adj_of_crossing {C D : Finset (Finset V)} (hCD : Disjoint C D) (hC : C ⊆ F) (hD : D ⊆ F) {a b : V} (h : Crossing x v C D a b) :
    ∃ s t : {t // t ∈ F}, s.1 ∈ C ∧ t.1 ∈ D ∧ (contextGraph x v F).Adj s t := by
  obtain ⟨⟨s, hs, ha⟩, ⟨t, ht, hb⟩, h1, h2, h3⟩ := h
  refine ⟨⟨s, hC hs⟩, ⟨t, hD ht⟩, hs, ht, fun e => ?_, a, ha, b, hb, h1, h2, h3⟩
  have e' : s = t := congrArg Subtype.val e
  subst e'
  exact Finset.disjoint_left.1 hCD hs ht

/-- **027h, assertion 2**, for any level `n`: the graph on the bases stays connected without any one base. -/
theorem connected_without {n : ℕ} (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h2 : 2 ≤ F.card)
    (hc : F.card ≤ n) (A : {t // t ∈ F}) : ((contextGraph x v F).induce {t | t ≠ A}).Connected := by
  classical
  refine connected_of ?_ fun C D nC nD hP hCD hC hD => ?_
  · obtain ⟨t, ht, hne⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) A.1
    exact ⟨⟨t, ht⟩, fun e => hne (congrArg Subtype.val e)⟩
  · have hAC : A.1 ∉ C ∪ D := fun h => (hP A).2 (Finset.mem_union.1 h) rfl
    have hsub : insert A.1 (C ∪ D) ⊆ F := Finset.insert_subset A.2 (Finset.union_subset hC hD)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hAC, Finset.card_union_of_disjoint hCD] at hcard
    obtain ⟨a, b, h⟩ := crossing_after hn hx hv (fun t ht => hF t (hC ht)) (fun t ht => hF t (hD ht)) (hF _ A.2) nC nD (by omega) hf
      fun t ht => by
        by_cases e : (⟨t, ht⟩ : {t // t ∈ F}) = A
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr ((hP ⟨t, ht⟩).1 e)
    exact adj_of_crossing hCD hC hD h

/-- The whole graph is connected. -/
theorem connected_all {n : ℕ} (hn : Level n) (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h2 : 1 ≤ F.card)
    (hc : F.card ≤ n) : (contextGraph x v F).Connected := by
  classical
  have h : ((contextGraph x v F).induce {t | True}).Connected := by
    refine connected_of (P := fun _ => True) ?_ fun C D nC nD hP hCD hC hD => ?_
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 h2; exact ⟨⟨t, ht⟩, trivial⟩
    · have hcard := Finset.card_le_card (Finset.union_subset hC hD)
      rw [Finset.card_union_of_disjoint hCD] at hcard
      obtain ⟨a, b, -, -, h, -⟩ := crossing_edges hn hx hv (fun t ht => hF t (hC ht)) (fun t ht => hF t (hD ht)) nC nD (by omega) hf
        fun t ht => (hP ⟨t, ht⟩).1 trivial
      exact adj_of_crossing hCD hC hD h
  have hp := h.preconnected
  have : Nonempty {t // t ∈ F} := by obtain ⟨t, ht⟩ := Finset.card_pos.1 h2; exact ⟨⟨t, ht⟩⟩
  exact ⟨fun s t => (hp ⟨s, trivial⟩ ⟨t, trivial⟩).map (SimpleGraph.Embedding.induce _).toHom⟩

/-! ### Counting uses (section 5) -/

theorem cosSq_zero {u w : E} (h : ⟪u, w⟫_ℝ = 0) : cosSq u w = 0 := by unfold cosSq; rw [h]; simp

/-- **027h, assertion 3.**  `F` forces `v` to 0, at most nine bases; `A` is one of them; for every active ray `a` of `A` the list `H a` of other bases
excludes that `v` and `a` are both 1.  Then every `H a` has at least two members, together they are the eight other bases, `A` has two or three active
rays, and the sum of the lengths is at least 10 in the first case and at least 11 in the second. -/
theorem uses [DecidableEq V] (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h9 : F.card ≤ 9) {A : Finset V} (hA : A ∈ F)
    (H : V → Finset (Finset V)) (h1 : ∀ a ∈ activeRays x v A, H a ⊆ F.erase A) (h2 : ∀ a ∈ activeRays x v A, ¬Both x v (x a) (H a)) :
    (∀ a ∈ activeRays x v A, 2 ≤ (H a).card) ∧ (activeRays x v A).biUnion H = F.erase A ∧
      ((activeRays x v A).card = 2 ∧ 10 ≤ ∑ a ∈ activeRays x v A, (H a).card ∨
        (activeRays x v A).card = 3 ∧ 11 ≤ ∑ a ∈ activeRays x v A, (H a).card) := by
  classical
  have h9' := nine_le hx hv hF hf
  have e8 : (F.erase A).card = 8 := by rw [Finset.card_erase_of_mem hA]; omega
  have hB := hF A hA
  have mem : ∀ a, a ∈ activeRays x v A ↔ a ∈ A ∧ Active x v a := fun a => by unfold activeRays; rw [Finset.mem_filter]
  have b1 : ∀ a ∈ activeRays x v A, (H a).card ≤ 8 := fun a ha => (Finset.card_le_card (h1 a ha)).trans e8.le
  have b2 : ∀ a ∈ activeRays x v A, cosSq v (x a) ≤ bud (H a).card := fun a ha =>
    budget hx (fun t ht => hF t (Finset.mem_of_mem_erase (h1 a ha ht))) (b1 a ha) le_rfl hv (hx.ne_zero a) (h2 a ha)
  have pos : ∀ a ∈ activeRays x v A, 0 < cosSq v (x a) := fun a ha => by
    refine lt_of_le_of_ne (cosSq_nonneg _ _) fun h => ((mem a).1 ha).2 ?_
    have n1 := norm_ne_zero_iff.2 hv
    have n2 := norm_ne_zero_iff.2 (hx.ne_zero a)
    unfold cosSq at h
    rcases div_eq_zero_iff.1 h.symm with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.1 h
    · exact absurd h (mul_ne_zero (pow_ne_zero 2 n1) (pow_ne_zero 2 n2))
  have two : ∀ a ∈ activeRays x v A, 2 ≤ (H a).card := fun a ha => by
    by_contra h
    have h3 := b2 a ha
    have h4 := pos a ha
    rcases (by omega : (H a).card = 0 ∨ (H a).card = 1) with e | e <;> rw [e] at h3 <;> simp only [bud] at h3 <;> linarith
  refine ⟨two, ?_, ?_⟩
  · -- together with `A` they force `v` to 0
    refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset.2 h1) ?_
    by_contra hlt
    obtain ⟨h0, c, c1, c2, c3⟩ := level_nine.zero x v (insert A ((activeRays x v A).biUnion H)) hx hv (fun t ht => by
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hB
      · obtain ⟨a, ha, ht⟩ := Finset.mem_biUnion.1 ht
        exact hF t (Finset.mem_of_mem_erase (h1 a ha ht))) (by have := Finset.card_insert_le A ((activeRays x v A).biUnion H); omega)
    obtain ⟨a, ha, hac⟩ := c2 A (Finset.mem_insert_self _ _)
    have ha' := (mem a).2 ⟨ha, (c3 a hac).1⟩
    refine h2 a ha' ⟨(c3 a hac).1, c, c1, fun t ht => c2 t (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨a, ha', ht⟩)), fun y hy => ⟨(c3 y hy).1, ?_⟩⟩
    by_cases e : a = y
    · subst e; exact fun h => hx.ne_zero a (inner_self_eq_zero.1 h)
    · exact c1 a hac y hy e
  · obtain ⟨p, q, r, n1, n2, n3, eA⟩ := SimpleGraph.is3Clique_iff.1 hB
    have pA : p ∈ A := by rw [eA]; simp
    have qA : q ∈ A := by rw [eA]; simp
    have rA : r ∈ A := by rw [eA]; simp
    have sum := height_sum hx hv hB pA qA rA n1.ne n2.ne n3.ne
    -- at most one ray of `A` is perpendicular to `v`
    have pair : ∀ {p q r}, p ∈ A → q ∈ A → r ∈ A → p ≠ q → p ≠ r → q ≠ r → cosSq v (x p) + cosSq v (x q) + cosSq v (x r) = 1 → ¬Active x v r →
        activeRays x v A = {p, q} ∧ 10 ≤ (H p).card + (H q).card := by
      intro p q r pA qA rA hpq hpr hqr sum hr
      have r0 : ⟪v, x r⟫_ℝ = 0 := not_not.1 hr
      have act : ∀ {p q}, p ∈ A → q ∈ A → p ≠ q → p ≠ r → cosSq v (x p) + cosSq v (x q) = 1 → Active x v p := by
        intro p q pA qA hpq hpr s h0
        -- otherwise `v` lies on the line of `q`
        rw [cosSq_zero h0, zero_add] at s
        have hq : Active x v q := fun h => by rw [cosSq_zero h] at s; norm_num at s
        have hq' := (mem q).2 ⟨qA, hq⟩
        have h3 := b2 q hq'
        have h4 := two q hq'
        have := two_sum le_rfl (show 1 ≤ 8 by norm_num) (by norm_num)
        have h5 : bud (H q).card < 1 := by
          have := b1 q hq'
          have := two_sum (i := 1) (j := (H q).card) le_rfl (by omega) (by omega)
          have : bud 1 = 0 := rfl
          linarith
        linarith
      rw [cosSq_zero r0, add_zero] at sum
      have hp := act pA qA hpq hpr sum
      have hq := act qA pA hpq.symm hqr (by linarith)
      have hp' := (mem p).2 ⟨pA, hp⟩
      have hq' := (mem q).2 ⟨qA, hq⟩
      refine ⟨?_, ?_⟩
      · ext z
        rw [mem, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨zA, hz⟩
          by_contra h
          rw [not_or] at h
          have hzr : z ≠ r := by rintro rfl; exact hr hz
          have : ({p, q, r, z} : Finset V).card ≤ A.card := Finset.card_le_card (by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption)
          rw [hB.card_eq, Finset.card_insert_of_notMem (by simp [hpq, hpr, Ne.symm h.1]), Finset.card_insert_of_notMem (by simp [hqr, Ne.symm h.2]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hzr]), Finset.card_singleton] at this
          omega
        · rintro (rfl | rfl)
          · exact ⟨pA, hp⟩
          · exact ⟨qA, hq⟩
      · by_contra hlt
        have := two_sum (i := (H p).card) (j := (H q).card) (by have := two p hp'; omega) (by have := two q hq'; omega) (by omega)
        linarith [b2 p hp', b2 q hq']
    by_cases ap : Active x v p
    · by_cases aq : Active x v q
      · by_cases ar : Active x v r
        · have e : activeRays x v A = {p, q, r} := by
            unfold activeRays
            rw [Finset.filter_true_of_mem, eA]
            intro z hz; rw [eA] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have p' := (mem p).2 ⟨pA, ap⟩
          have q' := (mem q).2 ⟨qA, aq⟩
          have r' := (mem r).2 ⟨rA, ar⟩
          refine Or.inr ⟨by rw [e, ← eA]; exact hB.card_eq, ?_⟩
          rw [e, Finset.sum_insert (by simp [n1.ne, n2.ne]), Finset.sum_insert (by simp [n3.ne]), Finset.sum_singleton]
          by_contra hlt
          have := three_sum (two p p') (two q q') (two r r') (by omega)
          linarith [b2 p p', b2 q q', b2 r r']
        · obtain ⟨e, h⟩ := pair pA qA rA n1.ne n2.ne n3.ne sum ar
          exact Or.inl ⟨by rw [e, Finset.card_pair n1.ne], by rw [e, Finset.sum_pair n1.ne]; exact h⟩
      · obtain ⟨e, h⟩ := pair pA rA qA n2.ne n1.ne n3.ne.symm (by linarith) aq
        exact Or.inl ⟨by rw [e, Finset.card_pair n2.ne], by rw [e, Finset.sum_pair n2.ne]; exact h⟩
    · obtain ⟨e, h⟩ := pair qA rA pA n3.ne n1.ne.symm n2.ne.symm (by linarith) ap
      exact Or.inl ⟨by rw [e, Finset.card_pair n3.ne], by rw [e, Finset.sum_pair n3.ne]; exact h⟩

end NineCuts
