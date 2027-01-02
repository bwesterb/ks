import OptimalMiss.Statement

/-! # The smallest independent set that meets twelve of thirteen bases (math-model 097j): main theorems

READ THIS.  `lowerBound` has no hypothesis; `fullMet` has 094e; `theorem097j` has 087g, 094h (`NoExtra` and the kinds of its patterns), 097i and the five rows. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksPair (fulls)
open FewMarksFlat (Nu)
open NoSharedExtra (IsMatching)
open LooseFull (Flat Bas bg)
open OneCut (RayCritical)

namespace OptimalMiss

variable {V : Type} [Fintype V] {x : V → E}

theorem met_eq {S : Finset V} (i : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) : #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ S} = ∑ v ∈ S, mul (orthGraph x) v := by
  rw [← SevenChoices.card_met S fun t ht u hu v hv ut vt => by by_contra n; exact i u hu v hv (LooseFull.base_adj ht ut vt n)]
  refine card_bij (fun t _ => t) (fun t ht => ?_) (fun _ _ _ _ k => k) fun t ht => ⟨t, ?_, rfl⟩
  · simp only [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.imp fun a h => h.symm⟩
  · simp only [mem_filter] at ht ⊢; exact ⟨ht.1, ht.2.imp fun a h => h.symm⟩

theorem lowerBound : LowerBound := by
  intro V _ x fl n nu S h
  have a := h.twelve
  rw [met_eq h.indep] at a
  have b : ∑ v ∈ S, mul (orthGraph x) v = #S + #{v ∈ S | mul (orthGraph x) v = 2} := by
    rw [card_filter, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rcases fl.once_or_twice v with k | k <;> rw [k] <;> rfl
  have c := nu.2 {v ∈ S | mul (orthGraph x) v = 2} ⟨fun v hv => (mem_filter.1 hv).2, fun t ht u hu v hv ut vt => by
    by_contra n; exact h.indep u (mem_filter.1 hu).1 v (mem_filter.1 hv).1 (LooseFull.base_adj ht ut vt n)⟩
  omega

theorem vac_card (fl : Flat x) {n : ℕ} (nu : Nu x n) {M : Finset V} (hM : IsMatching x M) (c : #M = n) : #(vac x M) = 13 - 2 * n := by
  have := (SharedPerpendiculars.unhit V x fl M hM fun M' h => by rw [c]; exact nu.2 M' h).1
  rw [← c, ← this]; unfold vac; congr

/-- **No clauses: a choice.** -/
theorem best_of (fl : Flat x) {n : ℕ} (nu : Nu x n) (n6 : n ≤ 6) (h : ¬Clauses x n) : ∃ M P, Best x n M P := by
  unfold Clauses at h; push Not at h
  obtain ⟨M, hM, c, F, hF, p, hp, i⟩ := h
  have mp : ∀ t ∈ (vac x M).erase F, t ∈ bases (orthGraph x) ∧ p t ∈ t ∧ mul (orthGraph x) (p t) = 1 := fun t ht => by
    obtain ⟨a, b⟩ := mem_erase.1 ht
    exact ⟨(mem_filter.1 b).1, hp t b a⟩
  have inj : Set.InjOn p ((vac x M).erase F : Finset (Finset V)) := fun s hs t ht e => by
    obtain ⟨a1, a2, a3⟩ := mp s hs; obtain ⟨b1, b2, -⟩ := mp t ht
    exact SevenChoices.unique a3 a1 b1 a2 (e ▸ b2)
  have pP : ∀ q ∈ ((vac x M).erase F).image p, mul (orthGraph x) q = 1 := fun q hq => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hq; exact (mp t ht).2.2
  have cP : #(((vac x M).erase F).image p) = 12 - 2 * n := by rw [card_image_of_injOn inj, card_erase_of_mem hF, vac_card fl nu hM c]; omega
  have di : Disjoint M (((vac x M).erase F).image p) := by rw [disjoint_left]; intro v a b; have := hM.1 v a; have := pP v b; omega
  refine ⟨M, _, hM, c, pP, cP, by rw [card_union_of_disjoint di, c, cP]; omega, i, ?_⟩
  rw [met_eq i, sum_union di, sum_congr rfl hM.1, sum_congr (s₁ := image _ _) rfl pP, sum_const, sum_const, c, cP]
  simp only [smul_eq_mul]; omega

/-- **Section 1, the full bases are met.** -/
theorem fullMet (T : SlidingBasis.TwoPendants) : FullMet := by
  intro V _ x fl n nu M hM c t ht
  by_contra no
  push Not at no
  obtain ⟨tb, tM⟩ := mem_filter.1 ht
  have full : ∀ v ∈ t, mul (orthGraph x) v = 2 := fun v hv => (fl.once_or_twice v).resolve_left (no v hv)
  obtain ⟨B, hB⟩ := card_pos.1 (lt_of_lt_of_le zero_lt_two (T V x fl ⟨t, tb⟩ full))
  obtain ⟨⟨nB, r, rt, rB⟩, dB⟩ := (mem_filter.1 hB).2
  have Bt : B.1 ≠ t := fun k => nB (Subtype.ext k.symm)
  -- `r` can be added to the matching
  have only : ∀ v ∈ B.1, mul (orthGraph x) v = 2 → v = r := fun v hv v2 => by
    rw [fl.degree] at dB
    exact card_le_one.1 dB.le v (mem_filter.2 ⟨hv, v2⟩) r (mem_filter.2 ⟨rB, full r rt⟩)
  have rM : r ∉ M := fun k => tM r k rt
  have two : ∀ s ∈ bases (orthGraph x), r ∈ s → s = t ∨ s = B.1 := fun s hs rs => by
    by_contra k; push Not at k
    have sub : ({t, B.1, s} : Finset (Finset V)) ⊆ ({t ∈ bases (orthGraph x) | r ∈ t} : Finset _) := fun q hq => by
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      exacts [mem_filter.2 ⟨tb, rt⟩, mem_filter.2 ⟨B.2, rB⟩, mem_filter.2 ⟨hs, rs⟩]
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [Bt.symm, k.1.symm]), card_pair k.2.symm, ← LooseFull.mul_eq, full r rt] at this; omega
  have un : ∀ s ∈ bases (orthGraph x), r ∈ s → ∀ v ∈ M, v ∉ s := fun s hs rs v hv vs => by
    rcases two s hs rs with k | k
    · exact tM v hv (k ▸ vs)
    · exact rM (only v (k ▸ vs) (hM.1 v hv) ▸ hv)
  have := nu.2 (insert r M) ⟨fun v hv => by rcases mem_insert.1 hv with k | k; exacts [k ▸ full r rt, hM.1 v k], fun s hs u hu v hv us vs => by
    rcases mem_insert.1 hu with e1 | hu' <;> rcases mem_insert.1 hv with e2 | hv'
    · exact e1.trans e2.symm
    · exact absurd vs (un s hs (e1 ▸ us) v hv')
    · exact absurd us (un s hs (e2 ▸ vs) u hu')
    · exact hM.2 s hs u hu' v hv' us vs⟩
  rw [card_insert_of_notMem rM, c] at this; omega

/-- **The theorem of 097j.** -/
theorem theorem097j (H : LooseFull.ThirteenBases) (N : SharedPerpendiculars.NoExtra) (K : FewMarksFlat.Kinds) (S : SevenChoices.Exists) (R : Runs) : Theorem097j := by
  intro V _ x fl
  obtain ⟨n, nu, k⟩ := K V x fl
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at k
  refine ⟨n, nu, by omega, fun h => by omega, fun S h => by have := lowerBound V x fl n nu S h; omega, ?_⟩
  have run : ∀ f, fulls (orthGraph x) = f → Row f n → ∃ M P, Best x n M P := fun f e r => best_of fl nu (by omega) fun cl =>
    r V x ⟨fl.critical H, fl, e, nu, fun u v hu hv a => ((N V x fl u v hu hv).1 a).2, cl⟩
  rcases k with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have nf : InternalRays.NoFull x := fun t ht k => by
      unfold fulls at a; rw [card_eq_zero, filter_eq_empty_iff] at a; exact a ht k
    obtain ⟨M, p, q, F⟩ := S V x fl nf
    have mt : IsMatching x M := ⟨F.ordinary, fun t ht u hu v hv ut vt => by
      by_contra n; exact F.indep u (by simp [hu]) v (by simp [hv]) (LooseFull.base_adj ht ut vt n)⟩
    have e : M ∪ {p, q} = insert p (insert q M) := by ext v; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have di : Disjoint M {p, q} := by
      rw [disjoint_left]; intro v a b; have := F.ordinary v a; have h1 := F.privates.2.1; have h2 := F.privates.2.2
      rcases mem_insert.1 b with k | k
      · rw [k] at this; omega
      · rw [mem_singleton.1 k] at this; omega
    refine ⟨M, {p, q}, mt, F.five, fun v hv => ?_, by rw [card_pair F.privates.1], by rw [card_union_of_disjoint di, card_pair F.privates.1, F.five], by rw [e]; exact F.indep, ?_⟩
    · rcases mem_insert.1 hv with k | k
      · rw [k]; exact F.privates.2.1
      · rw [mem_singleton.1 k]; exact F.privates.2.2
    · rw [met_eq (by rw [e]; exact F.indep), sum_union di, sum_congr rfl F.ordinary, sum_const, F.five, sum_pair F.privates.1, F.privates.2.1, F.privates.2.2]; rfl
  exacts [run 1 a R.r14, run 1 a R.r15, run 2 a R.r24, run 2 a R.r25, run 3 a R.r34]

end OptimalMiss
