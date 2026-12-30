import OddHoles.Kempe

/-!
# Few vertices or few triangles: slim

Without a four-cycle, a set in which every vertex lies in at least three triangles has at least `1 + 6 + 24 = 31` members and
at least 31 triangles.  So a graph without a four-cycle on at most 30 vertices, or with at most 30 triangles, is slim.
-/

open Classical

namespace OddHoles
variable {V : Type} {G : SimpleGraph V}

/-- The neighbours of `u` in `s`. -/
noncomputable def nb (G : SimpleGraph V) (s : Finset V) (u : V) : Finset V := {w ∈ s | G.Adj u w}

lemma six (h4 : NoFourCycle G) {s : Finset V} {u : V} (h3 : 3 ≤ {t ∈ s.powerset | G.IsNClique 3 t ∧ u ∈ t}.card) : 6 ≤ (nb G s u).card := by
  set F : Finset (Finset V) := {t ∈ s.powerset | G.IsNClique 3 t ∧ u ∈ t} with hF
  have mF : ∀ t ∈ F, t ⊆ s ∧ G.IsNClique 3 t ∧ u ∈ t := fun t ht => by simpa [hF] using ht
  have dis : (↑F : Set (Finset V)).PairwiseDisjoint fun t => t.erase u := by
    intro t ht t' ht' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨hwu, hwt⟩ := Finset.mem_erase.1 hw
    obtain ⟨-, hwt'⟩ := Finset.mem_erase.1 hw'
    obtain ⟨-, c, ut⟩ := mF t ht
    obtain ⟨-, c', ut'⟩ := mF t' ht'
    have third : ∀ t : Finset V, G.IsNClique 3 t → u ∈ t → w ∈ t → ∃ a, G.Adj u a ∧ G.Adj w a ∧ t = {u, w, a} := by
      intro t c hu hw
      have h1 : ((t.erase u).erase w).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwu, hw⟩), Finset.card_erase_of_mem hu, c.card_eq]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
      have ha' : a ∈ (t.erase u).erase w := by rw [ha]; simp
      simp only [Finset.mem_erase] at ha'
      refine ⟨a, c.isClique hu ha'.2.2 ha'.2.1.symm, c.isClique hw ha'.2.2 ha'.1.symm, ?_⟩
      rw [← Finset.insert_erase hu, ← Finset.insert_erase (Finset.mem_erase.2 ⟨hwu, hw⟩), ha]
    obtain ⟨a, a1, a2, rfl⟩ := third t c ut hwt
    obtain ⟨b, b1, b2, rfl⟩ := third t' c' ut' hwt'
    exact hne (by rw [h4 u w hwu.symm a b a1 a2 b1 b2])
  have h1 : (F.biUnion fun t => t.erase u).card = ∑ t ∈ F, (t.erase u).card := Finset.card_biUnion dis
  have h2 : ∑ t ∈ F, (t.erase u).card = F.card * 2 := by
    rw [Finset.sum_const_nat]; intro t ht
    rw [Finset.card_erase_of_mem (mF t ht).2.2, (mF t ht).2.1.card_eq]
  have h3' : (F.biUnion fun t => t.erase u) ⊆ nb G s u := by
    intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_erase] at hw
    obtain ⟨t, ht, hwu, hwt⟩ := hw
    obtain ⟨a, b, c⟩ := mF t ht
    exact Finset.mem_filter.2 ⟨a hwt, b.isClique c hwt hwu.symm⟩
  have := Finset.card_le_card h3'
  omega

/-- **At least 31 vertices.** -/
theorem thirty_one (h4 : NoFourCycle G) {s : Finset V} (ne : s.Nonempty)
    (h3 : ∀ u ∈ s, 3 ≤ {t ∈ s.powerset | G.IsNClique 3 t ∧ u ∈ t}.card) : 31 ≤ s.card := by
  obtain ⟨v, hv⟩ := ne
  let N := nb G s v
  let D : V → Finset V := fun u => (nb G s u).filter fun w => w ≠ v ∧ w ∉ N
  have mN : ∀ u ∈ N, u ∈ s ∧ G.Adj v u := fun u hu => Finset.mem_filter.1 hu
  have mD : ∀ u, ∀ w ∈ D u, w ∈ s ∧ G.Adj u w ∧ w ≠ v ∧ w ∉ N := fun u w hw => by
    simp only [D, nb, Finset.mem_filter] at hw; exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have four : ∀ u ∈ N, 4 ≤ (D u).card := by
    intro u hu
    have h6 := six h4 (h3 u (mN u hu).1)
    have h1 : nb G s u ⊆ D u ∪ {v} ∪ (nb G s u ∩ N) := by
      intro w hw
      by_cases e : w = v
      · simp [e]
      · by_cases e' : w ∈ N
        · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hw, e'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hw, e, e'⟩))
    have h2 : (nb G s u ∩ N).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [N, nb, Finset.mem_inter, Finset.mem_filter] at ha hb
      exact h4 u v (mN u hu).2.ne' a b ha.1.2 ha.2.2 hb.1.2 hb.2.2
    have h5 := Finset.card_le_card h1
    have h7 := Finset.card_union_le (D u ∪ {v}) (nb G s u ∩ N)
    have h8 := Finset.card_union_le (D u) {v}
    rw [Finset.card_singleton] at h8
    omega
  have dis : (↑N : Set V).PairwiseDisjoint D := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    exact (mD a w hw).2.2.1 (h4 a b hab w v (mD a w hw).2.1 (mD b w hw').2.1 (mN a ha).2.symm (mN b hb).2.symm)
  have big : (N.biUnion D).card = ∑ u ∈ N, (D u).card := Finset.card_biUnion dis
  have h6 : 6 ≤ N.card := six h4 (h3 v hv)
  have h7 := Finset.card_nsmul_le_sum N (fun u => (D u).card) 4 four
  have sub : insert v (N ∪ N.biUnion D) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion] at hw
    rcases hw with rfl | hw | ⟨u, -, hw⟩
    · exact hv
    · exact (mN w hw).1
    · exact (mD u w hw).1
  have h8 := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem, Finset.card_union_of_disjoint, big] at h8
  · simp only [smul_eq_mul] at h7; omega
  · rw [Finset.disjoint_left]; intro w hw hw'
    obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 hw'
    exact (mD u w h).2.2.2 hw
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · exact (mN v h).2.ne rfl
    · obtain ⟨u, -, h⟩ := Finset.mem_biUnion.1 h
      exact (mD u v h).2.2.1 rfl

/-- **At most 30 vertices, or at most 30 triangles**: slim. -/
theorem slim_of_few [Fintype V] (h4 : NoFourCycle G) (h : Fintype.card V ≤ 30 ∨ (G.cliqueFinset 3).card ≤ 30) : Slim G := by
  intro s ne
  by_contra hn
  push Not at hn
  have h31 := thirty_one h4 ne hn
  rcases h with h | h
  · have := Finset.card_le_univ s; omega
  · have dc : ∑ u ∈ s, {t ∈ s.powerset | G.IsNClique 3 t ∧ u ∈ t}.card ≤ ∑ t ∈ G.cliqueFinset 3, t.card := by
      have e : ∀ u ∈ s, {t ∈ s.powerset | G.IsNClique 3 t ∧ u ∈ t}.card ≤ ∑ t ∈ G.cliqueFinset 3, if u ∈ t then 1 else 0 := by
        intro u _
        rw [← Finset.card_filter]
        refine Finset.card_le_card fun t ht => ?_
        simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht ⊢
        exact ht.2
      refine (Finset.sum_le_sum e).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
      exact Finset.card_le_card Finset.inter_subset_right
    rw [Finset.sum_congr rfl fun t ht => (SimpleGraph.mem_cliqueFinset_iff.1 ht).card_eq, Finset.sum_const] at dc
    have := Finset.card_nsmul_le_sum s _ 3 hn
    simp only [smul_eq_mul] at this dc
    omega

end OddHoles
