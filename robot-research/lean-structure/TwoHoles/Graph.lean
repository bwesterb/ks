import TwoHoles.Statement
import Interval.Untouched

/-! # Counting in a graph without a four-cycle (052d, section 2, and 052e, section 1) -/

open Classical TriangleRules OddHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma mem_bases {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

lemma mem_cn {u v w : V} : w ∈ cn G u v ↔ G.Adj w u ∧ G.Adj w v := by simp [cn]

lemma cn_comm (u v : V) : cn G u v = cn G v u := by ext w; simp [mem_cn, and_comm]

lemma base_of {u v w : V} (h1 : G.Adj u v) (h2 : G.Adj u w) (h3 : G.Adj v w) : ({u, v, w} : Finset V) ∈ bases G :=
  mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

lemma adj_of {t : Finset V} (ht : t ∈ bases G) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) : G.Adj u v :=
  (mem_bases.1 ht).isClique hu hv h

/-- The third member of a base. -/
lemma third_of {t : Finset V} (ht : t ∈ bases G) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) :
    ∃ w, w ∈ cn G u v ∧ t = {u, v, w} := by
  have h1 : ((t.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, hv⟩), Finset.card_erase_of_mem hu, (mem_bases.1 ht).card_eq]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
  have hw' : w ∈ (t.erase u).erase v := by rw [hw]; simp
  simp only [Finset.mem_erase] at hw'
  refine ⟨w, mem_cn.2 ⟨adj_of ht hw'.2.2 hu hw'.2.1, adj_of ht hw'.2.2 hv hw'.1⟩, ?_⟩
  rw [← Finset.insert_erase hu, ← Finset.insert_erase (Finset.mem_erase.2 ⟨h.symm, hv⟩), hw]

lemma noSquare (h4 : NoFourCycle G) : EndPrices.NoSquare G := fun a b c d hab hcd ac ad bc bd => hcd (h4 a b hab c d ac bc ad bd)

lemma cn_le (h4 : NoFourCycle G) {u v : V} (h : u ≠ v) : (cn G u v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [mem_cn] at ha hb
  exact h4 u v h a b ha.1.symm ha.2.symm hb.1.symm hb.2.symm

/-- A base with two different neighbours of `v` contains `v`. -/
lemma mem_of_two (h4 : NoFourCycle G) {t : Finset V} (ht : t ∈ bases G) {v a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b)
    (va : G.Adj v a) (vb : G.Adj v b) : v ∈ t :=
  EndPrices.mem_of_two (noSquare h4) ht ha hb hab va vb

lemma base_unique (h4 : NoFourCycle G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G) {a b : V} (hab : a ≠ b)
    (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t :=
  EndPrices.base_unique (noSquare h4) hs ht hab as bs at' bt

lemma r_eq {u v : V} (h : G.Adj u v) : r G u = away G u v + (cn G u v).card := by
  have e : (cn G u v).card = {t ∈ bases G | u ∈ t ∧ v ∈ t}.card := by
    refine Finset.card_bij (fun w _ => {u, v, w}) ?_ ?_ ?_
    · intro w hw; rw [mem_cn] at hw
      simp [base_of h hw.1.symm hw.2.symm]
    · intro w hw w' hw' e
      rw [mem_cn] at hw hw'
      have : w ∈ ({u, v, w'} : Finset V) := by rw [← e]; simp
      simpa [hw.1.ne, hw.2.ne] using this
    · intro t ht
      rw [Finset.mem_filter] at ht
      obtain ⟨w, h1, h2⟩ := third_of ht.1 ht.2.1 ht.2.2 h.ne
      exact ⟨w, h1, h2.symm⟩
  rw [e, r, mult, away, add_comm, ← Finset.card_filter_add_card_filter_not (s := {t ∈ bases G | u ∈ t}) (fun t => v ∈ t),
    Finset.filter_filter, Finset.filter_filter]

lemma away_of_not_adj {u v : V} (h : ∀ t ∈ bases G, u ∈ t → v ∉ t) : away G u v = r G u := by
  unfold away r mult; congr 1; ext t; simp only [Finset.mem_filter]
  exact ⟨fun a => ⟨a.1, a.2.1⟩, fun a => ⟨a.1, a.2, h t a.1 a.2⟩⟩

lemma numBases_eq (v : V) : EndPrices.numBases G v = r G v := by
  unfold EndPrices.numBases SharedWinner.basesAt r mult EndPrices.bases bases; congr

lemma sum_cn (h4 : NoFourCycle G) (v : V) : ∑ u with G.Adj v u, (cn G u v).card = 2 * r G v := by
  rw [← numBases_eq, ← EndPrices.card_mates (noSquare h4), Finset.card_eq_sum_ones]
  unfold EndPrices.mates
  rw [← Finset.filter_filter, Finset.sum_filter _ _ (s := Finset.filter _ _)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu : G.Adj v u := by simpa using hu
  have le := cn_le h4 hu.ne'
  by_cases h : Partner G v u
  · rw [if_neg (not_not.2 h), Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw; rw [mem_cn] at hw
    exact h.2 ⟨w, hw.2.symm, hw.1.symm⟩
  · rw [if_pos h]
    refine le_antisymm le (Finset.card_pos.2 ?_)
    unfold Partner at h
    push Not at h
    obtain ⟨w, h1, h2⟩ := h hu
    exact ⟨w, mem_cn.2 ⟨h2.symm, h1.symm⟩⟩

lemma touched_card (v : V) : (EndPrices.touched G v).card = k G v + r G v := by
  unfold k r mult
  rw [add_comm, ← Finset.card_filter_add_card_filter_not (s := EndPrices.touched G v) (fun t => v ∈ t)]
  congr 2
  · ext t
    simp only [EndPrices.touched, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro ⟨h1, h2⟩
      have : 1 < t.card := by rw [(mem_bases.1 h1).card_eq]; norm_num
      obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne this v
      exact ⟨⟨h1, u, hu, adj_of h1 h2 hu huv.symm⟩, h2⟩
  · ext t
    simp only [EndPrices.touched, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩

/-- `k(v) = ∑ r(u) - 2 r(v)`, the sum over the neighbours of `v` (the definition in 052e). -/
theorem k_eq (h4 : NoFourCycle G) (v : V) : ∑ u with G.Adj v u, r G u = k G v + 2 * r G v := by
  have h := EndPrices.touched_general (noSquare h4) v
  rw [touched_card, numBases_eq] at h
  rw [two_mul, ← add_assoc, ← h]
  refine Finset.sum_congr ?_ fun u _ => (numBases_eq u).symm
  ext u; simp

lemma k_away (h4 : NoFourCycle G) (v : V) : ∑ u with G.Adj v u, away G u v = k G v := by
  have h1 := k_eq h4 v
  rw [Finset.sum_congr rfl fun u hu => r_eq (G := G) (u := u) (v := v) (by simpa using (Finset.mem_filter.1 hu).2.symm),
    Finset.sum_add_distrib, sum_cn h4] at h1
  omega

variable {x : V → E}

lemma embedding (h : IsKS x) : IsEmbedding (orthGraph x) x := ⟨h.ne_zero, h.not_parallel, fun _ _ h => h.2⟩

lemma unc (h : IsKS x) : GraphUncolourable (orthGraph x) (bases (orthGraph x)) := ks_unc h

/-- **Rule 1** (`lean-rules`). -/
theorem four (h : IsKS x) (v : V) : k (orthGraph x) v + r (orthGraph x) v + 4 ≤ (bases (orthGraph x)).card := by
  have h1 := rule1 (orthGraph x) x (embedding h) (unc h) v
  rw [← touched_card, ← Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ u ∈ t, (orthGraph x).Adj v u)]
  refine Nat.add_le_add (le_of_eq (by unfold EndPrices.touched EndPrices.bases bases; congr)) (h1.trans (Finset.card_le_card fun t ht => ?_))
  simp only [Finset.mem_filter, bases] at ht ⊢
  exact ⟨ht.1, by push Not; exact ht.2⟩

/-- **Rule 1'**. -/
theorem five (h : IsKS x) {v : V} (hv : r (orthGraph x) v ≤ 2) : k (orthGraph x) v + r (orthGraph x) v + 5 ≤ (bases (orthGraph x)).card := by
  have h1 := Interval.fiveGraph (orthGraph x) x (embedding h) (unc h) v (by unfold r mult bases at hv; convert hv)
  rw [← touched_card, ← Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => ∃ u ∈ t, (orthGraph x).Adj v u)]
  refine Nat.add_le_add (le_of_eq (by unfold EndPrices.touched EndPrices.bases bases; congr)) (h1.trans (Finset.card_le_card fun t ht => ?_))
  simp only [Finset.mem_filter, bases] at ht ⊢
  exact ⟨ht.1, by push Not; exact fun u hu a => ht.2.2 u hu a.2⟩

/-- **Rule 2**, the second line of (6) in 052d. -/
theorem pair (h : IsKS x) {u v : V} (huv : (orthGraph x).Adj u v) (hn : cn (orthGraph x) u v = ∅) :
    k (orthGraph x) u + k (orthGraph x) v + 4 ≤ (bases (orthGraph x)).card := by
  have h4 := noFourCycle (ks_rays h)
  have hp : Partner (orthGraph x) u v := ⟨huv, fun ⟨w, h1, h2⟩ => by
    have : w ∈ cn (orthGraph x) u v := mem_cn.2 ⟨h1.symm, h2.symm⟩
    rw [hn] at this; simp at this⟩
  have h1 := EndPrices.touched_union (noSquare h4) hp
  have h2 := rule2 (orthGraph x) x (embedding h) (unc h) u v hp.1 hp.2
  rw [touched_card, touched_card, numBases_eq, numBases_eq] at h1
  have h3 : (EndPrices.touched (orthGraph x) u ∪ EndPrices.touched (orthGraph x) v).card + 4 ≤ (bases (orthGraph x)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := bases (orthGraph x)) (fun t => (∃ w ∈ t, (orthGraph x).Adj u w) ∨ ∃ w ∈ t, (orthGraph x).Adj v w)]
    refine Nat.add_le_add (Finset.card_le_card fun t ht => ?_) (h2.trans (Finset.card_le_card fun t ht => ?_))
    · simp only [Finset.mem_union, EndPrices.touched, Finset.mem_filter] at ht ⊢
      rcases ht with ht | ht
      · exact ⟨ht.1, .inl ht.2⟩
      · exact ⟨ht.1, .inr ht.2⟩
    · simp only [Finset.mem_filter, bases] at ht ⊢
      refine ⟨ht.1, ?_⟩
      push Not
      exact ⟨fun w hw => (ht.2 w hw).1, fun w hw => (ht.2 w hw).2⟩
  omega

end TwoHoles
