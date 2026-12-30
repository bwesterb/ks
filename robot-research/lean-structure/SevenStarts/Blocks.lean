import SevenStarts.Table
import SevenStarts.Closure
import NoFourfold.Count

/-!
# Bases and right angles gained in one step

`S ⊆ S'` closed sets, `d = |S'| - |S|` between 3 and 6: at most `d - 2` new bases (`step_bases`) and at most
`d + f(d)` new right angles (`step_pairs`).  `Budget`: the sums over all steps, as one invariant.
-/

namespace SevenStarts

open Classical NoFourfold

section
variable {V : Type} {G : SimpleGraph V}

lemma pairs_comm (P Q : Finset V) : pairs G P Q = pairs G Q P := by
  unfold pairs; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [G.adj_comm]

lemma pairs_card (P Q : Finset V) :
    pairs G P Q = ((P ×ˢ Q).filter fun q => G.Adj q.1 q.2).card := by
  rw [Finset.card_filter, Finset.sum_product]; rfl

/-- Each vertex outside a closed set has at most one neighbour in it. -/
lemma Closed.one_neighbour {S : Finset V} (h : Closed G S) {v a b : V} (hv : v ∉ S) (ha : a ∈ S)
    (hb : b ∈ S) (va : G.Adj v a) (vb : G.Adj v b) : a = b := by
  by_contra ab; exact hv (h a ha b hb v ab va vb)

/-- **New right angles** (ordered pairs). -/
lemma step_pairs (hN : NoSquare G) {S S' : Finset V} (hS : Closed G S) (hSS : S ⊆ S')
    (h6 : (S' \ S).card ≤ 6) :
    pairs G S' S' ≤ pairs G S S + 2 * (S' \ S).card + 2 * tbl (S' \ S).card := by
  have h1 : pairs G (S' \ S) S ≤ (S' \ S).card := by
    unfold pairs
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.card_filter]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨ha, va⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, vb⟩ := Finset.mem_filter.1 hb
    exact hS.one_neighbour (Finset.mem_sdiff.1 hv).2 ha hb va vb
  have h2 := pairs_le hN h6
  have h3 : pairs G S' S' = pairs G S S + pairs G S (S' \ S) + (pairs G (S' \ S) S +
      pairs G (S' \ S) (S' \ S)) := by
    have s : ∀ g : V → ℕ, ∑ a ∈ S', g a = ∑ a ∈ S, g a + ∑ a ∈ S' \ S, g a := fun g => by
      rw [add_comm, Finset.sum_sdiff hSS]
    unfold pairs
    rw [s]
    simp only [s, Finset.sum_add_distrib]
  rw [pairs_comm S (S' \ S)] at h3
  omega

/-- Distinct triangles have no two common vertices: the ordered pairs inside `t ∩ U` for the different `t`
are different. -/
lemma sum_pairs_le (hN : NoSquare G) {N : Finset (Finset V)} (hT : ∀ t ∈ N, G.IsNClique 3 t)
    (U : Finset V) : ∑ t ∈ N, ((t ∩ U).card * (t ∩ U).card - (t ∩ U).card) ≤ pairs G U U := by
  rw [pairs_card]
  have h : N.biUnion (fun t => (t ∩ U).offDiag) ⊆ (U ×ˢ U).filter fun q => G.Adj q.1 q.2 := by
    intro q hq
    obtain ⟨t, ht, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨h1, h1'⟩ := Finset.mem_inter.1 h1
    obtain ⟨h2, h2'⟩ := Finset.mem_inter.1 h2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1', h2'⟩, (hT t ht).isClique h1 h2 h3⟩
  have h2 := Finset.card_le_card h
  rw [Finset.card_biUnion] at h2
  · simpa only [Finset.offDiag_card] using h2
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun q hq hq' => hst ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨h1', h2', -⟩ := Finset.mem_offDiag.1 hq'
    exact two_common hN hT hs ht h3 (Finset.mem_inter.1 h1).1 (Finset.mem_inter.1 h2).1
      (Finset.mem_inter.1 h1').1 (Finset.mem_inter.1 h2').1

variable [Fintype V]

/-- The bases inside `S`. -/
noncomputable def inside (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (G.cliqueFinset 3).filter (· ⊆ S)

lemma mem_inside {S t : Finset V} : t ∈ inside G S ↔ G.IsNClique 3 t ∧ t ⊆ S := by
  simp [inside, SimpleGraph.mem_cliqueFinset_iff]

/-- **New bases** (math-model 034: `3a + b ≤ f(d)`, `b ≤ d/2`). -/
lemma step_bases (hN : NoSquare G) {S S' : Finset V} (hS : Closed G S)
    (h3 : 3 ≤ (S' \ S).card) (h6 : (S' \ S).card ≤ 6) :
    (inside G S').card + 2 ≤ (inside G S).card + (S' \ S).card := by
  set U := S' \ S with hU
  set N := inside G S' \ inside G S with hNdef
  have hT : ∀ t ∈ N, G.IsNClique 3 t := fun t ht => (mem_inside.1 (Finset.mem_sdiff.1 ht).1).1
  have hsub : ∀ t ∈ N, t ⊆ S' := fun t ht => (mem_inside.1 (Finset.mem_sdiff.1 ht).1).2
  -- a new base has two or three new rays
  have split : ∀ t ∈ N, (t ∩ U).card + (t ∩ S).card = 3 := by
    intro t ht
    rw [← (hT t ht).card_eq, ← Finset.card_union_of_disjoint]
    · congr 1; ext z
      simp only [hU, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hz
        by_cases zS : z ∈ S
        · exact Or.inr ⟨hz, zS⟩
        · exact Or.inl ⟨hz, hsub t ht hz, zS⟩
    · refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 h1).2).2 (Finset.mem_inter.1 h2).2
  have two : ∀ t ∈ N, 2 ≤ (t ∩ U).card := by
    intro t ht
    by_contra hlt
    have h2 : 1 < (t ∩ S).card := by have := split t ht; omega
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 h2
    obtain ⟨ha, aS⟩ := Finset.mem_inter.1 ha
    obtain ⟨hb, bS⟩ := Finset.mem_inter.1 hb
    refine (Finset.mem_sdiff.1 ht).2 (mem_inside.2 ⟨hT t ht, fun z hz => ?_⟩)
    by_cases za : z = a
    · exact za ▸ aS
    by_cases zb : z = b
    · exact zb ▸ bS
    exact hS a aS b bS z ab ((hT t ht).isClique hz ha za) ((hT t ht).isClique hz hb zb)
  set N2 := N.filter fun t => (t ∩ U).card = 2 with hN2
  set N3 := N.filter fun t => ¬(t ∩ U).card = 2 with hN3
  have c0 : N2.card + N3.card = N.card := Finset.card_filter_add_card_filter_not _
  have c1 : 2 * N2.card + 6 * N3.card ≤ pairs G U U := by
    have h1 := sum_pairs_le hN hT U
    rw [← Finset.sum_filter_add_sum_filter_not N (fun t => (t ∩ U).card = 2)] at h1
    have e2 : ∑ t ∈ N2, ((t ∩ U).card * (t ∩ U).card - (t ∩ U).card) = ∑ t ∈ N2, 2 :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
    have e3 : ∑ t ∈ N3, ((t ∩ U).card * (t ∩ U).card - (t ∩ U).card) = ∑ t ∈ N3, 6 :=
      Finset.sum_congr rfl fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
        have h3 := two t h1
        have h4 := split t h1
        rw [show (t ∩ U).card = 3 by omega]
    rw [e2, e3] at h1
    simp only [Finset.sum_const, smul_eq_mul] at h1
    omega
  have c2 : 2 * N2.card ≤ U.card := by
    have h1 : N2.biUnion (fun t => t ∩ U) ⊆ U := fun z hz => by
      obtain ⟨t, -, hz⟩ := Finset.mem_biUnion.1 hz
      exact (Finset.mem_inter.1 hz).2
    have h2 := Finset.card_le_card h1
    rw [Finset.card_biUnion] at h2
    · have e2 : ∑ t ∈ N2, (t ∩ U).card = ∑ t ∈ N2, 2 :=
        Finset.sum_congr rfl fun t ht => (Finset.mem_filter.1 ht).2
      rw [e2, Finset.sum_const, smul_eq_mul] at h2
      omega
    · intro s hs t ht hst
      refine Finset.disjoint_left.2 fun p hp hp' => hst ?_
      have old : ∀ r ∈ N2, ∃ z ∈ r, z ∈ S := by
        intro r hr
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
        have := split r h1
        obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (r ∩ S).card)
        exact ⟨z, (Finset.mem_inter.1 hz).1, (Finset.mem_inter.1 hz).2⟩
      obtain ⟨z, zs, zS⟩ := old s hs
      obtain ⟨y, yt, yS⟩ := old t ht
      obtain ⟨ps, pU⟩ := Finset.mem_inter.1 hp
      obtain ⟨pt, -⟩ := Finset.mem_inter.1 hp'
      have pS := (Finset.mem_sdiff.1 pU).2
      have hs' := (Finset.mem_filter.1 hs).1
      have ht' := (Finset.mem_filter.1 ht).1
      have pz : p ≠ z := by rintro rfl; exact pS zS
      have py : p ≠ y := by rintro rfl; exact pS yS
      have zy := hS.one_neighbour pS zS yS ((hT s hs').isClique ps zs pz)
        ((hT t ht').isClique pt yt py)
      exact two_common hN hT hs' ht' pz ps zs pt (zy ▸ yt)
  have c3 : (inside G S').card ≤ (inside G S).card + N.card := by
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := inside G S) (s₂ := inside G S'))
    rw [← Finset.union_sdiff_self_eq_union] at this
    exact this.trans (Finset.card_union_le _ _)
  have c4 := pairs_le hN h6
  generalize U.card = d at *
  interval_cases d <;> simp only [tbl] at c4 <;> omega

/-- **The budget after `s` starts**: `|S| ≥ 3 + 3s`, and if at most three vertices more than that were
gained, `T(S) ≤ |S| - 2 - 2s` and `2 M(S) ≤ 5 |S| - 9 - 3s`. -/
def Budget (G : SimpleGraph V) (s : ℕ) (S : Finset V) : Prop :=
  3 + 3 * s ≤ S.card ∧ (S.card ≤ 3 * s + 6 →
    (inside G S).card + 2 + 2 * s ≤ S.card ∧ pairs G S S + 9 + 3 * s ≤ 5 * S.card)

lemma budget_zero {B : Finset V} (hB : G.IsNClique 3 B) : Budget G 0 B := by
  have h3 := hB.card_eq
  refine ⟨by omega, fun _ => ⟨?_, ?_⟩⟩
  · have : inside G B ⊆ {B} := fun t ht => by
      obtain ⟨h1, h2⟩ := mem_inside.1 ht
      exact Finset.mem_singleton.2 (Finset.eq_of_subset_of_card_le h2 (by rw [h3, h1.card_eq]))
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    omega
  · have : pairs G B B ≤ 6 := by
      rw [pairs_card]
      have h : ((B ×ˢ B).filter fun q => G.Adj q.1 q.2) ⊆ B.offDiag := fun q hq => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
        obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
        exact Finset.mem_offDiag.2 ⟨h3, h4, h2.ne⟩
      have := Finset.card_le_card h
      rwa [Finset.offDiag_card, h3] at this
    omega

lemma budget_step (hN : NoSquare G) {s : ℕ} {S S' : Finset V} (hS : Closed G S) (hSS : S ⊆ S')
    (hc : S.card + 3 ≤ S'.card) (h : Budget G s S) : Budget G (s + 1) S' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, fun h3 => ?_⟩
  obtain ⟨h4, h5⟩ := h2 (by omega)
  have e := Finset.card_sdiff_of_subset hSS
  have p := step_pairs hN hS hSS (by omega)
  have b := step_bases hN hS (S' := S') (by omega) (by omega)
  have f : 2 * tbl (S' \ S).card + 3 ≤ 3 * (S' \ S).card := by
    have a1 : 3 ≤ (S' \ S).card := by omega
    have a2 : (S' \ S).card ≤ 6 := by omega
    generalize (S' \ S).card = d at *
    interval_cases d <;> simp [tbl]
  constructor <;> omega

end

end SevenStarts
