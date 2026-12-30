import FourStarts.Facts
import FiveStarts.Main

/-!
# One greedy step (math-model 034f)

`S ⊆ S'` closed, `D = S' \ S` the block, `a = |new3|` triangles inside `D`, `b = |new2|` bases with one vertex in `S`.
`cc_tau`: `cc G D v` = twice the number of triangles inside `D` through `v`.  `hole`: vertices of `D` in no base
inside `S'`; `unc_step`: every such vertex needs a base of the second kind in a later step.
`many`: vertices of `D` in one base only with at least three neighbours outside it.
-/

namespace FourStarts

open Classical NoFourfold SevenStarts SixStarts FiveStarts

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S S' : Finset V}

/-- Vertices of `S` in no base inside `S`. -/
noncomputable def unc (G : SimpleGraph V) (S : Finset V) : Finset V := S.filter fun v => ∀ t ∈ inside G S, v ∉ t
/-- Vertices of the block in no base inside `S'`. -/
noncomputable def hole (G : SimpleGraph V) (S S' : Finset V) : Finset V :=
  (S' \ S).filter fun v => ∀ t ∈ inside G S', v ∉ t
/-- The number of triangles inside the block through `v`. -/
noncomputable def tau (G : SimpleGraph V) (S S' : Finset V) (v : V) : ℕ := ((new3 G S S').filter fun t => v ∈ t).card

lemma card_two {t : Finset V} (ht : t ∈ new2 G S S') : (t ∩ (S' \ S)).card = 2 := (Finset.mem_filter.1 ht).2

lemma new_of {t : Finset V} {v : V} (ht : t ∈ inside G S') (hv : v ∈ t) (vS : v ∉ S) : t ∈ new G S S' :=
  Finset.mem_sdiff.2 ⟨ht, fun h => vS ((mem_inside.1 h).2 hv)⟩

lemma new_or {t : Finset V} (ht : t ∈ new G S S') : t ∈ new2 G S S' ∨ t ∈ new3 G S S' := by
  by_cases h : (t ∩ (S' \ S)).card = 2
  · exact Or.inl (Finset.mem_filter.2 ⟨ht, h⟩)
  · exact Or.inr (Finset.mem_filter.2 ⟨ht, h⟩)

lemma unc_step (hS : Closed G S) (hSS : S ⊆ S') :
    (unc G S).card + (hole G S S').card ≤ (unc G S').card + (new2 G S S').card := by
  have c1 : ((new2 G S S').biUnion fun t => t ∩ S).card ≤ (new2 G S S').card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans (by simp))
    have := new_split (Finset.mem_filter.1 ht).1
    have := card_two ht; omega
  have dj : Disjoint (unc G S) (hole G S S') := Finset.disjoint_left.2 fun v h1 h2 =>
    (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  rw [← Finset.card_union_of_disjoint dj]
  refine (Finset.card_le_card (t := unc G S' ∪ (new2 G S S').biUnion fun t => t ∩ S) fun v hv => ?_).trans
    ((Finset.card_union_le _ _).trans (by omega))
  rcases Finset.mem_union.1 hv with hv | hv
  · obtain ⟨vS, h⟩ := Finset.mem_filter.1 hv
    by_cases hc : ∀ t ∈ inside G S', v ∉ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hSS vS, hc⟩)
    · push Not at hc
      obtain ⟨t, ht, vt⟩ := hc
      have hn : t ∈ new G S S' := Finset.mem_sdiff.2 ⟨ht, fun h' => h t h' vt⟩
      have h1 : 0 < (t ∩ S).card := Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨vt, vS⟩⟩
      have h2 := new_split hn
      have h3 := new_two hS hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_filter.2 ⟨hn, by omega⟩,
        Finset.mem_inter.2 ⟨vt, vS⟩⟩)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, h2⟩)

section
variable (hN : NoSquare G) (hS : Closed G S)
include hN hS

lemma cc_tau {v : V} (hv : v ∈ S' \ S) : cc G (S' \ S) v = 2 * tau G S S' v := by
  have cl3 : ∀ t ∈ new3 G S S', G.IsNClique 3 t := fun t ht => (new_clique (Finset.mem_filter.1 ht).1).1
  have e : ((S' \ S).filter fun w => G.Adj v w ∧ ∃ z ∈ S' \ S, G.Adj v z ∧ G.Adj w z) =
      ((new3 G S S').filter fun t => v ∈ t).biUnion fun t => t.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨hw, vw, z, hz, vz, wz⟩
      have sub : ({v, w, z} : Finset V) ⊆ S' \ S := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have c : G.IsNClique 3 {v, w, z} := SimpleGraph.is3Clique_triple_iff.2 ⟨vw, vz, wz⟩
      refine ⟨{v, w, z}, ⟨Finset.mem_filter.2 ⟨new_of (v := v) (mem_inside.2 ⟨c, sub.trans Finset.sdiff_subset⟩)
        (by simp) (Finset.mem_sdiff.1 hv).2, ?_⟩, by simp⟩, vw.ne', by simp⟩
      rw [Finset.inter_eq_left.2 sub, c.card_eq]; norm_num
    · rintro ⟨t, ⟨ht, vt⟩, wv, wt⟩
      obtain ⟨z, vz, wz, e⟩ := TakeOver.third (cl3 t ht) vt wt wv.symm
      have sub := new3_sub hS ht
      exact ⟨sub wt, (cl3 t ht).isClique vt wt wv.symm, z, sub (e ▸ by simp), vz, wz⟩
  unfold cc tau
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul, mul_comm]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    rw [Finset.card_erase_of_mem h2, (cl3 t h1).card_eq]
  · intro s hs t ht hst
    obtain ⟨hs, vs⟩ := Finset.mem_filter.1 hs
    obtain ⟨ht, vt⟩ := Finset.mem_filter.1 ht
    refine Finset.disjoint_left.2 fun u h1 h2 => hst ?_
    obtain ⟨uv, us⟩ := Finset.mem_erase.1 h1
    exact two_common hN (T := new3 G S S') cl3 hs ht uv us vs (Finset.mem_erase.1 h2).2 vt

lemma sumcc_eq : sumcc G (S' \ S) = 6 * (new3 G S S').card := by
  have h : ∑ v ∈ S' \ S, tau G S S' v = 3 * (new3 G S S').card := by
    unfold tau
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Finset.card_filter, ← (new_clique (Finset.mem_filter.1 ht).1).1.card_eq]
    congr 1; ext v
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨new3_sub hS ht h, h⟩⟩
  unfold sumcc
  rw [Finset.sum_congr rfl fun v hv => cc_tau hN hS hv, ← Finset.mul_sum, h]; ring

omit hN hS in
lemma covered_or {v : V} (hv : v ∈ S' \ S) : v ∈ hole G S S' ∨ (∃ t ∈ new2 G S S', v ∈ t ∩ (S' \ S)) ∨
    ∃ t ∈ new3 G S S', v ∈ t := by
  by_cases h : ∀ t ∈ inside G S', v ∉ t
  · exact Or.inl (Finset.mem_filter.2 ⟨hv, h⟩)
  · push Not at h
    obtain ⟨t, ht, vt⟩ := h
    rcases new_or (new_of ht vt (Finset.mem_sdiff.1 hv).2) with h | h
    · exact Or.inr (Or.inl ⟨t, h, Finset.mem_inter.2 ⟨vt, hv⟩⟩)
    · exact Or.inr (Or.inr ⟨t, h, vt⟩)

omit hN hS in
lemma two_le : ((new2 G S S').biUnion fun t => t ∩ (S' \ S)).card ≤ 2 * (new2 G S S').card := by
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 2 fun t ht => (card_two ht).le).trans ?_)
  rw [smul_eq_mul, mul_comm]

omit hN hS in
lemma hole_one : (S' \ S).card ≤ 3 * (new3 G S S').card + 2 * (new2 G S S').card + (hole G S S').card := by
  have t3 : ((new3 G S S').biUnion id).card ≤ 3 * (new3 G S S').card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 3 fun t ht =>
      (new_clique (Finset.mem_filter.1 ht).1).1.card_eq.le).trans ?_)
    rw [smul_eq_mul, mul_comm]; exact le_rfl
  have := two_le (G := G) (S := S) (S' := S')
  refine (Finset.card_le_card (t := hole G S S' ∪ ((new2 G S S').biUnion (fun t => t ∩ (S' \ S)) ∪
    (new3 G S S').biUnion id)) fun v hv => ?_).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add_left (Finset.card_union_le _ _) _).trans (by omega)))
  rcases covered_or hv with h | ⟨t, h, ht⟩ | ⟨t, h, ht⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, h, ht⟩))
  · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, h, ht⟩))

lemma lone_or {v : V} (hv : v ∈ lone G (S' \ S)) : v ∈ hole G S S' ∨ ∃ t ∈ new2 G S S', v ∈ t ∩ (S' \ S) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  rcases covered_or h1 with h | h | ⟨t, h, ht⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [cc_tau hN hS h1] at h2
    have : 0 < tau G S S' v := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨h, ht⟩⟩
    omega

lemma hole_two : (lone G (S' \ S)).card ≤ 2 * (new2 G S S').card + (hole G S S').card := by
  have := two_le (G := G) (S := S) (S' := S')
  refine (Finset.card_le_card (t := hole G S S' ∪ (new2 G S S').biUnion fun t => t ∩ (S' \ S)) fun v hv =>
    ?_).trans ((Finset.card_union_le _ _).trans (by omega))
  rcases lone_or hN hS hv with h | ⟨t, h, ht⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, h, ht⟩)

lemma hole_three (ha : ∀ a ∈ lone G (S' \ S), ∀ b ∈ lone G (S' \ S), ¬G.Adj a b) :
    (lone G (S' \ S)).card ≤ (new2 G S S').card + (hole G S S').card := by
  have c1 : ((new2 G S S').biUnion fun t => t ∩ (S' \ S) ∩ lone G (S' \ S)).card ≤ (new2 G S S').card := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ 1 fun t ht => ?_).trans (by simp))
    refine Finset.card_le_one.2 fun p hp q hq => ?_
    by_contra pq
    obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
    obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hq
    exact ha p p2 q q2 (new2_pr ht p1 q1 pq).2.2.1
  refine (Finset.card_le_card (t := hole G S S' ∪ (new2 G S S').biUnion fun t => t ∩ (S' \ S) ∩ lone G (S' \ S))
    fun v hv => ?_).trans ((Finset.card_union_le _ _).trans (by omega))
  rcases lone_or hN hS hv with h | ⟨t, h, ht⟩
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, h, Finset.mem_inter.2 ⟨ht, hv⟩⟩)

omit hN hS in
/-- In the last phase every vertex of the block is covered. -/
lemma hole_last (hG : Rich G) (hS' : Closed G S') (hSS : S ⊆ S') (hb : OnB G S) : (hole G S S').card = 0 := by
  refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun v hv => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  obtain ⟨vS', vS⟩ := Finset.mem_sdiff.1 h1
  obtain ⟨a, b, va, vb, ab⟩ := hG.in_triangle v
  have key : ∀ w, G.Adj v w → w ∈ S' := fun w vw => by
    by_cases wS : w ∈ S
    · exact hSS wS
    · obtain ⟨s, hs, ws⟩ := hb w wS
      exact hS' s (hSS hs) v vS' w (by rintro rfl; exact vS hs) ws vw.symm
  refine h2 {v, a, b} (mem_inside.2 ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨va, vb, ab⟩, ?_⟩) (by simp)
  intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [vS', key _ va, key _ vb]

/-- Vertices with many further neighbours: `m` = excess of the bases, `3 = 3|T| - n`. -/
lemma many (hcov : ∀ v, Covered (G.cliqueFinset 3) v) (hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 3) {c : ℕ}
    (h : moree G (S' \ S) ≤ 3 → c + 3 ≤ (busyy G (S' \ S)).card + moree G (S' \ S)) :
    ∃ Z : Finset V, c ≤ Z.card + (bare G S (S' \ S)).card ∧
      ∀ v ∈ Z, kk (G.cliqueFinset 3) v = 1 ∧ 3 ≤ mm G (G.cliqueFinset 3) v := by
  have hT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  set T := G.cliqueFinset 3 with hTT
  set D := S' \ S with hD
  have k1 : ∀ v, 1 ≤ kk T v := fun v => FlatBudget.covered_iff.1 (hcov v)
  have tk : ∀ v ∈ D, tau G S S' v ≤ kk T v := fun v _ => Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact FlatBudget.mem_through.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 (new_clique (Finset.mem_filter.1 h1).1).1, h2⟩
  have ex : ∑ v, (kk T v - 1) = 3 := by
    have a : ∑ v, kk T v = 3 * T.card := SevenStarts.sum_through hT
    have b : ∑ v, (kk T v - 1) + ∑ v : V, 1 = ∑ v, kk T v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by have := k1 v; omega
    rw [← Finset.card_eq_sum_ones, Finset.card_univ] at b
    omega
  have le : ((busyy G D).filter fun v => ¬kk T v = 1).card + moree G D ≤ 3 := by
    have e1 : ((busyy G D).filter fun v => ¬kk T v = 1).card =
        ∑ v ∈ D, if (cc G D v ≤ 2 ∧ 4 ≤ dg G D v) ∧ ¬kk T v = 1 then 1 else 0 := by
      unfold busyy; rw [Finset.filter_filter, Finset.card_filter]
    rw [e1, moree, ← Finset.sum_add_distrib, ← ex]
    refine (Finset.sum_le_sum fun v hv => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ D))
    have h1 := cc_tau hN hS hv
    have h2 := tk v hv
    have h3 := k1 v
    rw [← hD] at h1
    split_ifs with hh <;> omega
  have := h (by omega)
  have sp := Finset.card_filter_add_card_filter_not (s := busyy G D) fun v => kk T v = 1
  refine ⟨((busyy G D).filter fun v => kk T v = 1) \ bare G S D, ?_, fun v hv => ?_⟩
  · have := Finset.le_card_sdiff (bare G S D) ((busyy G D).filter fun v => kk T v = 1)
    omega
  · obtain ⟨h1, nb⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨h1, kv⟩ := Finset.mem_filter.1 h1
    obtain ⟨vD, -, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨kv, ?_⟩
    have hs : ∃ s ∈ S, G.Adj v s := by
      by_contra hn; push Not at hn; exact nb (mem_bare.2 ⟨vD, hn⟩)
    obtain ⟨s, hs, vs⟩ := hs
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 kv
    obtain ⟨tT, vt⟩ := FlatBudget.mem_through.1 (ht ▸ Finset.mem_singleton_self t)
    have sD : s ∉ D.filter (G.Adj v) := fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2 hs
    have c5 : 5 ≤ (insert s (D.filter (G.Adj v))).card := by
      rw [Finset.card_insert_of_notMem sD]
      have h4 : 4 ≤ (D.filter (G.Adj v)).card := h4
      omega
    have sub : insert s (D.filter (G.Adj v)) \ t.erase v ⊆ FlatBudget.ext G T v := by
      intro u hu
      obtain ⟨hu, ut⟩ := Finset.mem_sdiff.1 hu
      have vu : G.Adj v u := by
        rcases Finset.mem_insert.1 hu with rfl | hu
        exacts [vs, (Finset.mem_filter.1 hu).2]
      refine FlatBudget.mem_ext.2 ⟨⟨vu, fun r hr vr ur => ut ?_⟩, hcov v, hcov u⟩
      have : r ∈ through T v := FlatBudget.mem_through.2 ⟨hr, vr⟩
      rw [ht, Finset.mem_singleton] at this
      exact Finset.mem_erase.2 ⟨vu.ne', this ▸ ur⟩
    have h5 := Finset.card_le_card sub
    have h6 := Finset.le_card_sdiff (t.erase v) (insert s (D.filter (G.Adj v)))
    rw [Finset.card_erase_of_mem vt, (hT t tT).card_eq] at h6
    unfold mm; omega

end

end

end FourStarts
