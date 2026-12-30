import FlatFits.Statement
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Obstruction A is forced: ten edges on eight vertices

A graph with degrees at most 3, without triangles and without rings of four, with at most 8 vertices
and at least 10 edges contains obstruction A; so does one with at most 9 vertices and at least 12
edges.  Counting proof, no enumeration.
-/

open SimpleGraph Finset

namespace FlatFits

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbours and second neighbours of `v` are different vertices. -/
theorem ball_card (G : SimpleGraph V) [DecidableRel G.Adj] (h : NoShortRing G) (v : V) :
    1 + ∑ u ∈ G.neighborFinset v, G.degree u ≤ Fintype.card V := by
  let S : V → Finset V := fun u => (G.neighborFinset u).erase v
  have hd : ((G.neighborFinset v : Finset V) : Set V).PairwiseDisjoint S := by
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    simp only [S, mem_coe, mem_erase, mem_neighborFinset] at ha hb hc hc'
    exact hc.1 (h.four a b hab c v hc.2 hc'.2 ha.symm hb.symm)
  have hU : Disjoint (insert v (G.neighborFinset v)) ((G.neighborFinset v).biUnion S) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [S, mem_biUnion, mem_insert, mem_erase, mem_neighborFinset] at hc hc'
    obtain ⟨u, hu, hcv, huc⟩ := hc'
    exact h.three v u c hu huc (hc.resolve_left hcv)
  have h1 := Finset.card_le_univ (insert v (G.neighborFinset v) ∪ (G.neighborFinset v).biUnion S)
  rw [card_union_of_disjoint hU, card_insert_of_notMem (by simp), card_biUnion hd] at h1
  have h2 : ∑ u ∈ G.neighborFinset v, G.degree u =
      ∑ u ∈ G.neighborFinset v, ((S u).card + 1) := by
    refine sum_congr rfl fun u hu => ?_
    rw [mem_neighborFinset] at hu
    simp only [S]
    rw [card_erase_add_one (by simpa using hu.symm), card_neighborFinset_eq_degree]
  rw [h2, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

set_option maxHeartbeats 1000000 in
/-- **Ten edges on eight vertices force obstruction A.** -/
theorem eight_ten (G : SimpleGraph V) [DecidableRel G.Adj] (h : NoShortRing G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hV : Fintype.card V ≤ 8) (he : 10 ≤ G.edgeFinset.card) :
    obsA ⊑ G := by
  -- `D`: the vertices of degree 3; `f`: how much is missing to degree 3
  let D : Finset V := univ.filter fun v => G.degree v = 3
  let f : V → ℕ := fun v => 3 - G.degree v
  have hD : ∀ v, v ∈ D ↔ G.degree v = 3 := fun v => by simp [D]
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hfs : ∑ v, f v + ∑ v, G.degree v = 3 * Fintype.card V := by
    rw [← sum_add_distrib, sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg v)]
    simp [mul_comm]
  have hcD : D.card + Dᶜ.card = Fintype.card V := card_add_card_compl D
  have hf1 : Dᶜ.card ≤ ∑ v ∈ Dᶜ, f v := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun v hv => ?_
    rw [mem_compl, hD] at hv
    have := hdeg v
    simp only [f]; omega
  have hf0 : ∑ v ∈ D, f v = 0 := sum_eq_zero fun v hv => by
    rw [hD] at hv; simp [f, hv]
  have hsplit : ∑ v ∈ D, f v + ∑ v ∈ Dᶜ, f v = ∑ v, f v := sum_add_sum_compl D f
  -- each vertex of degree 3 misses at least 2 among its neighbours
  have hlow : ∀ v ∈ D, 2 ≤ ∑ u ∈ G.neighborFinset v, f u := by
    intro v hv
    have h1 := ball_card G h v
    have h2 : ∑ u ∈ G.neighborFinset v, f u + ∑ u ∈ G.neighborFinset v, G.degree u = 9 := by
      rw [← sum_add_distrib, sum_congr rfl fun v _ => Nat.sub_add_cancel (hdeg v), sum_const,
        card_neighborFinset_eq_degree, (hD v).1 hv]; rfl
    omega
  -- the same sum from the other side
  have hswap : ∑ v ∈ D, ∑ u ∈ G.neighborFinset v, f u =
      ∑ u, f u * (G.neighborFinset u ∩ D).card := by
    have : ∀ v ∈ D, ∑ u ∈ G.neighborFinset v, f u = ∑ u, if G.Adj v u then f u else 0 := by
      intro v _
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext u; simp
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext v; simp [G.adj_comm, and_comm]
  have hle : ∀ u, (G.neighborFinset u ∩ D).card ≤ G.degree u := fun u =>
    (card_le_card inter_subset_left).trans_eq (card_neighborFinset_eq_degree _ _)
  have hup : ∀ u ∈ Dᶜ, f u * (G.neighborFinset u ∩ D).card ≤ 2 := by
    intro u hu
    rw [mem_compl, hD] at hu
    have h1 := hdeg u
    have h2 := hle u
    simp only [f]
    interval_cases hq : G.degree u
    · omega
    · omega
    · omega
    · exact absurd rfl hu
  have hzero : ∑ u ∈ D, f u * (G.neighborFinset u ∩ D).card = 0 := sum_eq_zero fun v hv => by
    rw [hD] at hv; simp [f, hv]
  have hs2 := sum_add_sum_compl D fun u => f u * (G.neighborFinset u ∩ D).card
  have hB1 : D.card * 2 ≤ ∑ v ∈ D, ∑ u ∈ G.neighborFinset v, f u := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hlow
  have hB2 : ∑ u ∈ Dᶜ, f u * (G.neighborFinset u ∩ D).card ≤ Dᶜ.card * 2 := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hup
  -- hence four vertices of degree 3, four of degree 2, and equality everywhere
  have c1 : D.card = 4 := by omega
  have c2 : Dᶜ.card = 4 := by omega
  have ff : ∀ u ∈ Dᶜ, f u = 1 := by
    have e : ∑ v ∈ Dᶜ, 1 = ∑ v ∈ Dᶜ, f v := by simp; omega
    have := (sum_eq_sum_iff_of_le (s := Dᶜ) (f := fun _ => 1) (g := f) fun v hv => by
      rw [mem_compl, hD] at hv
      have := hdeg v
      simp only [f]; omega).1 e
    exact fun u hu => (this u hu).symm
  have e2 : ∀ u ∈ Dᶜ, f u * (G.neighborFinset u ∩ D).card = 2 := by
    refine (sum_eq_sum_iff_of_le (g := fun _ => 2) hup).1 ?_
    rw [sum_const, smul_eq_mul]; omega
  have e3 : ∀ v ∈ D, ∑ u ∈ G.neighborFinset v, f u = 2 := by
    have := (sum_eq_sum_iff_of_le (s := D) (f := fun _ => 2)
      (g := fun v => ∑ u ∈ G.neighborFinset v, f u) hlow).1
        (by rw [sum_const, smul_eq_mul]; omega)
    exact fun v hv => (this v hv).symm
  -- neighbours of a vertex of degree 3: two outside `D`, one inside
  have out2 : ∀ v ∈ D, (G.neighborFinset v \ D).card = 2 := by
    intro v hv
    rw [← e3 v hv, ← sum_sdiff (inter_subset_left : G.neighborFinset v ∩ D ⊆ _),
      sdiff_inter_self_left, sum_eq_zero (s := G.neighborFinset v ∩ D) fun u hu => by
        have := (hD u).1 (mem_inter.1 hu).2; simp [f, this], add_zero, card_eq_sum_ones]
    exact sum_congr rfl fun u hu => (ff u (mem_compl.2 (mem_sdiff.1 hu).2)).symm
  have in1 : ∀ v ∈ D, (G.neighborFinset v ∩ D).card = 1 := by
    intro v hv
    have := card_sdiff_add_card_inter (G.neighborFinset v) D
    rw [out2 v hv, card_neighborFinset_eq_degree, (hD v).1 hv] at this
    omega
  have uniq : ∀ v ∈ D, ∀ a ∈ D, ∀ b ∈ D, G.Adj v a → G.Adj v b → a = b := by
    intro v hv a ha b hb h1 h2
    exact card_le_one.1 (in1 v hv).le a (by simp [h1, ha]) b (by simp [h2, hb])
  have mate : ∀ v ∈ D, ∃ a ∈ D, G.Adj v a := by
    intro v hv
    obtain ⟨a, ha⟩ := card_pos.1 (by rw [in1 v hv]; norm_num : 0 < (G.neighborFinset v ∩ D).card)
    exact ⟨a, by simpa [and_comm] using ha⟩
  have two : ∀ v ∈ D, ∃ p q, p ≠ q ∧ p ∉ D ∧ q ∉ D ∧ G.Adj v p ∧ G.Adj v q := by
    intro v hv
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 (out2 v hv)
    have hp : p ∈ G.neighborFinset v \ D := by rw [e]; simp
    have hq : q ∈ G.neighborFinset v \ D := by rw [e]; simp
    simp only [mem_sdiff, mem_neighborFinset] at hp hq
    exact ⟨p, q, hpq, hp.2, hq.2, hp.1, hq.1⟩
  obtain ⟨a, ha⟩ := card_pos.1 (by rw [c1]; norm_num : 0 < D.card)
  obtain ⟨b, hb, ab⟩ := mate a ha
  obtain ⟨p, q, pq, hp, hq, ap, aq⟩ := two a ha
  obtain ⟨r, s, rs, hr, hs, br, bs⟩ := two b hb
  have pr : p ≠ r := by rintro rfl; exact h.three a b p ab br ap
  have ps : p ≠ s := by rintro rfl; exact h.three a b p ab bs ap
  have qr : q ≠ r := by rintro rfl; exact h.three a b q ab br aq
  have qs : q ≠ s := by rintro rfl; exact h.three a b q ab bs aq
  have hall : ∀ u, u ∉ D → u = p ∨ u = q ∨ u = r ∨ u = s := by
    have : ({p, q, r, s} : Finset V) = Dᶜ := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rw [mem_compl]
        rcases hu with rfl | rfl | rfl | rfl <;> assumption
      · rw [c2, card_insert_of_notMem (by simp [pq, pr, ps]),
          card_insert_of_notMem (by simp [qr, qs]), card_pair rs]
    intro u hu
    have : u ∈ ({p, q, r, s} : Finset V) := by rw [this]; exact mem_compl.2 hu
    simpa using this
  obtain ⟨c, hc, ca, cb⟩ : ∃ c ∈ D, c ≠ a ∧ c ≠ b := by
    obtain ⟨c, hc⟩ := card_pos.1 (by
      have := le_card_sdiff {a, b} D
      rw [c1, card_pair ab.ne] at this
      omega : 0 < (D \ {a, b}).card)
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hc
    exact ⟨c, hc.1, hc.2.1, hc.2.2⟩
  obtain ⟨d, hd, cd⟩ := mate c hc
  have da : d ≠ a := by rintro rfl; exact cb (uniq d ha c hc b hb cd.symm ab)
  have db : d ≠ b := by rintro rfl; exact ca (uniq d hb c hc a ha cd.symm ab.symm)
  -- a third vertex of `D` is joined to one of `p, q` and one of `r, s`
  have pick : ∀ e ∈ D, e ≠ a → e ≠ b → (G.Adj e p ∨ G.Adj e q) ∧ (G.Adj e r ∨ G.Adj e s) := by
    intro e he ea eb
    obtain ⟨u, w, uw, hu, hw, eu, ew⟩ := two e he
    have n1 : ¬(G.Adj e p ∧ G.Adj e q) := fun k => pq (h.four a e ea.symm p q ap k.1 aq k.2)
    have n2 : ¬(G.Adj e r ∧ G.Adj e s) := fun k => rs (h.four b e eb.symm r s br k.1 bs k.2)
    refine ⟨?_, ?_⟩
    · by_contra k
      rw [not_or] at k
      have ur := (hall u hu).resolve_left (fun e => k.1 (e ▸ eu))
      have ur := ur.resolve_left (fun e => k.2 (e ▸ eu))
      have wr := (hall w hw).resolve_left (fun e => k.1 (e ▸ ew))
      have wr := wr.resolve_left (fun e => k.2 (e ▸ ew))
      rcases ur with e1 | e1 <;> rcases wr with e2 | e2
      · exact uw (e1.trans e2.symm)
      · exact n2 ⟨e1 ▸ eu, e2 ▸ ew⟩
      · exact n2 ⟨e2 ▸ ew, e1 ▸ eu⟩
      · exact uw (e1.trans e2.symm)
    · by_contra k
      rw [not_or] at k
      have h1 : u = p ∨ u = q := by
        rcases hall u hu with e | e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd (e ▸ eu) k.1
        · exact absurd (e ▸ eu) k.2
      have h2 : w = p ∨ w = q := by
        rcases hall w hw with e | e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · exact absurd (e ▸ ew) k.1
        · exact absurd (e ▸ ew) k.2
      rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
      · exact uw (e1.trans e2.symm)
      · exact n1 ⟨e1 ▸ eu, e2 ▸ ew⟩
      · exact n1 ⟨e2 ▸ ew, e1 ▸ eu⟩
      · exact uw (e1.trans e2.symm)
  have np : ∀ u, G.Adj c u → ¬G.Adj d u := fun u h1 h2 => h.three c d u cd h2 h1
  obtain ⟨c1', c2'⟩ := pick c hc ca cb
  obtain ⟨d1', d2'⟩ := pick d hd da db
  -- the names of `p, q` and of `r, s` can be exchanged
  have fin : ∀ p q r s, p ≠ q → r ≠ s → p ∉ D → q ∉ D → r ∉ D → s ∉ D → p ≠ r → p ≠ s → q ≠ r →
      q ≠ s → G.Adj a p → G.Adj a q → G.Adj b r → G.Adj b s → G.Adj c p → G.Adj c r → G.Adj d q →
      G.Adj d s → obsA ⊑ G := by
    intro p q r s pq rs hp hq hr hs pr ps qr qs ap aq br bs cp cr dq ds
    have nD : ∀ {u w}, u ∈ D → w ∉ D → u ≠ w := fun h1 h2 e => h2 (e ▸ h1)
    let g : Fin 8 → V := ![s, r, q, p, a, c, d, b]
    have adj : ∀ i j : Fin 8, (i.val, j.val) ∈ edgesA → G.Adj (g i) (g j) := by
      intro i j hij
      simp only [edgesA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
      have hh : (i = 0 ∧ j = 6) ∨ (i = 0 ∧ j = 7) ∨ (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 7) ∨
          (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) ∨
          (i = 4 ∧ j = 7) ∨ (i = 5 ∧ j = 6) := by
        simp only [Fin.ext_iff]; exact hij
      rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ds.symm
      · exact bs.symm
      · exact cr.symm
      · exact br.symm
      · exact aq.symm
      · exact dq.symm
      · exact ap.symm
      · exact cp.symm
      · exact ab
      · exact cd
    have inj : g.Injective := by
      have : List.Nodup [s, r, q, p, a, c, d, b] := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨rs.symm, qs.symm, ps.symm, (nD ha hs).symm, (nD hc hs).symm, (nD hd hs).symm,
          (nD hb hs).symm⟩, ⟨qr.symm, pr.symm, (nD ha hr).symm, (nD hc hr).symm, (nD hd hr).symm,
          (nD hb hr).symm⟩, ⟨pq.symm, (nD ha hq).symm, (nD hc hq).symm, (nD hd hq).symm,
          (nD hb hq).symm⟩, ⟨(nD ha hp).symm, (nD hc hp).symm, (nD hd hp).symm, (nD hb hp).symm⟩,
          ⟨ca.symm, da.symm, ab.ne⟩, ⟨cd.ne, cb⟩, db⟩
      exact List.nodup_ofFn.1 (by simpa [g, List.ofFn_succ] using this)
    exact ⟨⟨⟨g, fun {i j} hij => hij.2.elim (adj i j) fun k => (adj j i k).symm⟩, inj⟩⟩
  rcases c1' with cp | cq <;> rcases c2' with cr | cs
  · exact fin p q r s pq rs hp hq hr hs pr ps qr qs ap aq br bs cp cr
      (d1'.resolve_left (np p cp)) (d2'.resolve_left (np r cr))
  · exact fin p q s r pq rs.symm hp hq hs hr ps pr qs qr ap aq bs br cp cs
      (d1'.resolve_left (np p cp)) (d2'.resolve_right (np s cs))
  · exact fin q p r s pq.symm rs hq hp hr hs qr qs pr ps aq ap br bs cq cr
      (d1'.resolve_right (np q cq)) (d2'.resolve_left (np r cr))
  · exact fin q p s r pq.symm rs.symm hq hp hs hr qs qr ps pr aq ap bs br cq cs
      (d1'.resolve_right (np q cq)) (d2'.resolve_right (np s cs))

theorem NoShortRing.induce {V : Type*} {G : SimpleGraph V} (h : NoShortRing G) (S : Set V) :
    NoShortRing (G.induce S) where
  three a b c h1 h2 h3 := h.three a b c h1 h2 h3
  four a b hab c d h1 h2 h3 h4 :=
    Subtype.ext (h.four a b (fun q => hab (Subtype.ext q)) c d h1 h2 h3 h4)

/-- **Twelve edges on nine vertices force obstruction A**: take away a vertex of degree at most 2. -/
theorem nine_twelve (G : SimpleGraph V) [DecidableRel G.Adj] (h : NoShortRing G)
    (hdeg : ∀ v, G.degree v ≤ 3) (hV : Fintype.card V ≤ 9) (he : 12 ≤ G.edgeFinset.card) :
    obsA ⊑ G := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  by_cases h8 : Fintype.card V ≤ 8
  · exact eight_ten G h hdeg h8 (by omega)
  by_cases h27 : 14 ≤ G.edgeFinset.card
  · have : ∑ v, G.degree v ≤ ∑ _v : V, 3 := sum_le_sum fun v _ => hdeg v
    simp only [sum_const, smul_eq_mul, card_univ] at this
    omega
  obtain ⟨v, hv⟩ : ∃ v, G.degree v ≤ 2 := by
    by_contra hc
    push Not at hc
    have : ∑ _v : V, 3 ≤ ∑ v, G.degree v := sum_le_sum fun v _ => hc v
    simp only [sum_const, smul_eq_mul, card_univ] at this
    omega
  have e1 := G.card_edgeFinset_induce_compl_singleton v
  refine IsContained.trans (eight_ten (G.induce {v}ᶜ) (h.induce _) (fun w => ?_) ?_ ?_)
    ⟨Copy.induce G _⟩
  · exact ((Copy.induce G {v}ᶜ).degree_le w).trans (hdeg _)
  · have := Fintype.card_compl_set ({v} : Set V)
    simp only [Fintype.card_unique] at this
    omega
  · rw [e1, card_edgeFinset_deleteIncidenceSet]; omega

end FlatFits
