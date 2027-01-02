import FewMarksThirty.Statement

/-! # Two choices at thirty rays when every base has a neighbour (math-model 107y): the pair, and the consequence of 090g

READ THIS.  `pairAtThirty` has no hypothesis; `twelveMet` has 090g as its only hypothesis. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open LooseFull (kk Loose Full)
open FewMarksPair

namespace FewMarksThirty

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem Covered.fulls0 (C : Covered G) : fulls G = 0 := by unfold fulls; rw [card_eq_zero, filter_eq_empty_iff]; exact fun t ht => (C.mixed t ht).2
theorem Covered.looses0 (C : Covered G) : looses G = 0 := by unfold looses; rw [card_eq_zero, filter_eq_empty_iff]; exact fun t ht => (C.mixed t ht).1
theorem Covered.extras0 (C : Covered G) : extras G = 0 := by
  unfold extras; rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  induction e with | _ u v => ?_
  have h := SimpleGraph.mem_edgeFinset.1 he
  exact h.1.2 (C.noExtra u v h.2.1 h.2.2 h.1.1)

theorem Covered.nineOrd (C : Covered G) : #{v : V | mul G v = 2} = 9 := by have := C.order_eq; have := C.thirty; omega

theorem Covered.deg_le (C : Covered G) (u : Ord G) : (og G).degree u ≤ 2 := by
  rw [deg_ord]
  have sub : ({w | mul G w = 2 ∧ G.Adj u w} : Finset V) ⊆ ({t ∈ bases G | (u : V) ∈ t} : Finset _).biUnion fun t => ({w ∈ t | mul G w = 2} : Finset V).erase u := fun w hw => by
    obtain ⟨w2, uw⟩ := (mem_filter.1 hw).2
    obtain ⟨t, ht, ut, wt⟩ := C.noExtra u w u.2 w2 uw
    exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, ut⟩, mem_erase.2 ⟨uw.ne', mem_filter.2 ⟨wt, w2⟩⟩⟩
  have := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 fun t ht => by
    obtain ⟨tb, ut⟩ := mem_filter.1 ht
    rw [card_erase_of_mem (mem_filter.2 ⟨ut, u.2⟩)]
    have : #{w ∈ t | mul G w = 2} ≠ 3 := fun e => (C.mixed t tb).2 (by rw [← (mem_bases.1 tb).2, card_filter_eq_iff] at e; exact e)
    have le := card_filter_le t fun w => mul G w = 2
    rw [(mem_bases.1 tb).2] at le; omega)
  rw [← LooseFull.mul_eq, u.2] at this; exact this

theorem Covered.sum_deg (C : Covered G) : ∑ v, (og G).degree v = 10 := by
  have a := C.sum_two
  rw [C.fulls0, C.looses0, C.extras0, C.nineOrd, ← sumO fun v => (ords G v : ℤ)] at a
  simp only [deg_ord]; push_cast at a; exact_mod_cast a

/-- If fewer than four duplicated rays are left, the pair has `ζ = 4`. -/
theorem Covered.four (C : Covered G) {u v : Ord G} (c : Compatible G u v) (h : ¬4 ≤ left G u v) : Four (og G) u v := by
  set A := (og G).neighborFinset u with hA
  set B := (og G).neighborFinset v with hB
  have a2 : #A ≤ 2 := by rw [hA, SimpleGraph.card_neighborFinset_eq_degree]; exact C.deg_le u
  have b2 : #B ≤ 2 := by rw [hB, SimpleGraph.card_neighborFinset_eq_degree]; exact C.deg_le v
  have sub : (univ : Finset (Ord G)) \ (insert u (insert v (A ∪ B))) ⊆ ({w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w} : Finset V).subtype _ := fun w hw => by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, not_or, hA, hB, SimpleGraph.mem_neighborFinset] at hw
    rw [mem_subtype, mem_filter]
    exact ⟨mem_univ _, w.2, fun e => hw.1 (Subtype.ext e), fun e => hw.2.1 (Subtype.ext e), hw.2.2.1, hw.2.2.2⟩
  have l := card_le_card sub
  have l2 : #(({w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w} : Finset V).subtype fun v => mul G v = 2) ≤ left G u v := by
    rw [card_subtype]; exact card_le_card (filter_subset _ _)
  have l3 := le_card_sdiff (insert u (insert v (A ∪ B))) (univ : Finset (Ord G))
  have l4 := (card_insert_le u (insert v (A ∪ B)))
  have l5 := (card_insert_le v (A ∪ B))
  have l6 := card_union_add_card_inter A B
  rw [card_univ, card_ord, C.nineOrd] at l3
  have i0 : #(A ∩ B) = 0 := by omega
  refine ⟨fun e => c.1 (congrArg _ e), ?_, ?_, c.2.2.2, fun z h1 h2 => ?_⟩
  · have : #A = 2 := by omega
    rwa [hA, SimpleGraph.card_neighborFinset_eq_degree] at this
  · have : #B = 2 := by omega
    rwa [hB, SimpleGraph.card_neighborFinset_eq_degree] at this
  · rw [card_eq_zero] at i0
    have : z ∈ A ∩ B := mem_inter.2 ⟨((og G).mem_neighborFinset u z).2 h1, ((og G).mem_neighborFinset v z).2 h2⟩
    rw [i0] at this; exact notMem_empty _ this

/-- **The pair.** -/
theorem pairAtThirty : PairAtThirty := by
  intro V _ G C
  by_contra no
  push Not at no
  have F := C.toFamily
  have good : ∀ {u v : Ord G}, Compatible G u v → marks G u v ≤ 5 → Four (og G) u v := fun {u v} c m => C.four c (by have := no u v c m; omega)
  have nt := no_triangle C.fulls0
  have two := (theorem107u V G F).1 C.fulls0 C.looses0 C.extras0
  obtain ⟨e, he, e', he', ne⟩ := one_lt_card.1 (show 1 < #(goodGraph G).edgeFinset by omega)
  induction e with | _ x y => ?_
  induction e' with | _ u v => ?_
  have h := SimpleGraph.mem_edgeFinset.1 he; have h' := SimpleGraph.mem_edgeFinset.1 he'
  have P := good (u := ⟨x, h.1.2.1⟩) (v := ⟨y, h.1.2.2.1⟩) h.1 h.2
  have Q := good (u := ⟨u, h'.1.2.1⟩) (v := ⟨v, h'.1.2.2.1⟩) h'.1 h'.2
  obtain ⟨x, p, q, y, z, r, s, a, b, S⟩ := shape (by rw [card_ord]; exact C.nineOrd) C.sum_deg nt P Q (by
    simp only [Subtype.mk.injEq]; intro k; exact ne (Sym2.eq_iff.2 (by rcases k with ⟨a, b⟩ | ⟨a, b⟩; exacts [Or.inl ⟨a.symm, b.symm⟩, Or.inr ⟨b.symm, a.symm⟩])))
  -- a pair that is not of the kind `ζ = 4` has six marks
  have six : ∀ {u v : Ord G}, u ≠ v → ¬(og G).Adj u v → ¬Four (og G) u v → 6 ≤ marks G u v := fun {u v} n a nf => by
    by_contra k; exact nf (good (compat n a) (by omega))
  have eight : ∀ {u v w : Ord G}, u ≠ v → (og G).Adj w u → (og G).Adj w v → 8 ≤ kk G u + kk G v := fun {u v w} n a b => by
    have m := six n (nt w u v a b) fun f => f.free w a.symm b.symm
    have := F.marks_common (x := u) (y := v) (w := w) (fun e => n (Subtype.ext e)) (nt w u v a b) a.symm b.symm
    rw [w.2] at this; omega
  have iso : ∀ {u v : Ord G}, u ≠ v → (og G).degree v = 0 → 6 ≤ kk G u + kk G v := fun {u v} n d => by
    have na : ¬(og G).Adj u v := fun k => by have := deg_pos k.symm; omega
    have := (F.six (compat n na) (six n na fun f => by have := f.two'; omega)).1; exact this
  have nd := S.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
  have k1 := eight nd.2.1.1 S.xp S.xq
  have k2 := eight nd.2.2.2.2.1.1 S.yz S.yr
  have k3 := eight nd.2.2.2.1.2.2.1 S.yz.symm S.zs
  have k4 := iso nd.1.2.2.2.2.2.2.1 S.a0
  have k5 := iso nd.1.2.2.2.2.2.2.2 S.b0
  have k6 := iso nd.2.2.2.2.2.2.2 S.b0
  have K : (kSum G : ℤ) = ∑ v : Ord G, (kk G v : ℤ) := by rw [sumO fun v => (kk G v : ℤ), kSum]; push_cast; rfl
  have e : (univ : Finset (Ord G)) = [x, p, q, y, z, r, s, a, b].toFinset := by rw [S.all]; ext v; simp
  rw [e, List.sum_toFinset _ S.nodup] at K
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at K
  have c1 : ∀ v : Ord G, (og G).degree v = 0 → cost G v = 1 := fun v d => by rw [deg_ord] at d; unfold cost; rw [v.2, d]; norm_num
  have D2 : 2 ≤ dSum G := by
    have le : ∑ v ∈ ({(a : V), (b : V)} : Finset V), cost G v ≤ dSum G := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => cost_nonneg u
    rw [sum_pair (fun e => nd.2.2.2.2.2.2.2 (Subtype.ext e)), c1 a S.a0, c1 b S.b0] at le; exact le
  have I := F.identity'
  rw [C.fulls0, C.looses0, C.extras0, C.nineOrd, C.thirty] at I
  push_cast at I; omega

/-- **The consequence of 090g.** -/
theorem twelveMet (H : Theorem090g) : TwelveMet := by
  intro V _ x hx C
  obtain ⟨u, v, c, m5, l4⟩ := pairAtThirty V (orthGraph x) C
  refine ⟨u, v, c, m5, ?_⟩
  set G := orthGraph x
  set B : Finset (Finset V) := {t ∈ bases G | u ∉ t ∧ v ∉ t} with hB
  have apart : ∀ t ∈ bases G, u ∈ t → v ∉ t := fun t ht a b => c.2.2.2 ((mem_bases.1 ht).1 u a v b c.1)
  have e1 : #B + 4 = 13 := by
    have h1 := c.2.1; have h2 := c.2.2.1
    rw [LooseFull.mul_eq, card_filter] at h1 h2
    have k : #B + (∑ t ∈ bases G, (if u ∈ t then 1 else 0) + ∑ t ∈ bases G, if v ∈ t then 1 else 0) = #(bases G) := by
      rw [hB, card_filter, card_eq_sum_ones (bases G), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have := apart t ht
      by_cases a : u ∈ t <;> by_cases b : v ∈ t <;> simp_all
    rw [h1, h2, C.thirteen] at k; exact k
  have hit : ∀ w, mul G w = 2 → w ≠ u → w ≠ v → ¬G.Adj u w → ¬G.Adj v w → times B w = 2 := fun w w2 wu wv a b => by
    rw [← w2, LooseFull.mul_eq]; unfold times; rw [hB, filter_filter]
    congr 1; refine filter_congr fun t ht => ⟨fun h => h.2, fun h => ⟨⟨fun ut => a ((mem_bases.1 ht).1 u ut w h wu.symm), fun vt => b ((mem_bases.1 ht).1 v vt w h wv.symm)⟩, h⟩⟩
  have tle : ∀ w, times B w ≤ mul G w := fun w => by
    rw [LooseFull.mul_eq]; exact card_le_card (filter_subset_filter _ (filter_subset _ _))
  obtain ⟨M, hM⟩ : ∃ M : Set V, ∀ w, w ∈ M ↔ G.Adj u w ∨ G.Adj v w := ⟨{w | G.Adj u w ∨ G.Adj v w}, fun _ => Iff.rfl⟩
  obtain ⟨I, h1, h2, h3⟩ := H V x hx B M
    { sub := filter_subset _ _
      nine := by omega
      all := fun t ht h => mem_filter.2 ⟨ht, fun ut => by obtain ⟨s, hs, us⟩ := h u ut; exact (mem_filter.1 hs).2.1 us, fun vt => by obtain ⟨s, hs, vs⟩ := h v vt; exact (mem_filter.1 hs).2.2 vs⟩
      five := by refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) m5; congr 1; exact filter_congr fun w _ => hM w
      twice := fun w _ => (tle w).trans (by rcases C.once_or_twice w with h | h <;> omega)
      four := l4.trans (card_le_card fun w hw => by
        obtain ⟨-, a, b, d, e, f⟩ := mem_filter.1 hw
        exact mem_filter.2 ⟨mem_univ _, fun k => by rcases (hM w).1 k with k | k; exacts [e k, f k], hit w a b d e f⟩)
      noTriple := fun t ht k => (C.mixed t (mem_filter.1 ht).1).2 fun w hw => by
        have := (k w hw).2; have := tle w; rcases C.once_or_twice w with h | h <;> omega }
  refine ⟨insert u (insert v I), Or.inl rfl, Or.inr (Or.inl rfl), ?_, ?_⟩
  · have iu : ∀ w ∈ I, ¬G.Adj u w := fun w hw k => h1 w hw ((hM w).2 (Or.inl k))
    have iv : ∀ w ∈ I, ¬G.Adj v w := fun w hw k => h1 w hw ((hM w).2 (Or.inr k))
    rintro a (rfl | rfl | ha) b (rfl | rfl | hb) k
    exacts [k.ne rfl, c.2.2.2 k, iu b hb k, c.2.2.2 k.symm, k.ne rfl, iv b hb k, iu a ha k.symm, iv a ha k.symm, h2 a ha b hb k]
  · have a := card_filter_add_card_filter_not (s := bases G) fun t => ∃ a ∈ t, a ∈ insert u (insert v I)
    have b := card_filter_add_card_filter_not (s := B) fun t => ∃ a ∈ t, a ∈ I
    have sub : ({t ∈ bases G | ¬∃ a ∈ t, a ∈ insert u (insert v I)} : Finset _) ⊆ {t ∈ B | ¬∃ a ∈ t, a ∈ I} := fun t ht => by
      obtain ⟨tb, k⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨mem_filter.2 ⟨tb, fun h => k ⟨u, h, Or.inl rfl⟩, fun h => k ⟨v, h, Or.inr (Or.inl rfl)⟩⟩, fun ⟨a, h, h'⟩ => k ⟨a, h, Or.inr (Or.inr h')⟩⟩
    have := card_le_card sub
    rw [C.thirteen] at a
    refine le_trans (b := #{t ∈ bases G | ∃ a ∈ t, a ∈ insert u (insert v I)}) (by omega) (le_of_eq (by congr))

end FewMarksThirty
