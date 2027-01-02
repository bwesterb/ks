import FewMarksPair.Count

/-! # Two compatible ordinary rays with few marks (math-model 107u): main theorem

READ THIS.  No cited result and no computation: `theorem107u`, `identity`, `inequality` are unconditional. -/

open Classical Finset
open TwoThreefold (bases mul mem_bases)
open LooseFull (kk Loose Full)

namespace FewMarksPair

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ### The ordinary rays as a type -/

/-- The ordinary rays. -/
abbrev Ord (G : SimpleGraph V) : Type := {v // mul G v = 2}

/-- Their right angles. -/
def og (G : SimpleGraph V) : SimpleGraph (Ord G) := G.comap Subtype.val

/-- `4 - k`. -/
noncomputable def pp (G : SimpleGraph V) (v : Ord G) : ℤ := 4 - kk G v

theorem sumO (f : V → ℤ) : ∑ x : Ord G, f x = ∑ x with mul G x = 2, f x := (sum_subtype _ (by simp) f).symm

theorem sumO2 (f : V → V → ℤ) : ∑ x : Ord G, ∑ y : Ord G, f x y = ∑ x, ∑ y, if mul G x = 2 ∧ mul G y = 2 then f x y else 0 := by
  rw [sumO fun x => ∑ y : Ord G, f x y, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sumO (f x), sum_filter]
  by_cases h : mul G x = 2 <;> simp [h]

theorem card_ord : Fintype.card (Ord G) = #{v : V | mul G v = 2} := Fintype.card_subtype _

theorem deg_ord (x : Ord G) : (og G).degree x = ords G x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ords, ← card_map (Function.Embedding.subtype _)]
  congr 1; ext w; simp only [mem_map, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨a, b, c⟩ => c ▸ ⟨a.2, b⟩, fun h => ⟨⟨w, h.1⟩, h.2, rfl⟩⟩

theorem sumI {W : Type} [Fintype W] (m : W) : ∑ x, I (x = m) = 1 := by
  refine (sum_eq_single m (fun b _ h => by simp [I, h]) fun h => absurd (mem_univ m) h).trans (by simp [I])

theorem cost_nonneg (v : V) : 0 ≤ cost G v := by
  have h := two_cost (G := G) v
  generalize cost G v = c at h
  generalize ords G v = a at h
  split_ifs at h
  · rcases a with _ | _ | _ | a <;> push_cast at h <;> nlinarith
  · rcases a with _ | _ | _ | a <;> push_cast at h <;> nlinarith

theorem Family.range_of_cost (F : Family G) {v : V} (c : cost G v = 0) : (mul G v = 2 → 1 ≤ ords G v ∧ ords G v ≤ 2) ∧ (mul G v = 1 → 2 ≤ ords G v ∧ ords G v ≤ 3) := by
  have h := two_cost (G := G) v
  rw [c] at h
  generalize ords G v = a at h ⊢
  constructor <;> intro m <;> simp only [m, if_true, show ¬(1 = 2) by decide, if_false] at h <;> rcases a with _ | _ | _ | _ | a <;> push_cast at h <;> first | (constructor <;> omega) | (exfalso; nlinarith)

theorem Family.outside_le (F : Family G) : (#{v | Outside G v} : ℤ) ≤ dSum G := by
  rw [card_filter, dSum]; push_cast
  refine sum_le_sum fun v _ => ?_
  have c := cost_nonneg (G := G) v
  split_ifs with h
  · by_contra k
    have := F.range_of_cost (v := v) (by omega)
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    exacts [b (this.1 a), b (this.2 a)]
  · exact c

theorem dSum_nonneg : 0 ≤ dSum G := sum_nonneg fun v _ => cost_nonneg v

theorem Family.sum_pp (F : Family G) : ∑ x, pp G x = 4 * #{v : V | mul G v = 2} - kSum G := by
  unfold pp; rw [sumO fun x => 4 - (kk G x : ℤ), sum_sub_distrib, kSum]; push_cast; simp [mul_comm]

theorem Family.nine (F : Family G) : 9 ≤ Fintype.card (Ord G) := by
  have := F.order_eq; rw [card_ord]; rcases F.order with h | h <;> omega

theorem Family.deg (F : Family G) (x : Ord G) : ((og G).degree x : ℤ) ≤ 4 - pp G x := by
  have := F.ords_le x; rw [deg_ord]; unfold pp; push_cast; omega

/-- A pair with at least six marks. -/
theorem Family.six (F : Family G) {x y : V} (c : Compatible G x y) (m : 6 ≤ marks G x y) : 6 ≤ kk G x + kk G y ∧ (kk G x + kk G y = 6 → (freeGraph G).Adj x y) := by
  have a := F.marks_add c.1 c.2.2.2
  refine ⟨by omega, fun e => ⟨c, fun z h1 h2 => ?_⟩⟩
  have b := F.marks_common c.1 c.2.2.2 h1 h2
  rcases F.once_or_twice z with q | q <;> omega

theorem no_triangle (f : fulls G = 0) (a b c : Ord G) (h1 : (og G).Adj a b) (h2 : (og G).Adj a c) : ¬(og G).Adj b c := fun h3 => by
  unfold fulls at f; rw [card_eq_zero, filter_eq_empty_iff] at f
  refine f (base_of (G := G) h1 h2 h3) fun v hv => ?_
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl; exacts [a.2, b.2, c.2]

theorem compat {x y : Ord G} (n : x ≠ y) (a : ¬(og G).Adj x y) : Compatible G x y := ⟨fun e => n (Subtype.ext e), x.2, y.2, a⟩

/-! ### Sections 1 and 2 -/

theorem identity : Identity := by
  intro V _ G F
  have a := F.identity'; have o := F.order_eq
  have c : ((39 - Fintype.card V).choose 2 : ℕ) * (2 : ℤ) = #{v : V | mul G v = 2} * (#{v : V | mul G v = 2} - 1) := by
    rcases F.order with h | h
    · rw [show #{v : V | mul G v = 2} = 10 by omega, h]; norm_num [Nat.choose]
    · rw [show #{v : V | mul G v = 2} = 9 by omega, h]; norm_num [Nat.choose]
  omega

theorem heavy_sum (F : Family G) : pairs (og G) (pp G) + 2 * #(heavyGraph G).edgeFinset ≤ 2 * #(freeGraph G).edgeFinset ∨ ∃ u v, Compatible G u v ∧ marks G u v ≤ 5 := by
  by_cases k : ∃ u v, Compatible G u v ∧ marks G u v ≤ 5
  · exact Or.inr k
  push Not at k
  left
  have e : pairs (og G) (pp G) = _ := Eq.trans (b := ∑ x : Ord G, ∑ y : Ord G, (fun x y : V => if x ≠ y ∧ ¬G.Adj x y ∧ (4 - (kk G x : ℤ)) + (4 - kk G y) = 2 then (1 : ℤ) else 0) x y)
    (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [og, pp, SimpleGraph.comap_adj, ne_eq, Subtype.ext_iff])
    (sumO2 fun x y : V => if x ≠ y ∧ ¬G.Adj x y ∧ (4 - (kk G x : ℤ)) + (4 - kk G y) = 2 then (1 : ℤ) else 0)
  rw [e, ← edges_sum, ← edges_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases h : mul G x = 2 ∧ mul G y = 2
  swap
  · have : ¬(heavyGraph G).Adj x y := fun q => h ⟨q.1.1.2.1, q.1.1.2.2.1⟩
    simp only [h, this, if_false]; split_ifs <;> omega
  by_cases c : x ≠ y ∧ ¬G.Adj x y ∧ (4 - (kk G x : ℤ)) + (4 - kk G y) = 2
  · have f := (F.six ⟨c.1, h.1, h.2, c.2.1⟩ (k x y ⟨c.1, h.1, h.2, c.2.1⟩)).2 (by omega)
    have : ¬(heavyGraph G).Adj x y := fun q => by have := q.2; omega
    rw [ite_eq_left h, ite_eq_left c, ite_eq_right this, ite_eq_left f]; rfl
  · rw [ite_eq_left h, ite_eq_right c]
    by_cases q : (heavyGraph G).Adj x y
    · rw [ite_eq_left q, ite_eq_left q.1]; rfl
    · rw [ite_eq_right q]; split_ifs <;> omega

theorem inequality : Inequality := by
  intro V _ G F six
  have hs := (heavy_sum F).resolve_right fun ⟨u, v, c, m⟩ => by have := six u v c; omega
  have t := section_two F.nine F.deg (fun a b c d ab ac ad bc bd cd => cd.ne (Subtype.ext (F.unique a b c d (fun e => ab.ne (Subtype.ext e)) ac bc ad bd)))
    (fun x y n a => by
      obtain ⟨s1, s2⟩ := F.six (compat n a) (six _ _ (compat n a))
      refine ⟨by unfold pp; omega, fun e z h1 h2 => (s2 (by unfold pp at e; omega)).2 z h1 h2⟩)
  have a := F.identity'; have o := F.order_eq
  rw [F.sum_pp] at t
  have c : (#{v : V | mul G v = 2} : ℤ) * (#{v : V | mul G v = 2} - 1) + 2 * Fintype.card V = 16 * #{v : V | mul G v = 2} - 12 := by
    rcases F.order with h | h
    · rw [show #{v : V | mul G v = 2} = 10 by omega, h]; norm_num
    · rw [show #{v : V | mul G v = 2} = 9 by omega, h]; norm_num
  split_ifs with f
  · have := t.2 (no_triangle f); omega
  · have := t.1; omega

/-! ### Section 3 -/

theorem Family.not_one (F : Family G) (f : fulls G = 0) (j : looses G = 0) (e : extras G = 0) {c d : V} (cd : (goodGraph G).Adj c d) (only : ∀ u v, (goodGraph G).Adj u v → Exc c d u v) : False := by
  let c' : Ord G := ⟨c, cd.1.2.1⟩
  let d' : Ord G := ⟨d, cd.1.2.2.1⟩
  have cdn : c' ≠ d' := fun q => cd.1.1 (congrArg Subtype.val q)
  have nt := no_triangle f
  have up : ∀ {x y : Ord G}, Exc c d x y → Exc c' d' x y := fun {x y} h => by
    unfold Exc at *; simpa [Subtype.ext_iff, c', d'] using h
  have a := F.identity'; have o := F.order_eq
  have r : (#{v : V | mul G v = 2} : ℤ) * (#{v : V | mul G v = 2} - 1) + 2 * Fintype.card V = 16 * #{v : V | mul G v = 2} - 12 := by
    rcases F.order with h | h
    · rw [show #{v : V | mul G v = 2} = 10 by omega, h]; norm_num
    · rw [show #{v : V | mul G v = 2} = 9 by omega, h]; norm_num
  have fs : ∑ x : Ord G, ∑ y : Ord G, I ((freeGraph G).Adj x y) = 2 * #(freeGraph G).edgeFinset := by
    rw [sumO2 fun x y => I ((freeGraph G).Adj x y), ← edges_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h : mul G x = 2 ∧ mul G y = 2
    · rw [ite_eq_left h]
    · have : ¬(freeGraph G).Adj x y := fun q => h ⟨q.1.2.1, q.1.2.2.1⟩
      rw [ite_eq_right h, ite_eq_right this]
  have D0 := dSum_nonneg (G := G)
  rw [f, j, e] at a
  obtain ⟨g0, s3, m, mc, md, pm, pc, pd, rest⟩ := section_three F.nine F.deg nt (fun x y a b n h1 h2 h3 h4 => Subtype.ext (F.unique x y a b (fun e => n (Subtype.ext e)) h1 h2 h3 h4)) c' d' cdn
    (fun x y => I ((freeGraph G).Adj x y)) (fun x y => by simp only [I]; split_ifs <;> omega) (fun x y => by simp only [SimpleGraph.adj_comm])
    (fun x y n a ne => by
      have m6 : 6 ≤ marks G x y := by by_contra k; exact ne (up (only _ _ ⟨compat n a, by omega⟩))
      obtain ⟨s1, s2⟩ := F.six (compat n a) m6
      refine ⟨by unfold pp; omega, fun e => ?_⟩
      have q := s2 (by unfold pp at e; omega)
      exact ⟨by simp only [I]; rw [ite_eq_left q], fun z h1 h2 => q.2 z h1 h2⟩)
    (by rw [fs, F.sum_pp]; push_cast at a; omega)
  have ps := F.sum_pp
  have free0 : #(freeGraph G).edgeFinset = 0 := by have := fs.symm.trans g0; omega
  have d0 : dSum G = 0 := by push_cast at a; omega
  have cost0 : ∀ v, cost G v = 0 := fun v => (sum_eq_zero_iff_of_nonneg fun v _ => cost_nonneg v).1 d0 v (mem_univ v)
  have noFree : ∀ x y, ¬(freeGraph G).Adj x y := fun x y h => by
    rw [card_eq_zero] at free0
    have : s(x, y) ∈ (freeGraph G).edgeFinset := SimpleGraph.mem_edgeFinset.2 h
    rw [free0] at this; exact notMem_empty _ this
  have noExtra : ∀ x y, ¬(extraGraph G).Adj x y := fun x y h => by
    have e' := e; unfold extras at e'; rw [card_eq_zero] at e'
    have : s(x, y) ∈ (extraGraph G).edgeFinset := SimpleGraph.mem_edgeFinset.2 h
    rw [e'] at this; exact notMem_empty _ this
  have k4 : ∀ y : Ord G, y ≠ m → y ≠ c' → y ≠ d' → kk G y = 4 := fun y n1 n2 n3 => by
    have b := rest y n1 n2 n3
    have : ∑ x, pp G x ≤ ∑ x, (I (x = m) + I (x = c') + I (x = d') + pp G y * I (x = y)) := sum_le_sum fun x _ => by
      by_cases e1 : x = m
      · subst e1; simp [I, pm, mc.ne, md.ne, Ne.symm n1]
      by_cases e2 : x = c'
      · rw [e2]; simp [I, pc, mc.ne', cdn, Ne.symm n2]
      by_cases e3 : x = d'
      · rw [e3]; simp [I, pd, md.ne', cdn.symm, Ne.symm n3]
      by_cases e4 : x = y
      · subst e4; simp [I, e1, e2, e3]
      · have := rest x e1 e2 e3; simp [I, e1, e2, e3, e4, this]
    simp only [sum_add_distrib, ← mul_sum, sumI] at this
    have : pp G y = 0 := by omega
    unfold pp at this; omega
  have km : kk G m = 3 := by unfold pp at pm; omega
  -- an end of the path has no second ordinary neighbour
  have endc : ∀ z : Ord G, (z = c' ∨ z = d') → ∀ y : Ord G, (og G).Adj z y → y = m := fun z hz y zy => by
    by_contra n
    have mz : (og G).Adj m z := by rcases hz with rfl | rfl; exacts [mc, md]
    have my : ¬(og G).Adj m y := fun q => nt z m y mz.symm zy q
    have ncd : ¬(og G).Adj c' d' := cd.1.2.2.2
    have yc : y ≠ c' := by rintro rfl; rcases hz with rfl | rfl; exacts [zy.ne rfl, ncd zy.symm]
    have yd : y ≠ d' := by rintro rfl; rcases hz with rfl | rfl; exacts [ncd zy, zy.ne rfl]
    have k := F.marks_common (x := m) (y := y) (w := z) (fun e => n (Subtype.ext e.symm)) my mz zy.symm
    rw [z.2, km, k4 y n yc yd] at k
    have g := up (only m y ⟨compat (Ne.symm n) my, by omega⟩)
    unfold Exc at g; rcases g with ⟨q, -⟩ | ⟨q, -⟩; exacts [mc.ne q, md.ne q]
  -- the ordinary neighbours of the middle ray
  have om := (F.range_of_cost (cost0 m)).1 m.2
  have midd : ∀ y : Ord G, (og G).Adj m y → y = c' ∨ y = d' := fun y my => by
    by_contra k
    push Not at k
    rw [← deg_ord, ← SimpleGraph.card_neighborFinset_eq_degree] at om
    have sub : ({y, c', d'} : Finset (Ord G)) ⊆ (og G).neighborFinset m := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw; rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl | rfl; exacts [my, mc, md]
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [k.1, k.2]), card_pair cdn] at this; omega
  -- its private neighbours
  set P : Finset V := {w | G.Adj m w ∧ mul G w = 1} with hP
  have P3 : #P ≤ 3 := by
    have q := F.nbr_sum m
    rw [m.2, km] at q
    have o2 : 2 ≤ ords G m := by
      have sub : ({c', d'} : Finset (Ord G)) ⊆ (og G).neighborFinset m := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl; exacts [mc, md]
      have := card_le_card sub
      rwa [card_pair cdn, SimpleGraph.card_neighborFinset_eq_degree, deg_ord] at this
    have : #P + 2 * ords G m ≤ ∑ w, if G.Adj m w then mul G w else 0 := by
      rw [hP, ords, card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun w _ => ?_
      by_cases h1 : G.Adj m w <;> rcases F.once_or_twice w with h2 | h2 <;> simp [h1, h2]
    omega
  have cov : ({v | mul G v = 2} : Finset V).erase m ⊆ P.biUnion fun z => ({w | mul G w = 2 ∧ G.Adj z w} : Finset V).erase m := fun y hy => by
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hy
    have : ∃ z, G.Adj m z ∧ G.Adj y z := by
      by_contra k; push Not at k
      by_cases a : G.Adj m y
      · refine noExtra m y ⟨⟨a, fun ⟨t, ht, xt, yt⟩ => ?_⟩, m.2, hy.2⟩
        obtain ⟨c1, c2⟩ := mem_bases.1 ht
        have : 0 < #((t.erase (m : V)).erase y) := by rw [card_erase_of_mem (mem_erase.2 ⟨a.ne', yt⟩), card_erase_of_mem xt]; omega
        obtain ⟨c, hc⟩ := card_pos.1 this
        simp only [mem_erase] at hc
        exact k c (c1 m xt c hc.2.2 (Ne.symm hc.2.1)) (c1 y yt c hc.2.2 (Ne.symm hc.1))
      · exact noFree m y ⟨⟨fun e => hy.1 e.symm, m.2, hy.2, a⟩, k⟩
    obtain ⟨z, mz, yz⟩ := this
    have z1 : mul G z = 1 := (F.once_or_twice z).resolve_right fun z2 => by
      have := endc ⟨z, z2⟩ (midd ⟨z, z2⟩ mz) ⟨y, hy.2⟩ yz.symm
      exact hy.1 (congrArg Subtype.val this)
    exact mem_biUnion.2 ⟨z, mem_filter.2 ⟨mem_univ _, mz, z1⟩, mem_erase.2 ⟨hy.1, mem_filter.2 ⟨mem_univ _, hy.2, yz.symm⟩⟩⟩
  have c1 := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ 2 fun z hz => by
    obtain ⟨-, mz, z1⟩ := mem_filter.1 hz
    have := ((F.range_of_cost (cost0 z)).2 z1).2
    rw [card_erase_of_mem (mem_filter.2 ⟨mem_univ _, m.2, mz.symm⟩)]; unfold ords at this; omega)
  rw [card_erase_of_mem (s := ({v | mul G v = 2} : Finset V)) (a := (m : V)) (mem_filter.2 ⟨mem_univ _, m.2⟩)] at c1
  have := F.nine; rw [card_ord] at this; omega

theorem six_of_none (h : ¬1 ≤ #(goodGraph G).edgeFinset) (u v : V) (c : Compatible G u v) : 6 ≤ marks G u v := by
  by_contra k
  exact h (card_pos.2 ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 (show (goodGraph G).Adj u v from ⟨c, by omega⟩)⟩)

/-- **The theorem of 107u.** -/
theorem theorem107u : Theorem107u := by
  intro V _ G F
  have D0 := dSum_nonneg (G := G)
  refine ⟨fun f j e => ?_, fun s => ?_⟩
  · by_contra k
    by_cases h : 1 ≤ #(goodGraph G).edgeFinset
    · obtain ⟨s, hs⟩ := card_eq_one.1 (show #(goodGraph G).edgeFinset = 1 by omega)
      have hs' : s ∈ (goodGraph G).edgeFinset := hs ▸ mem_singleton_self s
      induction s with | _ c d => ?_
      refine F.not_one f j e (SimpleGraph.mem_edgeFinset.1 hs') fun u v uv => ?_
      have : s(u, v) ∈ (goodGraph G).edgeFinset := SimpleGraph.mem_edgeFinset.2 uv
      rw [hs, mem_singleton, Sym2.eq_iff] at this; exact this
    · have := inequality V G F (six_of_none h)
      rw [ite_eq_left f, f, j, e] at this; push_cast at this; omega
  · by_cases h : 1 ≤ #(goodGraph G).edgeFinset
    · exact Or.inl h
    right
    have a := inequality V G F (six_of_none h)
    have b := F.outside_le
    split_ifs at a ⊢ <;> omega

end FewMarksPair
