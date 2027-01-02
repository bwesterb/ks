import FewMarksFlat.Statement

/-! # Two ordinary choices with at most five marks on 29 rays (math-model 107v): main theorem

READ THIS.  Hypotheses: `Cited` (087g, 057zh, 093, 094h and the kinds of its patterns) and `Runs`.  021 is a theorem of `TwoThreefold`; `available` has no hypothesis. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open LooseFull (kk Flat)
open FewMarksPair
open NoSharedExtra (IsMatching)

namespace FewMarksFlat

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem family {x : V → E} (h : Flat x) : Family (orthGraph x) :=
  ⟨Or.inl h.order, unique_of_rays h.ks.ne_zero h.ks.not_parallel, h.thirteen, h.once_or_twice⟩

/-! ### Section 1 -/

theorem available : Available := by
  intro V _ G F u v c
  set B : Finset (Finset V) := {t ∈ bases G | u ∉ t ∧ v ∉ t} with hB
  have apart : ∀ t ∈ bases G, u ∈ t → v ∉ t := fun t ht a b => c.2.2.2 ((mem_bases.1 ht).1 u a v b c.1)
  have B9 : #B = 9 := by
    have h1 := c.2.1; have h2 := c.2.2.1
    rw [LooseFull.mul_eq, card_filter] at h1 h2
    have k : #B + (∑ t ∈ bases G, (if u ∈ t then 1 else 0) + ∑ t ∈ bases G, if v ∈ t then 1 else 0) = #(bases G) := by
      rw [hB, card_filter, card_eq_sum_ones (bases G), ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      have := apart t ht
      by_cases a : u ∈ t <;> by_cases b : v ∈ t <;> simp_all
    rw [h1, h2, F.thirteen] at k; omega
  set U : Finset V := {w | w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w} with hU
  -- an unmarked ray other than `u`, `v` is in none of the hit bases
  have inB : ∀ w ∈ U, ∀ t ∈ bases G, w ∈ t → t ∈ B := fun w hw t ht wt => by
    obtain ⟨-, a, b, d, e⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨ht, fun k => d ((mem_bases.1 ht).1 u k w wt a.symm), fun k => e ((mem_bases.1 ht).1 v k w wt b.symm)⟩
  have s1 : ∑ t ∈ B, #{w ∈ t | G.Adj u w ∨ G.Adj v w} + ∑ w ∈ U, mul G w = 27 := by
    have a : ∑ w ∈ U, mul G w = ∑ t ∈ B, #{w ∈ t | ¬(G.Adj u w ∨ G.Adj v w)} := by
      have : ∀ w ∈ U, mul G w = ∑ t ∈ B, if w ∈ t then 1 else 0 := fun w hw => by
        rw [LooseFull.mul_eq, ← card_filter]; congr 1; ext t
        simp only [mem_filter]
        exact ⟨fun h => ⟨inB w hw t h.1 h.2, h.2⟩, fun h => ⟨(mem_filter.1 h.1).1, h.2⟩⟩
      rw [sum_congr rfl this, sum_comm]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨tb, ut, vt⟩ := mem_filter.1 ht
      rw [← card_filter]; congr 1; ext w
      simp only [hU, mem_filter, mem_univ, true_and, not_or]
      exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨fun e => ut (e ▸ h.1), fun e => vt (e ▸ h.1), h.2⟩, h.1⟩⟩
    rw [a, ← sum_add_distrib]
    rw [sum_congr rfl fun t ht => (card_filter_add_card_filter_not (s := t) fun w => G.Adj u w ∨ G.Adj v w).trans (mem_bases.1 (mem_filter.1 ht).1).2, sum_const, B9]; rfl
  have s2 : avail G u v = U := by
    ext w; simp only [avail, hU, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨a, b, t, ht, ut, vt, wt⟩ => ⟨fun e => ut (e ▸ wt), fun e => vt (e ▸ wt), a, b⟩, fun h => ⟨h.2.2.1, h.2.2.2, ?_⟩⟩
    have : 0 < mul G w := by rcases F.once_or_twice w with k | k <;> omega
    rw [LooseFull.mul_eq] at this
    obtain ⟨t, ht⟩ := card_pos.1 this
    obtain ⟨tb, wt⟩ := mem_filter.1 ht
    have := (mem_filter.1 (inB w (mem_filter.2 ⟨mem_univ _, h⟩) t tb wt)).2
    exact ⟨t, tb, this.1, this.2, wt⟩
  have s3 : ∑ w ∈ U, mul G w = #U + #{w ∈ U | mul G w = 2} := by
    rw [card_eq_sum_ones U, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by rcases F.once_or_twice w with k | k <;> simp [k]
  have s4 : #{w ∈ U | mul G w = 2} + zeta G u v + 2 = #{w : V | mul G w = 2} := by
    have e : ({w | mul G w = 2} : Finset V) = insert u (insert v (({w ∈ U | mul G w = 2} : Finset V) ∪ ({w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ (G.Adj u w ∨ G.Adj v w)} : Finset V))) := by
      ext w; simp only [hU, mem_filter, mem_univ, true_and, mem_insert, mem_union]
      constructor
      · intro h
        by_cases a : w = u; · exact Or.inl a
        by_cases b : w = v; · exact Or.inr (Or.inl b)
        by_cases d : G.Adj u w ∨ G.Adj v w
        · exact Or.inr (Or.inr (Or.inr ⟨h, a, b, d⟩))
        · push Not at d; exact Or.inr (Or.inr (Or.inl ⟨⟨a, b, d⟩, h⟩))
      · rintro (h | h | h | h)
        exacts [h ▸ c.2.1, h ▸ c.2.2.1, h.2, h.1]
    have di : Disjoint ({w ∈ U | mul G w = 2} : Finset V) ({w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ (G.Adj u w ∨ G.Adj v w)} : Finset V) := by
      rw [disjoint_left]; intro w h1 h2
      have a := (mem_filter.1 (mem_filter.1 h1).1).2; have b := (mem_filter.1 h2).2.2.2.2
      exact b.elim a.2.2.1 a.2.2.2
    rw [e, card_insert_of_notMem (by simp [hU, c.1]), card_insert_of_notMem (by simp [hU]), card_union_of_disjoint di]; rfl
  rw [s2]; change #U + ∑ t ∈ B, #{w ∈ t | G.Adj u w ∨ G.Adj v w} + _ = _
  omega

/-! ### Section 2 -/

/-- The bases without `p` that contain the neighbours `N` of `p` are different. -/
theorem contact_sum (F : Family G) (p : V) (N : Finset V) (hN : ∀ w ∈ N, G.Adj p w) : ∑ w ∈ N, #{t ∈ bases G | p ∉ t ∧ w ∈ t} ≤ kk G p := by
  simp only [card_filter]; rw [sum_comm, kk_eq]
  refine sum_le_sum fun t ht => ?_
  by_cases hp : p ∈ t
  · simp [hp]
  · have := F.al_out ht hp
    simp only [hp, not_false_eq_true, true_and]
    rw [← this, ← card_filter]
    refine card_le_card fun w hw => ?_
    obtain ⟨a, b⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨b, hN w a⟩

theorem miss_extra {p w : V} (h : CommonMate.Extra G p w) : #{t ∈ bases G | p ∉ t ∧ w ∈ t} = mul G w := by
  rw [LooseFull.mul_eq]; congr 1; exact filter_congr fun t ht => ⟨fun k => k.2, fun k => ⟨fun q => h.2 ⟨t, ht, q, k⟩, k⟩⟩

theorem miss_mate {p w : V} (F : Family G) (pw : G.Adj p w) (w2 : mul G w = 2) : 1 ≤ #{t ∈ bases G | p ∉ t ∧ w ∈ t} := by
  have sub : #{t ∈ bases G | p ∈ t ∧ w ∈ t} ≤ 1 := card_le_one.2 fun s hs t ht => by
    obtain ⟨sb, ps, ws⟩ := mem_filter.1 hs; obtain ⟨tb, pt, wt⟩ := mem_filter.1 ht
    have k : ∀ s ∈ bases G, ∀ t ∈ bases G, p ∈ s → w ∈ s → p ∈ t → w ∈ t → s ⊆ t := fun s hs t ht xs ws xt wt u hu => by
      by_cases e1 : u = p
      · exact e1 ▸ xt
      by_cases e2 : u = w
      · exact e2 ▸ wt
      exact F.close ht xt wt pw.ne ((mem_bases.1 hs).1 u hu p xs e1) ((mem_bases.1 hs).1 u hu w ws e2)
    exact Subset.antisymm (k s sb t tb ps ws pt wt) (k t tb s sb pt wt ps ws)
  have e : mul G w = #{t ∈ bases G | p ∈ t ∧ w ∈ t} + #{t ∈ bases G | p ∉ t ∧ w ∈ t} := by
    rw [LooseFull.mul_eq, card_filter, card_filter, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by by_cases a : p ∈ t <;> by_cases b : w ∈ t <;> simp [a, b]
  omega

/-- `h + 2 q ≤ k(p)`; here `h + q = ords p`. -/
theorem twice_le (F : Family G) (p : V) : 2 * ords G p ≤ kk G p + hmates G p := by
  have a := contact_sum F p {w | mul G w = 2 ∧ G.Adj p w} fun w hw => (mem_filter.1 hw).2.2
  have b : ∑ w ∈ ({w | mul G w = 2 ∧ G.Adj p w} : Finset V), (2 - if TwoThreefold.Together G p w then 1 else 0) ≤ ∑ w ∈ ({w | mul G w = 2 ∧ G.Adj p w} : Finset V), #{t ∈ bases G | p ∉ t ∧ w ∈ t} :=
    sum_le_sum fun w hw => by
      obtain ⟨w2, pw⟩ := (mem_filter.1 hw).2
      split_ifs with h
      · exact miss_mate F pw w2
      · rw [miss_extra ⟨pw, h⟩, w2]
  have e : hmates G p = ∑ w ∈ ({w | mul G w = 2 ∧ G.Adj p w} : Finset V), if TwoThreefold.Together G p w then 1 else 0 := by
    rw [← card_filter, filter_filter, hmates]; congr 1; exact filter_congr fun w _ => by tauto
  have f : ∑ w ∈ ({w | mul G w = 2 ∧ G.Adj p w} : Finset V), (2 - if TwoThreefold.Together G p w then 1 else 0) + hmates G p = 2 * ords G p := by
    rw [e, ← sum_add_distrib, sum_congr rfl fun w _ => show (2 - if TwoThreefold.Together G p w then 1 else 0) + (if TwoThreefold.Together G p w then 1 else 0) = 2 by split_ifs <;> rfl, sum_const, smul_eq_mul, mul_comm]; rfl
  omega

theorem kk_load (F : Family G) (y : V) : TwoThreefold.load G y = kk G y := by
  have sq : TwoThreefold.NoSquare G := fun a b c d ac bd h1 h2 h3 h4 => bd (F.unique a c b d ac h1 h2.symm h4.symm h3)
  rw [TwoThreefold.load_eq sq]; unfold kk TwoThreefold.touched; rw [filter_filter]; congr 1
  exact filter_congr fun t _ => and_comm

/-- A private ray has at most two ordinary mates. -/
theorem hmates_le {p : V} (p1 : mul G p = 1) : hmates G p ≤ 2 := by
  rw [LooseFull.mul_eq] at p1
  obtain ⟨t, ht⟩ := card_eq_one.1 p1
  have h1 := mem_filter.1 (ht ▸ mem_singleton_self t : t ∈ ({t ∈ bases G | p ∈ t} : Finset _))
  have sub : ({w | mul G w = 2 ∧ G.Adj p w ∧ TwoThreefold.Together G p w} : Finset V) ⊆ t.erase p := fun w hw => by
    obtain ⟨-, pw, s, hs, ps, ws⟩ := (mem_filter.1 hw).2
    have : s ∈ ({t ∈ bases G | p ∈ t} : Finset _) := mem_filter.2 ⟨hs, ps⟩
    rw [ht, mem_singleton] at this
    exact mem_erase.2 ⟨pw.ne', this ▸ ws⟩
  have := card_le_card sub
  rw [card_erase_of_mem h1.2, (mem_bases.1 h1.1).2] at this; exact this

theorem input (C : Cited) {x : V → E} (h : Flat x) {n : ℕ} (hn : Nu x n) (L : ℕ) (bad : ∀ u v, Compatible (orthGraph x) u v → zeta (orthGraph x) u v ≤ L → 6 ≤ marks (orthGraph x) u v) :
    Input L (fulls (orthGraph x)) n x := by
  have F := (family h)
  have hc := h.critical C.thirteen
  have ld : ∀ v, mul (orthGraph x) v + kk (orthGraph x) v + 6 ≤ 13 := fun v => by
    have := C.load x h.ks (by rw [h.order]; norm_num) v; rwa [kk_load F, h.thirteen] at this
  have nx : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t := fun u v hu hv a => ((C.noExtra V x h u v hu hv).1 a).2
  have te : ∀ u v, Compatible (orthGraph x) u v → zeta (orthGraph x) u v ≤ L → 6 ≤ kk (orthGraph x) u + kk (orthGraph x) v ∧
      ∀ w, (orthGraph x).Adj u w → (orthGraph x).Adj v w → 6 + mul (orthGraph x) w ≤ kk (orthGraph x) u + kk (orthGraph x) v := fun u v c z => by
    have m := bad u v c z; have a := F.marks_add c.1 c.2.2.2
    exact ⟨by omega, fun w h1 h2 => by have := F.marks_common c.1 c.2.2.2 h1 h2; omega⟩
  refine ⟨h, rfl, hn, nx, fun v v2 => ⟨?_, by have := ld v; omega⟩, fun p p1 => ⟨hmates_le p1, ?_⟩, te⟩
  · by_contra k
    have no := FewMarksThirty.no_ordinary F hc v2 (by omega)
    have z : TwoHighStars.sharedMates (orthGraph x) v = 0 := by
      unfold TwoHighStars.sharedMates; rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ hw
      exact no w (by rcases h.once_or_twice w with q | q <;> [(have := hw.2.2; omega); exact q]) hw.1
    have e := NoSharedExtra.two_extras C.one h v2 z
    have a := contact_sum F v {w | CommonMate.Extra (orthGraph x) v w} fun w hw => (mem_filter.1 hw).2.1
    have b : ∑ w ∈ ({w | CommonMate.Extra (orthGraph x) v w} : Finset V), 1 ≤ ∑ w ∈ ({w | CommonMate.Extra (orthGraph x) v w} : Finset V), #{t ∈ bases (orthGraph x) | v ∉ t ∧ w ∈ t} :=
      sum_le_sum fun w hw => by rw [miss_extra (mem_filter.1 hw).2]; rcases h.once_or_twice w with q | q <;> omega
    rw [← card_eq_sum_ones] at b
    unfold CommonMate.extraDeg at e; omega
  · have a := twice_le F p; have b := ld p; have m2 := hmates_le p1
    by_contra k
    -- the only case beyond `h + 2 q ≤ 6`: the limit is at least four, and `h + 2 q = 6`
    have L4 : 4 ≤ L ∧ kk (orthGraph x) p = 6 ∧ hmates (orthGraph x) p + 2 ≤ ords (orthGraph x) p := by
      unfold cap at k; rw [p1] at b
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs at k <;> omega
    have q2 : 1 < #{w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj p w ∧ ¬TwoThreefold.Together (orthGraph x) p w} := by
      have e : ords (orthGraph x) p = hmates (orthGraph x) p + #{w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj p w ∧ ¬TwoThreefold.Together (orthGraph x) p w} := by
        unfold ords hmates; rw [← card_filter_add_card_filter_not (s := ({w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj p w} : Finset V)) (TwoThreefold.Together (orthGraph x) p), filter_filter, filter_filter]
        congr 2 <;> exact filter_congr fun w _ => by tauto
      omega
    obtain ⟨u, hu, v, hv, uv⟩ := one_lt_card.1 q2
    obtain ⟨-, u2, pu, tu⟩ := mem_filter.1 hu; obtain ⟨-, v2, pv, tv⟩ := mem_filter.1 hv
    have na : ¬(orthGraph x).Adj u v := fun q => tu ⟨_, base_of pu pv q, by simp, by simp⟩
    have c : Compatible (orthGraph x) u v := ⟨uv, u2, v2, na⟩
    have b1 := TwoThreefold.pair_load_bound h.ks pu tu; have b2 := TwoThreefold.pair_load_bound h.ks pv tv
    rw [kk_load F, kk_load F, h.thirteen] at b1 b2
    -- at most two ordinary neighbours of each
    have z2 : ∀ u, mul (orthGraph x) u = 2 → (orthGraph x).Adj p u → ¬TwoThreefold.Together (orthGraph x) p u → kk (orthGraph x) u ≤ 3 → ords (orthGraph x) u ≤ 2 := fun u u2 pu tu k3 => by
      have hp : p ∉ ({w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj u w} : Finset V) := fun q => by have := (mem_filter.1 q).2.1; omega
      have s := contact_sum F u (insert p ({w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj u w} : Finset V)) fun w hw => by
        rcases mem_insert.1 hw with rfl | hw; exacts [pu.symm, (mem_filter.1 hw).2.2]
      rw [sum_insert hp, miss_extra (p := u) (w := p) ⟨pu.symm, fun ⟨t, a, b, c⟩ => tu ⟨t, a, c, b⟩⟩, p1] at s
      have s' : ∑ w ∈ ({w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj u w} : Finset V), 1 ≤ ∑ w ∈ ({w | mul (orthGraph x) w = 2 ∧ (orthGraph x).Adj u w} : Finset V), #{t ∈ bases (orthGraph x) | u ∉ t ∧ w ∈ t} :=
        sum_le_sum fun w hw => miss_mate F (mem_filter.1 hw).2.2 (mem_filter.1 hw).2.1
      rw [← card_eq_sum_ones] at s'; unfold ords; omega
    have zz : zeta (orthGraph x) u v ≤ ords (orthGraph x) u + ords (orthGraph x) v := by
      unfold zeta ords; refine (card_le_card fun w hw => ?_).trans (card_union_le _ _)
      obtain ⟨-, w2, -, -, k⟩ := mem_filter.1 hw
      rcases k with k | k
      exacts [mem_union_left _ (mem_filter.2 ⟨mem_univ _, w2, k⟩), mem_union_right _ (mem_filter.2 ⟨mem_univ _, w2, k⟩)]
    have y1 := z2 u u2 pu tu (by omega); have y2 := z2 v v2 pv tv (by omega)
    have := (te u v c (by omega)).2 p pu.symm pv.symm
    omega

theorem zeta_le {x : V → E} (h : Flat x) (u v : V) (c : Compatible (orthGraph x) u v) : zeta (orthGraph x) u v ≤ 8 := by
  have a := h.ten
  have sub : ({w | mul (orthGraph x) w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ((orthGraph x).Adj u w ∨ (orthGraph x).Adj v w)} : Finset V) ⊆ (({w | mul (orthGraph x) w = 2} : Finset V).erase u).erase v := fun w hw => by
    obtain ⟨-, w2, a, b, -⟩ := mem_filter.1 hw
    exact mem_erase.2 ⟨b, mem_erase.2 ⟨a, mem_filter.2 ⟨mem_univ _, w2⟩⟩⟩
  have := card_le_card sub
  rw [card_erase_of_mem (mem_erase.2 ⟨c.1.symm, mem_filter.2 ⟨mem_univ _, c.2.2.1⟩⟩), card_erase_of_mem (s := ({w | mul (orthGraph x) w = 2} : Finset V)) (a := u) (mem_filter.2 ⟨mem_univ _, c.2.1⟩), a] at this
  exact this

theorem Nu.eq {x : V → E} {m n : ℕ} (h : Nu x m) (k : Nu x n) : m = n := by
  obtain ⟨⟨M, a, rfl⟩, b⟩ := h; obtain ⟨⟨M', a', rfl⟩, b'⟩ := k
  exact le_antisymm (b' M a) (b M' a')

/-- **The theorem of 107v.** -/
theorem theorem107v (C : Cited) (R : Runs) : Theorem107v := by
  intro V _ x h
  obtain ⟨n, hn, k⟩ := C.kinds V x h
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at k
  constructor
  · by_contra no
    push Not at no
    have I := input C h hn 8 fun u v c _ => no u v c
    rcases k with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rw [a] at I
    exacts [R.all05 V x I, R.all14 V x I, R.all15 V x I, R.all24 V x I, R.all25 V x I, R.all34 V x I]
  · intro s
    by_contra no
    push Not at no
    have I := input C h hn 3 fun u v c z => by by_contra q; have := no u v c (by omega); omega
    rcases s with s | ⟨s, e⟩ | ⟨s, e⟩
    · have : n = 5 := by omega
      subst this; rw [s] at I; exact R.three05 V x I
    · obtain rfl := hn.eq e; rw [s] at I; exact R.three14 V x I
    · obtain rfl := hn.eq e; rw [s] at I; exact R.three25 V x I

/-- **After the marks are increased to five on private rays** there are `14 + ζ` available rays: before, `19 - M + ζ`. -/
theorem available_flat {x : V → E} (h : Flat x) {u v : V} (c : Compatible (orthGraph x) u v) : #(avail (orthGraph x) u v) + marks (orthGraph x) u v = 19 + zeta (orthGraph x) u v := by
  have a := available V (orthGraph x) (family h) u v c
  have b : #{w : V | mul (orthGraph x) w = 2} = 10 := h.ten
  omega

end FewMarksFlat
