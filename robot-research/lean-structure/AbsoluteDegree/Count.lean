import AbsoluteDegree.Graph
import FlatBudget.Main

/-! Some frame has `N ≤ n + 6` (074b, sections 2 and 3). -/

open Classical TriangleRules
open NoFourfold (NoSquare Shared through Extra Covered)
open FlatBudget (extraGraph sharedIn numExtra numPairs numShared Linear Flat)

namespace AbsoluteDegree

variable {V : Type} [Fintype V] {G : SimpleGraph V} {e : Fin 3 → V}

/-- The chart for the coordinate `i` has at most `n + 6` variables; `1.414 < √2`. -/
def Good (G : SimpleGraph V) (e : Fin 3 → V) (i : Fin 3) : Prop :=
  1000 * (interior G e).card < 1000 * ff G e i + 1414 * (10 + rr G e)

theorem ff0 : ff G e 0 = F G e 1 + F G e 2 := by
  unfold ff; rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide]; simp
theorem ff1 : ff G e 1 = F G e 0 + F G e 2 := by
  unfold ff; rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide]; simp
theorem ff2 : ff G e 2 = F G e 0 + F G e 1 := by
  unfold ff; rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]; simp

/-- First step: `h ≤ 6`, so the degrees in a base sum to at most 12. -/
theorem degrees_le (hG : Hyp G) (he : Frame G e) (hn : Fintype.card V ≤ 31)
    (hbad : ∀ i, ¬Good G e i) : ∑ c, G.degree (e c) ≤ 12 := by
  have h1 : ∀ c, 2 * (plane G e c).card ≤ F G e c + 3 * (dropped G e c).card ∧
      2 * (dropped G e c).card ≤ (plane G e c).card := by
    intro c
    have h2 := F_ge hG he c (fun _ => 1) fun v hv w hw h => (mate_inn hG he hv hw h).1
    have h3 := card_plane_eq (G := G) (e := e) c
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  have h4 := card_all hG.sq he
  have b0 := hbad 0
  have b1 := hbad 1
  have b2 := hbad 2
  unfold Good rr at b0 b1 b2
  rw [ff0] at b0; rw [ff1] at b1; rw [ff2] at b2
  have p0 := card_plane he 0
  have p1 := card_plane he 1
  have p2 := card_plane he 2
  have f0 := h1 0
  have f1 := h1 1
  have f2 := h1 2
  rw [Fin.sum_univ_three] at b0 b1 b2 h4 ⊢
  omega

noncomputable abbrev TT (G : SimpleGraph V) : Finset (Finset V) := G.cliqueFinset 3

theorem mem_TT {t : Finset V} : t ∈ TT G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

theorem linearT (sq : NoSquare G) : Linear (TT G) := by
  intro s hs t ht hst
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  rw [Finset.mem_inter] at ha hb
  rw [mem_TT] at hs ht
  have hs' := hs
  have ht' := ht
  obtain ⟨p, q, ap, aq, pq, rfl⟩ := tri_mem hs ha.1
  obtain ⟨p', q', ap', aq', pq', rfl⟩ := tri_mem ht ha.2
  have key : ∀ x y x' y', G.Adj a x → G.Adj a y → G.Adj x y → G.Adj a x' → G.Adj a y' →
      G.Adj x' y' → x = x' → y = y' := by
    intro x y x' y' h1 h2 h3 h4 h5 h6 h7
    subst h7
    rcases sq a y x y' h2 h3.symm h6 h5.symm with h | h
    · exact absurd h h1.ne
    · exact h
  have hb1 : b = p ∨ b = q := by
    have := hb.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hab.symm
  have hb2 : b = p' ∨ b = q' := by
    have := hb.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left hab.symm
  apply hst
  rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
  · have := key _ _ _ _ ap aq pq ap' aq' pq' (h1.symm.trans h2)
    rw [← h1, ← h2, this]
  · have := key _ _ _ _ ap aq pq aq' ap' pq'.symm (h1.symm.trans h2)
    rw [← h1, ← h2, this, Finset.pair_comm]
  · have := key _ _ _ _ aq ap pq.symm ap' aq' pq' (h1.symm.trans h2)
    rw [← h1, ← h2, this, Finset.pair_comm]
  · have := key _ _ _ _ aq ap pq.symm aq' ap' pq'.symm (h1.symm.trans h2)
    rw [← h1, ← h2, this]

theorem mem_through {t : Finset V} {v : V} : t ∈ through (TT G) v ↔ t ∈ TT G ∧ v ∈ t := by
  unfold through; exact Finset.mem_filter

/-- Two neighbours for each base, and the extra ones. -/
theorem degree_ge (sq : NoSquare G) (v : V) :
    2 * (through (TT G) v).card + (extraGraph G (TT G)).degree v ≤ G.degree v := by
  have h1 : ((through (TT G) v).biUnion fun t => t.erase v).card = 2 * (through (TT G) v).card := by
    rw [Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
    · intro t ht
      rw [mem_through, mem_TT] at ht
      rw [Finset.card_erase_of_mem ht.2, ht.1.card_eq]
    · intro s hs t ht hst
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw hw'
      rw [Finset.mem_erase] at hw hw'
      have h2 := linearT sq s (mem_through.1 hs).1 t (mem_through.1 ht).1 hst
      rw [Finset.card_le_one] at h2
      exact hw.1 (h2 w (Finset.mem_inter.2 ⟨hw.2, hw'.2⟩) v
        (Finset.mem_inter.2 ⟨(mem_through.1 hs).2, (mem_through.1 ht).2⟩))
  rw [← h1, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun w hw => ?_
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨t, ht, hw⟩ := Finset.mem_biUnion.1 h
      rw [mem_through, mem_TT] at ht
      rw [Finset.mem_erase] at hw
      exact ht.1.isClique ht.2 hw.2 hw.1.symm
    · rw [SimpleGraph.mem_neighborFinset] at h
      exact h.1.1
  · rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨t, ht, hw⟩ := Finset.mem_biUnion.1 hw
    rw [mem_through] at ht
    rw [SimpleGraph.mem_neighborFinset] at hw'
    exact hw'.1.2 t ht.1 ht.2 (Finset.mem_erase.1 hw).2

theorem shared_iff {v : V} : Shared (TT G) v ↔ 2 ≤ (through (TT G) v).card := by
  unfold Shared
  rw [show 2 ≤ (through (TT G) v).card ↔ 1 < (through (TT G) v).card from Iff.rfl,
    Finset.one_lt_card]
  constructor
  · rintro ⟨s, hs, t, ht, h, h1, h2⟩
    exact ⟨s, mem_through.2 ⟨hs, h1⟩, t, mem_through.2 ⟨ht, h2⟩, h⟩
  · rintro ⟨s, hs, t, ht, h⟩
    rw [mem_through] at hs ht
    exact ⟨s, hs.1, t, ht.1, h, hs.2, ht.2⟩

theorem through_pos (hG : Hyp G) (v : V) : 1 ≤ (through (TT G) v).card := by
  obtain ⟨a, b, h1, h2, h3⟩ := hG.tri v
  exact Finset.card_pos.2 ⟨{v, a, b}, mem_through.2 ⟨tri_of_adj h1 h2 h3, by simp⟩⟩

theorem frame_of {v a b : V} (h1 : G.Adj v a) (h2 : G.Adj v b) (h3 : G.Adj a b) :
    Frame G ![v, a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · exact h1
  · exact h2
  · exact h1.symm
  · exact h3
  · exact h2.symm
  · exact h3.symm

/-- Second step: no ray in three bases. -/
theorem flat (hG : Hyp G) (hneed : ∀ q, Needed G q) (hun : GraphUncolourable G (TT G))
    (h12 : ∀ e, Frame G e → ∑ c, G.degree (e c) ≤ 12) : Flat (TT G) := by
  intro x
  by_contra hx
  have dx := degree_ge hG.sq x
  have base : ∀ t ∈ through (TT G) x, ∀ y ∈ t, y ≠ x → G.degree x ≤ 6 ∧ G.degree y ≤ 3 := by
    intro t ht y hy hyx
    rw [mem_through, mem_TT] at ht
    obtain ⟨a, b, h1, h2, h3, rfl⟩ := tri_mem ht.1 ht.2
    have h4 := h12 _ (frame_of h1 h2 h3)
    rw [Fin.sum_univ_three] at h4
    change G.degree x + G.degree a + G.degree b ≤ 12 at h4
    have a3 := hG.three a
    have b3 := hG.three b
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hyx
    · omega
    · omega
  have thr1 : ∀ y, G.Adj x y → (through (TT G) y).card ≤ 1 := by
    intro y hy
    have hin : ∃ t ∈ through (TT G) x, y ∈ t := by
      by_contra hno
      push Not at hno
      have h1 : 1 ≤ (extraGraph G (TT G)).degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_pos.2 ⟨y, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        have cov : ∀ v, Covered (TT G) v := fun v => by
          obtain ⟨t, ht⟩ := Finset.card_pos.1 (through_pos hG v)
          exact ⟨t, (mem_through.1 ht).1, (mem_through.1 ht).2⟩
        exact ⟨⟨hy, fun t ht hxt hyt => hno t (mem_through.2 ⟨ht, hxt⟩) hyt⟩, cov x, cov y⟩
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (through_pos hG x)
      have h2 := mem_through.1 ht
      obtain ⟨a, b, h3, h4, h5, rfl⟩ := tri_mem (mem_TT.1 h2.1) h2.2
      have := (base _ ht a (by simp) h3.ne').1
      omega
    obtain ⟨t, ht, hyt⟩ := hin
    have h1 := (base t ht y hyt hy.ne').2
    have h2 := degree_ge hG.sq y
    omega
  obtain ⟨c, hxc, hc, ht⟩ := hneed x
  obtain ⟨t, htT, hno⟩ := hun ({v | v ∈ c ∧ ¬G.Adj x v} ∪ {x}) (by
    rintro v (hv | hv) w (hw | hw)
    · exact hc v hv.1 w hw.1
    · rw [Set.mem_singleton_iff] at hw; subst hw; exact fun h => hv.2 h.symm
    · rw [Set.mem_singleton_iff] at hv; subst hv; exact hw.2
    · rw [Set.mem_singleton_iff] at hv hw; subst hv; subst hw; exact G.loopless.irrefl _)
  have hxt : x ∉ t := fun h => hno x h (Or.inr rfl)
  obtain ⟨v, hvt, hvc⟩ := ht t htT hxt
  have hxv : G.Adj x v := by
    by_contra h; exact hno v hvt (Or.inl ⟨hvc, h⟩)
  have h1 := thr1 v hxv
  rw [Finset.card_le_one] at h1
  -- the base with `x`
  have hin : ∃ s ∈ through (TT G) x, v ∈ s := by
    by_contra hno
    push Not at hno
    have h2 : 1 ≤ (extraGraph G (TT G)).degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_pos.2 ⟨v, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      have cov : ∀ v, Covered (TT G) v := fun v => by
        obtain ⟨t, ht⟩ := Finset.card_pos.1 (through_pos hG v)
        exact ⟨t, (mem_through.1 ht).1, (mem_through.1 ht).2⟩
      exact ⟨⟨hxv, fun t ht hxt hyt => hno t (mem_through.2 ⟨ht, hxt⟩) hyt⟩, cov x, cov v⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (through_pos hG x)
    have h2 := mem_through.1 ht
    obtain ⟨a, b, h3, h4, h5, rfl⟩ := tri_mem (mem_TT.1 h2.1) h2.2
    have := (base _ ht a (by simp) h3.ne').1
    omega
  obtain ⟨s, hs, hvs⟩ := hin
  have := h1 t (mem_through.2 ⟨htT, hvt⟩) s (mem_through.2 ⟨(mem_through.1 hs).1, hvs⟩)
  exact hxt (this ▸ (mem_through.1 hs).2)

/-- A base with exactly one shared ray. -/
def Leaf (G : SimpleGraph V) (t : Finset V) : Prop := t ∈ TT G ∧ (sharedIn (TT G) t).card = 1

noncomputable def leafNbrs (G : SimpleGraph V) (t : Finset V) : Finset (Finset V) :=
  (TT G).filter fun s => s ≠ t ∧ (sharedIn (TT G) s).card = 1 ∧ (s ∩ t).Nonempty

theorem two_through (hF : Flat (TT G)) {v : V} {r s t : Finset V} (hr : r ∈ through (TT G) v)
    (hs : s ∈ through (TT G) v) (ht : t ∈ through (TT G) v) (h1 : r ≠ t) (h2 : s ≠ t) : r = s := by
  by_contra h
  have h3 : ({r, s, t} : Finset (Finset V)) ⊆ through (TT G) v := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have h4 := Finset.card_le_card h3
  rw [Finset.card_eq_three.2 ⟨r, s, t, h, h1, h2, rfl⟩] at h4
  have := hF v
  omega

/-- One plane of a frame, all rays being in at most two bases. -/
theorem plane_cases (hG : Hyp G) (hF : Flat (TT G)) (he : Frame G e) (c : Fin 3) :
    ((through (TT G) (e c)).card = 1 ∧ (dropped G e c).card = 0 ∧ 2 * (plane G e c).card ≤ F G e c) ∨
    ((through (TT G) (e c)).card = 2 ∧ (dropped G e c).card = 1 ∧
      2 * (plane G e c).card ≤ F G e c + 3 ∧
      (2 * (plane G e c).card ≤ F G e c + 2 ∨
        ∃ s ∈ leafNbrs G {e 0, e 1, e 2}, e c ∈ s)) := by
  set t : Finset V := {e 0, e 1, e 2} with ht
  have mem_t : ∀ v, v ∈ t ↔ ∃ a, v = e a := by
    intro v
    simp only [ht, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false]
  have tT : t ∈ TT G := tri_of_adj (he 0 1 (by decide)) (he 0 2 (by decide)) (he 1 2 (by decide))
  have ct : t ∈ through (TT G) (e c) := mem_through.2 ⟨tT, (mem_t _).2 ⟨c, rfl⟩⟩
  have pairT : ∀ v ∈ plane G e c, ∀ w ∈ plane G e c, G.Adj v w →
      ({e c, v, w} : Finset V) ∈ through (TT G) (e c) ∧ ({e c, v, w} : Finset V) ≠ t := by
    intro v hv w hw h
    rw [mem_plane] at hv hw
    refine ⟨mem_through.2 ⟨tri_of_adj hv.1 hw.1 h, by simp⟩, fun h2 => ?_⟩
    obtain ⟨a, ha⟩ := (mem_t v).1 (h2 ▸ by simp)
    exact hv.2 a ha
  have dsub : dropped G e c ⊆ plane G e c := Finset.sdiff_subset
  have dle : (dropped G e c).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro v hv v' hv'
    obtain ⟨w, hw, h1, -⟩ := exists_mate hG.sq hv
    obtain ⟨w', hw', h1', -⟩ := exists_mate hG.sq hv'
    have p := pairT v (dsub hv) w (chosen_sub hw) h1
    have p' := pairT v' (dsub hv') w' (chosen_sub hw') h1'
    have eqb := two_through hF p.1 p'.1 ct p.2 p'.2
    have : v' ∈ ({e c, v, w} : Finset V) := eqb ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h ((mem_plane.1 (dsub hv')).2 c)
    · exact h.symm
    · subst h; exact absurd hw (Finset.mem_sdiff.1 hv').2
  have h1 := F_ge hG he c (fun _ => 1) fun v hv w hw h => (mate_inn hG he hv hw h).1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  have t1 := through_pos hG (e c)
  have t2 := hF (e c)
  by_cases h2 : (through (TT G) (e c)).card = 1
  · left
    have h3 : (dropped G e c).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw, hvw, -⟩ := exists_mate hG.sq hv
      have p := pairT v (dsub hv) w (chosen_sub hw) hvw
      exact p.2 (Finset.card_le_one.1 h2.le _ p.1 _ ct)
    exact ⟨h2, h3, by omega⟩
  · right
    have h3 : (through (TT G) (e c)).card = 2 := by omega
    obtain ⟨s, hs, hst⟩ := Finset.exists_mem_ne (by omega : 1 < (through (TT G) (e c)).card) t
    have hs' := mem_through.1 hs
    obtain ⟨a, b, ha, hb, hab, hsab⟩ := tri_mem (mem_TT.1 hs'.1) hs'.2
    have off : ∀ v ∈ s, v ≠ e c → ∀ k, v ≠ e k := by
      intro v hv hvc k hk
      have := linearT hG.sq s hs'.1 t tT hst
      rw [Finset.card_le_one] at this
      exact hvc (this v (Finset.mem_inter.2 ⟨hv, (mem_t v).2 ⟨k, hk⟩⟩) (e c)
        (Finset.mem_inter.2 ⟨hs'.2, (mem_t _).2 ⟨c, rfl⟩⟩))
    have aP : a ∈ plane G e c := mem_plane.2 ⟨ha, off a (by rw [hsab]; simp) ha.ne'⟩
    have bP : b ∈ plane G e c := mem_plane.2 ⟨hb, off b (by rw [hsab]; simp) hb.ne'⟩
    have dpos : 1 ≤ (dropped G e c).card := by
      refine Finset.card_pos.2 ?_
      by_cases h : a ∈ chosen G e c
      · exact ⟨b, Finset.mem_sdiff.2 ⟨bP, fun h' => chosen_pair h h' hab⟩⟩
      · exact ⟨a, Finset.mem_sdiff.2 ⟨aP, h⟩⟩
    refine ⟨h3, by omega, by omega, ?_⟩
    by_cases hleaf : (sharedIn (TT G) s).card = 1
    · right
      refine ⟨s, Finset.mem_filter.2 ⟨hs'.1, hst, hleaf, e c, ?_⟩, hs'.2⟩
      exact Finset.mem_inter.2 ⟨hs'.2, (mem_t _).2 ⟨c, rfl⟩⟩
    · left
      have cS : e c ∈ sharedIn (TT G) s := Finset.mem_filter.2 ⟨hs'.2, shared_iff.2 h3.ge⟩
      have : 1 < (sharedIn (TT G) s).card := by
        have := Finset.card_pos.2 ⟨_, cS⟩; omega
      obtain ⟨z, hz, hzc⟩ := Finset.exists_mem_ne this (e c)
      have hz' := Finset.mem_filter.1 hz
      have z4 : 4 ≤ G.degree z := by
        have := degree_ge hG.sq z
        have := shared_iff.1 hz'.2
        omega
      have h4 := F_ge hG he c (fun _ => 2) fun v hv w hw h => by
        refine (mate_inn hG he hv hw h).2 ?_
        have p := pairT v (dsub hv) w (chosen_sub hw) h
        have eqb := two_through hF p.1 hs ct p.2 hst
        have hz2 := hz'.1
        rw [← eqb] at hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h | h | h
        · exact absurd h hzc
        · exact Or.inl (h ▸ z4)
        · exact Or.inr (h ▸ z4)
      simp only [Finset.sum_const, smul_eq_mul] at h4
      omega

/-- The price of one base, if no chart of its frame is small enough. -/
theorem base_price (hG : Hyp G) (hF : Flat (TT G)) (hn : Fintype.card V ≤ 31)
    (hbad : ∀ e, Frame G e → ∀ i, ¬Good G e i) {t : Finset V} (ht : t ∈ TT G) :
    155524 * ∑ v ∈ t, G.degree v + 231628 * (sharedIn (TT G) t).card.choose 2 +
      240710 * (sharedIn (TT G) t).card + (if (sharedIn (TT G) t).card = 1 then 260458 else 0) ≤
    161290 * 6 + 155524 * (6 + 2 * (sharedIn (TT G) t).card) + 260458 * (leafNbrs G t).card := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_TT.1 ht)
  let e : Fin 3 → V := ![a, b, d]
  have he : Frame G e := frame_of hab had hbd
  have h12 := degrees_le hG he hn (hbad e he)
  have hall := card_all hG.sq he
  have p0 := card_plane he 0
  have p1 := card_plane he 1
  have p2 := card_plane he 2
  have g0 := hbad e he 0
  have g1 := hbad e he 1
  have g2 := hbad e he 2
  unfold Good rr at g0 g1 g2
  rw [ff0] at g0; rw [ff1] at g1; rw [ff2] at g2
  rw [Fin.sum_univ_three] at g0 g1 g2 hall h12
  have q : (sharedIn (TT G) {a, b, d}).card = (if 2 ≤ (through (TT G) (e 0)).card then 1 else 0) +
      (if 2 ≤ (through (TT G) (e 1)).card then 1 else 0) +
      (if 2 ≤ (through (TT G) (e 2)).card then 1 else 0) := by
    unfold sharedIn
    rw [Finset.card_filter, Finset.sum_insert (by simp [hab.ne, had.ne]),
      Finset.sum_insert (by simp [hbd.ne]), Finset.sum_singleton]
    simp only [shared_iff, add_assoc]
    rfl
  have sd : ∑ v ∈ ({a, b, d} : Finset V), G.degree v =
      G.degree (e 0) + G.degree (e 1) + G.degree (e 2) := by
    rw [Finset.sum_insert (by simp [hab.ne, had.ne]), Finset.sum_insert (by simp [hbd.ne]),
      Finset.sum_singleton, add_assoc]; rfl
  have L : ∀ C : Finset (Fin 3), (∀ c ∈ C, ∃ s ∈ leafNbrs G {e 0, e 1, e 2}, e c ∈ s) →
      C.card ≤ (leafNbrs G {a, b, d}).card := by
    intro C hC
    choose! s hs hs' using hC
    refine Finset.card_le_card_of_injOn s hs fun c hc c' hc' h => ?_
    by_contra hcc
    have h1 := Finset.mem_filter.1 (hs c hc)
    have h2 := linearT hG.sq _ h1.1 _ ht h1.2.1
    rw [Finset.card_le_one] at h2
    have mt : ∀ k, e k ∈ ({a, b, d} : Finset V) := by
      intro k; fin_cases k <;> simp [e]
    have h3 := h2 (e c) (Finset.mem_inter.2 ⟨hs' c hc, mt c⟩) (e c')
      (Finset.mem_inter.2 ⟨h ▸ hs' c' hc', mt c'⟩)
    exact (he c c' hcc).ne h3
  rw [q, sd]
  have d0 := degree_ge hG.sq (e 0)
  have d1 := degree_ge hG.sq (e 1)
  have d2 := degree_ge hG.sq (e 2)
  have t0 := hG.three (e 0)
  have t1 := hG.three (e 1)
  have t2 := hG.three (e 2)
  rcases plane_cases hG hF he 0 with ⟨x0, y0, z0⟩ | ⟨x0, y0, z0, w0⟩ <;>
  rcases plane_cases hG hF he 1 with ⟨x1, y1, z1⟩ | ⟨x1, y1, z1, w1⟩ <;>
  rcases plane_cases hG hF he 2 with ⟨x2, y2, z2⟩ | ⟨x2, y2, z2, w2⟩ <;>
  simp only [x0, x1, x2, Nat.reduceLeDiff, le_refl, ite_true, ite_false, Nat.reduceAdd,
    Nat.reduceEqDiff, Nat.choose_self, Nat.choose_zero_succ, Nat.choose_one_right, zero_add, add_zero,
    (by decide : Nat.choose 1 2 = 0), (by decide : Nat.choose 3 2 = 3), (by decide : Nat.choose 0 2 = 0)]
  · omega
  · omega
  · omega
  · have l1 := fun h => L {1} (by simpa using h)
    have l2 := fun h => L {2} (by simpa using h)
    simp only [Finset.card_singleton] at l1 l2
    rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2 <;> first | (have := l1 w1; omega) | (have := l2 w2; omega) | omega
  · omega
  · have l1 := fun h => L {0} (by simpa using h)
    have l2 := fun h => L {2} (by simpa using h)
    simp only [Finset.card_singleton] at l1 l2
    rcases w0 with w1 | w1 <;> rcases w2 with w2 | w2 <;> first | (have := l1 w1; omega) | (have := l2 w2; omega) | omega
  · have l1 := fun h => L {0} (by simpa using h)
    have l2 := fun h => L {1} (by simpa using h)
    simp only [Finset.card_singleton] at l1 l2
    rcases w0 with w0 | w0 <;> rcases w1 with w1 | w1 <;> first | (have := l1 w0; omega) | (have := l2 w1; omega) | omega
  · have l01 := fun h h' => L {0, 1} (by simpa using ⟨h, h'⟩)
    have l02 := fun h h' => L {0, 2} (by simpa using ⟨h, h'⟩)
    have l12 := fun h h' => L {1, 2} (by simpa using ⟨h, h'⟩)
    rw [show ({0, 1} : Finset (Fin 3)).card = 2 by decide] at l01
    rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide] at l02
    rw [show ({1, 2} : Finset (Fin 3)).card = 2 by decide] at l12
    rcases w0 with w0 | w0 <;> rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2 <;>
      first | (have := l01 w0 w1; omega) | (have := l02 w0 w2; omega) | (have := l12 w1 w2; omega) | omega

theorem double_count (g : V → ℕ) :
    ∑ t ∈ TT G, ∑ v ∈ t, g v = ∑ v, (through (TT G) v).card * g v := by
  have h1 : ∀ v, (through (TT G) v).card * g v = ∑ t ∈ TT G, if v ∈ t then g v else 0 := by
    intro v
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem leaf_count (hF : Flat (TT G)) :
    ∑ t ∈ TT G, (leafNbrs G t).card ≤ ∑ t ∈ TT G, if (sharedIn (TT G) t).card = 1 then 1 else 0 := by
  have h1 : ∀ t, (leafNbrs G t).card =
      ∑ s ∈ TT G, if s ≠ t ∧ (sharedIn (TT G) s).card = 1 ∧ (s ∩ t).Nonempty then 1 else 0 := by
    intro t; unfold leafNbrs; rw [Finset.card_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s hs => ?_
  by_cases h : (sharedIn (TT G) s).card = 1
  · rw [if_pos h, ← Finset.card_filter, Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨v, hv⟩ := ht.2.2.2
    obtain ⟨v', hv'⟩ := ht'.2.2.2
    rw [Finset.mem_inter] at hv hv'
    have m1 : v ∈ sharedIn (TT G) s := Finset.mem_filter.2 ⟨hv.1, s, hs, t, ht.1, ht.2.1, hv.1, hv.2⟩
    have m2 : v' ∈ sharedIn (TT G) s :=
      Finset.mem_filter.2 ⟨hv'.1, s, hs, t', ht'.1, ht'.2.1, hv'.1, hv'.2⟩
    obtain rfl := Finset.card_le_one.1 h.le v m1 v' m2
    exact two_through hF (mem_through.2 ⟨ht.1, hv.2⟩) (mem_through.2 ⟨ht'.1, hv'.2⟩)
      (mem_through.2 ⟨hs, hv.1⟩) ht.2.1.symm ht'.2.1.symm
  · simp [h]

/-- **Sections 2 and 3**: some frame has a small chart. -/
theorem exists_good {x : V → E} (hx : TakeOver.Position G x) (hG : Hyp G)
    (hneed : ∀ q, Needed G q) (hun : GraphUncolourable G (TT G)) (hn : Fintype.card V ≤ 31) :
    ∃ e, Frame G e ∧ ∃ i, Good G e i := by
  by_contra hno
  have hbad : ∀ e, Frame G e → ∀ i, ¬Good G e i := fun e he i h => hno ⟨e, he, i, h⟩
  have hF : Flat (TT G) := flat hG hneed hun fun e he => degrees_le hG he hn (hbad e he)
  have B := FlatBudget.budget_theorem x G (TT G) hx (fun t ht => mem_TT.1 ht) (linearT hG.sq) hF hun
  have S := Finset.sum_le_sum fun t (ht : t ∈ TT G) => base_price hG hF hn hbad ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at S
  rw [double_count] at S
  have leafs := leaf_count hF
  have leafs' : (∑ t ∈ TT G, if (sharedIn (TT G) t).card = 1 then 260458 else 0) =
      260458 * ∑ t ∈ TT G, if (sharedIn (TT G) t).card = 1 then 1 else 0 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [leafs'] at S
  have W : numPairs (TT G) = ∑ t ∈ TT G, (sharedIn (TT G) t).card.choose 2 := rfl
  have Q : ∑ t ∈ TT G, (sharedIn (TT G) t).card = 2 * numShared (TT G) := by
    have h1 : ∀ t ∈ TT G, (sharedIn (TT G) t).card = ∑ v ∈ t, if Shared (TT G) v then 1 else 0 :=
      fun t _ => by unfold sharedIn; rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, double_count]
    unfold numShared
    rw [Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : Shared (TT G) v
    · have h2 := shared_iff.1 h
      have h3 := hF v
      rw [if_pos h]; omega
    · simp [h]
  have T3 : 3 * (TT G).card = Fintype.card V + numShared (TT G) := by
    have h1 : ∑ t ∈ TT G, ∑ v ∈ t, 1 = 3 * (TT G).card := by
      rw [Finset.sum_congr rfl fun t ht => by
        rw [Finset.sum_const, (mem_TT.1 ht).card_eq], Finset.sum_const]; simp [mul_comm]
    rw [← h1, double_count, ← Finset.card_univ, Finset.card_eq_sum_ones]
    unfold numShared
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 := hF v
    have h4 := through_pos hG v
    by_cases h : Shared (TT G) v
    · have h2 := shared_iff.1 h
      rw [if_pos h]; omega
    · rw [if_neg h]; rw [shared_iff] at h; omega
  have D : 2 * numExtra G (TT G) + 2 * Fintype.card V + 6 * numShared (TT G) ≤
      ∑ v, (through (TT G) v).card * G.degree v := by
    unfold numExtra numShared
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, ← Finset.card_univ, Finset.card_eq_sum_ones,
      Finset.card_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 := degree_ge hG.sq v
    have h3 := hF v
    have h4 := through_pos hG v
    by_cases h : Shared (TT G) v
    · have h2 := shared_iff.1 h
      have h5 : (through (TT G) v).card = 2 := by omega
      rw [if_pos h, h5]; omega
    · rw [if_neg h]; rw [shared_iff] at h
      have h5 : (through (TT G) v).card = 1 := by omega
      rw [h5]; omega
  rw [W] at B
  omega

end AbsoluteDegree
