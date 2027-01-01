import FiveShared.Test

/-! # Uncovered marks (057zzbj, section 3) -/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

variable {V : Type} [DecidableEq V] {x : V → E} {S S' F : Finset V} {c d : Set V} {v : V}

/-- Sets of neighbours: section 3, first two paragraphs. -/
theorem neighbours_of (hx : IsRays x) (hcov : ∀ v ∈ S, v ∉ F → Covered x S v) (hne : ∀ m ∈ F, (nbs x S F m).Nonempty)
    (hdeg : ∀ v ∈ S, v ∉ F → ¬∃ a b, ∀ w ∈ S, Orth x v w → w = a ∨ w = b) : Neighbours x S F := by
  have far : ∀ m ∈ bare x S F, ∀ n ∈ nbs x S F m, ∀ n' ∈ nbs x S F m, n ≠ n' → ¬Orth x n n' ∧ ∀ w ∈ S, w ≠ m → ¬(Orth x w n ∧ Orth x w n') := fun m hm n hn n' hn' ne =>
    ⟨fun o => (mem_bare.1 hm).2 ⟨n, (mem_nbs.1 hn).1.1, n', (mem_nbs.1 hn').1.1, (mem_nbs.1 hn).2, (mem_nbs.1 hn').2, o⟩,
      fun w _ q k => q (normal_unique hx ne k.1 k.2 (mem_nbs.1 hn).2 (mem_nbs.1 hn').2)⟩
  refine ⟨hne, far, fun m _ m' _ q => ?_, fun v hv n low => ?_, fun m hm => ?_⟩
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_inter.1 hb
    exact normal_unique hx q (orth_symm (mem_nbs.1 a1).2) (orth_symm (mem_nbs.1 a2).2) (orth_symm (mem_nbs.1 b1).2) (orth_symm (mem_nbs.1 b2).2)
  · by_contra k
    push Not at k
    obtain ⟨a, b, low⟩ := low
    refine hdeg v hv n ⟨a, b, fun w hw o => low w (mem_core.2 ⟨hw, ?_⟩) o⟩
    by_contra u
    have wF : w ∈ F := by by_contra wF; exact u (hcov w hw wF)
    exact k w (mem_bare.2 ⟨wF, u⟩) (orth_symm o)
  · have pick : ∀ n : nbs x S F m, ∃ t : Finset V, t.card = 3 ∧ t ⊆ core x S ∧ n.1 ∈ t ∧ ∀ w ∈ t, w = n.1 ∨ Orth x w n.1 := by
      rintro ⟨n, hn⟩
      obtain ⟨⟨nS, nF⟩, -⟩ := mem_nbs.1 hn
      obtain ⟨a, ha, b, hb, T⟩ := core_covered n (mem_core.2 ⟨nS, hcov n nS nF⟩)
      refine ⟨{n, a, b}, Finset.card_eq_three.2 ⟨n, a, b, hx.ne_of_orth T.1, hx.ne_of_orth T.2.1, hx.ne_of_orth T.2.2, rfl⟩, ?_, by simp, ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [mem_core.2 ⟨nS, hcov _ nS nF⟩, ha, hb]
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr (orth_symm T.1), Or.inr (orth_symm T.2.1)]
    choose t t1 t2 t3 t4 using pick
    have dj : Set.PairwiseDisjoint (Finset.univ : Finset (nbs x S F m)) t := by
      intro n _ n' _ ne
      refine Finset.disjoint_left.2 fun w hw hw' => ?_
      have ne' : n.1 ≠ n'.1 := fun e => ne (Subtype.ext e)
      obtain ⟨f1, f2⟩ := far m hm n.1 n.2 n'.1 n'.2 ne'
      have wc := mem_core.1 (t2 n hw)
      have wm : w ≠ m := fun e => (mem_bare.1 hm).2 (e ▸ wc.2)
      rcases t4 n w hw with e | o <;> rcases t4 n' w hw' with e' | o'
      · exact ne' (e.symm.trans e')
      · exact f1 (e ▸ o')
      · exact f1 (orth_symm (e' ▸ o))
      · exact f2 w wc.1 wm ⟨o, o'⟩
    have := Finset.card_le_card (Finset.biUnion_subset.2 fun n (_ : n ∈ Finset.univ) => t2 n)
    rw [Finset.card_biUnion dj, Finset.sum_congr rfl fun n _ => t1 n, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at this
    omega

section
variable (I : Inputs) (hx : IsRays x) (hS : S.card ≤ 18) (hF : F ⊆ S)
include I hx hS hF

/-- A set `c` of ones with an uncovered mark switched off. -/
theorem clear_bare {c : Set V} (h : IsColouring x S c) : IsColouring x S (c \ bare x S F) := clear hx (fun _ hv => (mem_bare.1 hv).2) h

/-- With at least two uncovered marks among four all marks can be zero. -/
theorem zero_of {p q : V} (hp : p ∈ S) (hq : q ∈ S) (h : F \ bare x S F ⊆ {p, q}) : ∅ ∈ typ x S F := by
  obtain ⟨c, hc, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) hx (hS.trans (by norm_num)) hp hq
  refine empty_typ (clear_bare I hx hS hF hc) fun v hv k => ?_
  have := h (Finset.mem_sdiff.2 ⟨hv, k.2⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  exacts [k1 k.1, k2 k.1]

theorem zero_of_two (h4 : F.card = 4) (h2 : 2 ≤ (bare x S F).card) : ∅ ∈ typ x S F := by
  have c := Finset.card_sdiff_add_card_eq_card (fun v hv => (mem_bare.1 hv).1 : bare x S F ⊆ F)
  obtain ⟨v, hv⟩ : F.Nonempty := Finset.card_pos.1 (by omega)
  rcases (F \ bare x S F).eq_empty_or_nonempty with e | ⟨p, hp⟩
  · exact zero_of I hx hS hF (hF hv) (hF hv) (by rw [e]; exact Finset.empty_subset _)
  · have hp' := hF (Finset.mem_sdiff.1 hp).1
    rcases ((F \ bare x S F).erase p).eq_empty_or_nonempty with e | ⟨q, hq⟩
    · refine zero_of I hx hS hF hp' hp' fun w hw => ?_
      by_cases k : w = p
      · simp [k]
      · exact absurd (Finset.mem_erase.2 ⟨k, hw⟩) (by rw [e]; exact Finset.notMem_empty w)
    · refine zero_of I hx hS hF hp' (hF (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hq)).1) ?_
      have := Finset.eq_of_subset_of_card_le (s := {p, q}) (t := F \ bare x S F) (by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        exacts [hp, Finset.mem_of_mem_erase hq]) (by rw [Finset.card_pair (Finset.ne_of_mem_erase hq).symm]; omega)
      rw [this]

/-- A mark can be the only one, if all others are uncovered. -/
theorem single_of {p : V} (hp : p ∈ F) (h : ∀ v ∈ F, v ≠ p → v ∈ bare x S F) : {p} ∈ typ x S F := by
  obtain ⟨c, hc, pc⟩ := one (zero20 I.searches) hx (hS.trans (by norm_num)) (hF hp)
  have := clear hx (N := (bare x S F).erase p) (fun v hv => (mem_bare.1 (Finset.mem_of_mem_erase hv)).2) hc
  exact single_typ hp this ⟨pc, by simp⟩ fun v hv n k => k.2 (by simpa using ⟨h v hv n, n⟩)

/-- A side that forbids 0000 permits two singletons. -/
theorem two_singles (h4 : F.card = 4) (h0 : ∅ ∉ typ x S F) : ∃ v ∈ F, ∃ w ∈ F, v ≠ w ∧ {v} ∈ typ x S F ∧ {w} ∈ typ x S F := by
  rcases three_words I hx hS hF h4.le with ⟨W, h1, h2⟩ | ⟨-, h2⟩
  · have pos : ∀ i, 1 ≤ (W i).card := fun i => Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ (h1 i).1))
    have sub : ∀ i, ∀ v ∈ W i, v ∈ F ∧ v ∉ bare x S F := fun i v hv => ⟨(h1 i).1.1 hv, Finset.disjoint_left.1 (h1 i).2 hv⟩
    have uniq : ∀ i j v, v ∈ W i → v ∈ W j → i = j := fun i j v hi hj => (h2 v (sub i v hi).1 (sub i v hi).2).unique hi hj
    have tot : ∑ i, (W i).card ≤ 4 := by
      rw [← Finset.card_biUnion fun i _ j _ n => Finset.disjoint_left.2 fun v hi hj => n (uniq i j v hi hj), ← h4]
      exact Finset.card_le_card (Finset.biUnion_subset.2 fun i _ v hv => (sub i v hv).1)
    rw [Fin.sum_univ_three] at tot
    have mk : ∀ i j, i ≠ j → (W i).card = 1 → (W j).card = 1 → ∃ v ∈ F, ∃ w ∈ F, v ≠ w ∧ {v} ∈ typ x S F ∧ {w} ∈ typ x S F := fun i j n ci cj => by
      obtain ⟨v, ev⟩ := Finset.card_eq_one.1 ci
      obtain ⟨w, ew⟩ := Finset.card_eq_one.1 cj
      have hv : v ∈ W i := by simp [ev]
      have hw : w ∈ W j := by simp [ew]
      exact ⟨v, (sub i v hv).1, w, (sub j w hw).1, fun e => n (uniq i j v hv (e ▸ hw)), ev ▸ (h1 i).1, ew ▸ (h1 j).1⟩
    have := pos 0; have := pos 1; have := pos 2
    by_cases c0 : (W 0).card = 1
    · by_cases c1 : (W 1).card = 1
      · exact mk 0 1 (by decide) c0 c1
      · exact mk 0 2 (by decide) c0 (by omega)
    · exact mk 1 2 (by decide) (by omega) (by omega)
  · obtain ⟨v, hv, w, hw, n⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
    exact ⟨v, hv, w, hw, n, h2 v hv, h2 w hw⟩

end

/-- **Section 3, at least two uncovered marks.** -/
theorem several_of (I : Inputs) (hx : IsRays x) (hS : S.card ≤ 18) (hF : F ⊆ S) (hS' : S'.card ≤ 18) (hF' : F ⊆ S') (h4 : F.card = 4) (dis : ∀ W ∈ typ x S F, W ∉ typ x S' F)
    (h2 : 2 ≤ (bare x S F).card) : Several x S S' F := by
  have zero := zero_of_two I hx hS hF h4 h2
  have noZero := dis _ zero
  have sub : bare x S F ⊆ F := fun v hv => (mem_bare.1 hv).1
  have cs := Finset.card_sdiff_add_card_eq_card sub
  obtain ⟨v, hv, w, hw, vw, tv, tw⟩ := two_singles I hx hS' hF' h4 noZero
  have b3 : (bare x S F).card ≤ 3 := by
    by_contra k
    have e : bare x S F = F := Finset.eq_of_subset_of_card_le sub (by omega)
    exact dis _ (single_of I hx hS hF hv fun u hu _ => e.symm ▸ hu) tv
  refine ⟨zero, noZero, ?_, ⟨v, hv, w, hw, vw, tv, tw⟩, b3, fun e3 => ?_, fun p q pq e => ?_⟩
  · by_contra k
    exact noZero (zero_of_two I hx hS' hF' h4 (by omega))
  · obtain ⟨p, ep⟩ := Finset.card_eq_one.1 (by omega : (F \ bare x S F).card = 1)
    have other : ∀ u ∈ F, u ≠ p → u ∈ bare x S F := fun u hu n => by
      by_contra k
      have := Finset.mem_sdiff.2 ⟨hu, k⟩
      rw [ep, Finset.mem_singleton] at this
      exact n this
    have hp : p ∈ F := (Finset.mem_sdiff.1 (ep.symm ▸ Finset.mem_singleton_self p)).1
    have tp := single_of I hx hS hF hp other
    exact ⟨v, other v hv fun e => dis _ tp (e ▸ tv), w, other w hw fun e => dis _ tp (e ▸ tw), vw, tv, tw⟩
  · have hp := Finset.mem_sdiff.1 (e.symm ▸ Finset.mem_insert_self p {q} : p ∈ F \ bare x S F)
    have hq := Finset.mem_sdiff.1 (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q) : q ∈ F \ bare x S F)
    have other : ∀ u ∈ F, u = p ∨ u = q ∨ u ∈ bare x S F := fun u hu => by
      by_contra k
      push Not at k
      have := Finset.mem_sdiff.2 ⟨hu, k.2.2⟩
      rw [e, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim k.1 k.2.1
    have c2 : (bare x S F).card = 2 := by rw [e, Finset.card_pair pq] at cs; omega
    have h19 : S.card ≤ 19 := hS.trans (by norm_num)
    have only1 : ∀ c, IsColouring x S c → p ∈ c → q ∉ c → {p} ∈ typ x S F := fun c hc k1 k2 => single_typ hp.1 (clear_bare I hx hS hF hc) ⟨k1, hp.2⟩ fun u hu n k => by
      rcases other u hu with rfl | rfl | h; exacts [n rfl, k2 k.1, k.2 h]
    have only2 : ∀ c, IsColouring x S c → q ∈ c → p ∉ c → {q} ∈ typ x S F := fun c hc k1 k2 => single_typ hq.1 (clear_bare I hx hS hF hc) ⟨k1, hq.2⟩ fun u hu n k => by
      rcases other u hu with rfl | rfl | h; exacts [k2 k.1, n rfl, k.2 h]
    obtain ⟨cp, hcp, pcp⟩ := one (zero20 I.searches) hx h19 (hF hp.1)
    obtain ⟨cq, hcq, qcq⟩ := one (zero20 I.searches) hx h19 (hF hq.1)
    have either : {p} ∈ typ x S F ∨ {q} ∈ typ x S F := by
      by_contra k
      push Not at k
      have core16 : (core x S).card ≤ 16 := by
        have : core x S ⊆ S \ bare x S F := fun u hu => Finset.mem_sdiff.2 ⟨(mem_core.1 hu).1, fun h => (mem_bare.1 h).2 (mem_core.1 hu).2⟩
        have h1 := Finset.card_le_card this
        have h2 := Finset.card_sdiff_add_card_eq_card (sub.trans hF)
        omega
      have cov : ∀ {u}, u ∈ F ∧ u ∉ bare x S F → u ∈ core x S := fun {u} h => mem_core.2 ⟨hF h.1, by by_contra n; exact h.2 (mem_bare.2 ⟨h.1, n⟩)⟩
      have := (I.equal x (core x S) p q hx (cov hp) (cov hq) pq (fun c hc => ?_) (by omega)).1
      · omega
      · have hc := of_core hx hc
        exact ⟨fun k1 => by by_contra k2; exact k.1 (only1 c hc k1 k2), fun k1 => by by_contra k2; exact k.2 (only2 c hc k1 k2)⟩
    have out : ∀ u ∈ F, {u} ∈ typ x S' F → {u} ∉ typ x S F := fun u _ h k => dis _ k h
    refine ⟨fun o => ?_, either, ?_, fun tp tq m hm => ?_⟩
    · have tp := only1 cp hcp pcp fun k => BalancedCuts.apart hx hcp pcp k o
      have tq := only2 cq hcq qcq fun k => BalancedCuts.apart hx hcq k qcq o
      obtain ⟨m, hm, m', hm', mm⟩ := Finset.one_lt_card.1 (by omega : 1 < (bare x S F).card)
      have em : bare x S F = {m, m'} := (Finset.eq_of_subset_of_card_le (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption) (by rw [Finset.card_pair mm, c2])).symm
      obtain ⟨d, hd, k1, k2⟩ := two_zero (zero20 I.searches) (zeros20 I.searches) hx (hS'.trans (by norm_num)) (hF' (sub hm)) (hF' (sub hm'))
      have nb : ∀ u ∈ bare x S F, u ∉ d := fun u hu => by
        rw [em, Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
      by_cases pd : p ∈ d
      · refine dis _ tp (single_typ hp.1 hd pd fun u hu n k => ?_)
        rcases other u hu with rfl | rfl | h
        exacts [n rfl, BalancedCuts.apart hx hd pd k o, nb u h k]
      by_cases qd : q ∈ d
      · refine dis _ tq (single_typ hq.1 hd qd fun u hu n k => ?_)
        rcases other u hu with rfl | rfl | h
        exacts [pd k, n rfl, nb u h k]
      refine noZero (empty_typ hd fun u hu k => ?_)
      rcases other u hu with rfl | rfl | h
      exacts [pd k, qd k, nb u h k]
    · rcases other v hv with rfl | rfl | h
      · rcases other w hw with rfl | rfl | h
        · exact absurd rfl vw
        · exact absurd either (fun k => k.elim (out _ hv tv) (out _ hw tw))
        · exact ⟨w, h, tw⟩
      · rcases other w hw with rfl | rfl | h
        · exact absurd either (fun k => k.elim (out _ hw tw) (out _ hv tv))
        · exact absurd rfl vw
        · exact ⟨w, h, tw⟩
      · exact ⟨v, h, tv⟩
    · have hv' : v ∈ bare x S F := by
        rcases other v hv with rfl | rfl | h; exacts [absurd tp (out _ hv tv), absurd tq (out _ hv tv), h]
      have hw' : w ∈ bare x S F := by
        rcases other w hw with rfl | rfl | h; exacts [absurd tp (out _ hw tw), absurd tq (out _ hw tw), h]
      have em : ({v, w} : Finset V) = bare x S F := Finset.eq_of_subset_of_card_le (by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption) (by rw [Finset.card_pair vw, c2])
      rw [← em, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption

/-- **The neighbour set hits** every colouring of the covered graph with all covered marks zero. -/
theorem hits_of (hx : IsRays x) (hF : F ⊆ S) (hcov : ∀ v ∈ S, v ∉ F → Covered x S v) (dis : ∀ W ∈ typ x S F, W ∉ typ x S' F) : Hits x S S' F := fun m hm t c hc h0 => by
  by_contra n
  push Not at n
  obtain ⟨mF, mu⟩ := mem_bare.1 hm
  have mc : m ∉ core x S := fun k => mu (mem_core.1 k).2
  have hc' := of_core hx hc
  have : IsColouring x S (insert m c) := by
    refine put1 hx (hF mF) (v := m) ?_ fun w hw o => ?_
    · have := restrict (Finset.erase_subset m S) hc'
      rwa [show c ∩ (S.erase m : Finset V) = c from Set.inter_eq_left.2 fun w hw => by
        simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
        exact ⟨hc'.subset hw, fun e => mc (e ▸ hc.subset hw)⟩] at this
    · by_cases wF : w ∈ F
      · exact h0 w wF hw
      · exact n w (mem_nbs.2 ⟨⟨hc'.subset hw, wF⟩, o⟩) hw
  exact dis _ (single_typ mF this (Or.inl rfl) fun v hv q k => k.elim q (h0 v hv)) t

end FiveShared
