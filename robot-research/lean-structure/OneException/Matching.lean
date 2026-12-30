import OneException.Statement
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Exposed vertices: matchings in any graph

Own proofs with alternating paths; the decomposition of math-model 041 is not needed.
* `augment`, `exists_max_superset`: every matching can be changed into a maximum one that covers the same vertices and more.
* `odd_cycle`: two joined exposed vertices lie on an odd cycle of exposed vertices.
-/

open Classical
open SharedDegree (Matchable)

namespace OneException
variable {W : Type*} {H : SimpleGraph W}

theorem matchable_empty : Matchable H ∅ := ⟨id, by simp⟩

theorem matchable_add {M : Finset W} (hM : Matchable H M) {a b : W} (ha : a ∉ M) (hb : b ∉ M) (hab : H.Adj a b) :
    Matchable H (insert a (insert b M)) := by
  obtain ⟨m, hm⟩ := hM
  refine ⟨fun z => if z = a then b else if z = b then a else m z, fun z hz => ?_⟩
  by_cases h1 : z = a
  · subst h1; simp [hab, hab.ne']
  by_cases h2 : z = b
  · subst h2; simp [h1, hab.symm]
  have hzM : z ∈ M := by simpa [h1, h2] using hz
  obtain ⟨h3, h4, h5⟩ := hm z hzM
  have h6 : m z ≠ a := fun e => ha (e ▸ h3)
  have h7 : m z ≠ b := fun e => hb (e ▸ h3)
  simp only [h1, h2, h6, h7, ite_false]
  exact ⟨by simp [h3], h4, h5⟩

theorem matchable_sub {M : Finset W} {m : W → W} (hm : ∀ a ∈ M, m a ∈ M ∧ H.Adj a (m a) ∧ m (m a) = a) {a : W} (ha : a ∈ M) :
    Matchable H ((M.erase a).erase (m a)) := by
  refine ⟨m, fun z hz => ?_⟩
  simp only [Finset.mem_erase] at hz ⊢
  obtain ⟨h1, h2, h3⟩ := hz
  obtain ⟨h4, h5, h6⟩ := hm z h3
  exact ⟨⟨fun e => h2 (by rw [← h6, e, (hm a ha).2.2]), fun e => h1 (by rw [← h6, e]), h4⟩, h5, h6⟩

theorem matchable_union {M N : Finset W} (hM : Matchable H M) (hN : Matchable H N) (hd : Disjoint M N) : Matchable H (M ∪ N) := by
  obtain ⟨m, hm⟩ := hM
  obtain ⟨n, hn⟩ := hN
  refine ⟨fun z => if z ∈ M then m z else n z, fun z hz => ?_⟩
  by_cases h1 : z ∈ M
  · obtain ⟨h3, h4, h5⟩ := hm z h1
    simp only [h1, h3, ite_true]
    exact ⟨Finset.mem_union_left _ h3, h4, h5⟩
  · obtain ⟨h3, h4, h5⟩ := hn z ((Finset.mem_union.1 hz).resolve_left h1)
    have : n z ∉ M := fun h => Finset.disjoint_left.1 hd h h3
    simp only [h1, this, ite_false]
    exact ⟨Finset.mem_union_right _ h3, h4, h5⟩

/-- **The alternating path** from a vertex `a` covered by `N` and not by `M`. -/
theorem path : ∀ k, ∀ M N : Finset W, M.card ≤ k → Matchable H M → Matchable H N → ∀ a ∈ N, a ∉ M →
    (∃ d ∈ N, d ∉ M ∧ d ≠ a ∧ Matchable H (insert a (insert d M))) ∨
    ∃ d ∈ M, d ∉ N ∧ Matchable H (insert d (N.erase a)) ∧ ∃ p : H.Walk a d, p.IsPath ∧ Even p.length ∧
      (∀ w ∈ p.support, w = d ∨ w ∈ N) ∧ Matchable H (insert d N \ p.support.toFinset) := by
  intro k
  induction k with
  | zero =>
    intro M N hk hM ⟨n, hn⟩ a ha haM
    obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hk)
    obtain ⟨h1, h2, h3⟩ := hn a ha
    exact Or.inl ⟨n a, h1, by simp, h2.ne', matchable_add hM (by simp) (by simp) h2⟩
  | succ k ih =>
    intro M N hk hM hN a ha haM
    obtain ⟨n, hn⟩ := id hN
    obtain ⟨hb, hab, hba⟩ := hn a ha
    have hN1 := matchable_sub hn ha
    generalize n a = b at *
    by_cases hbM : b ∉ M
    · exact Or.inl ⟨b, hb, hbM, hab.ne', matchable_add hM haM hbM hab⟩
    rw [not_not] at hbM
    obtain ⟨m, hm⟩ := id hM
    obtain ⟨hc, hbc, hcb⟩ := hm b hbM
    have hM1 := matchable_sub hm hbM
    generalize m b = c at *
    have hca : c ≠ a := fun e => haM (e ▸ hc)
    by_cases hcN : c ∉ N
    · refine Or.inr ⟨c, hc, hcN, ?_, .cons hab (.cons hbc .nil), ?_, by simp, ?_, ?_⟩
      · have := matchable_add hN1 (a := b) (b := c) (by simp) (by simp [hcN]) hbc
        convert this using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases z = b <;> by_cases z = c <;> by_cases z = a <;> simp_all [hab.ne, hab.ne']
      · simp [SimpleGraph.Walk.cons_isPath_iff, hab.ne, hbc.ne, hca.symm]
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl | rfl) <;> tauto
      · convert hN1 using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.notMem_empty, or_false]
        by_cases e : z = c
        · subst e; simp [hcN]
        · simp only [e]; tauto
    rw [not_not] at hcN
    have hcard : ((M.erase b).erase c).card ≤ k := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hbc.ne', hc⟩), Finset.card_erase_of_mem hbM]
      have := Finset.card_pos.2 ⟨b, hbM⟩
      omega
    rcases ih _ _ hcard hM1 hN1 c (by simp [hcN, hca, hbc.ne']) (by simp) with ⟨d, hd, hdM, hdc, h1⟩ | ⟨d, hd, hdN, h1, p, h2, h3, h4, h5⟩
    · simp only [Finset.mem_erase] at hd hdM
      have hdM' : d ∉ M := fun h => hdM ⟨hdc, hd.1, h⟩
      refine Or.inl ⟨d, hd.2.2, hdM', hd.2.1, ?_⟩
      have := matchable_add h1 (a := a) (b := b) (by simp [hca.symm, Ne.symm hd.2.1, haM]) (by simp [hbc.ne, Ne.symm hd.1]) hab
      convert this using 1
      ext z; simp only [Finset.mem_insert, Finset.mem_erase]
      by_cases e1 : z = b
      · subst e1; simp [hbM]
      by_cases e2 : z = c
      · subst e2; simp [hc]
      simp [e1, e2]
    · simp only [Finset.mem_erase] at hd hdN
      have hda : d ≠ a := fun e => haM (e ▸ hd.2.2)
      have hdN' : d ∉ N := fun h => hdN ⟨hd.2.1, hda, h⟩
      have bp : b ∉ p.support := fun h => by have := h4 b h; simp [Ne.symm hd.2.1] at this
      have ap : a ∉ p.support := fun h => by have := h4 a h; simp [hda.symm] at this
      refine Or.inr ⟨d, hd.2.2, hdN', ?_, .cons hab (.cons hbc p), ?_, ?_, ?_, ?_⟩
      · have := matchable_add h1 (a := b) (b := c) (by simp [hbc.ne, Ne.symm hd.2.1]) (by simp [Ne.symm hd.1]) hbc
        convert this using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases e1 : z = b
        · subst e1; simp [hb, hab.ne']
        by_cases e2 : z = c
        · subst e2; simp [hcN, hca]
        simp [e1, e2]
      · simp [SimpleGraph.Walk.cons_isPath_iff, h2, bp, ap, hab.ne]
      · simp only [SimpleGraph.Walk.length_cons]; exact (h3.add_one).add_one
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro w (rfl | rfl | h)
        · exact Or.inr ha
        · exact Or.inr hb
        · have := h4 w h; simp only [Finset.mem_erase] at this; tauto
      · convert h5 using 1
        ext z; simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, SimpleGraph.Walk.support_cons,
          List.toFinset_cons, List.mem_toFinset]
        by_cases e : z = d
        · subst e; simp [hda, hd.2.1]
        · simp only [e]; tauto

/-- A matching with fewer vertices than another one can be changed so that it covers more and no less. -/
theorem augment : ∀ k, ∀ M N : Finset W, (N \ M).card ≤ k → Matchable H M → Matchable H N → M.card < N.card →
    ∃ M', M ⊆ M' ∧ M.card < M'.card ∧ M' ⊆ M ∪ N ∧ Matchable H M' := by
  intro k
  induction k with
  | zero =>
    intro M N hk _ _ hlt
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hk)))
    omega
  | succ k ih =>
    intro M N hk hM hN hlt
    obtain ⟨a, ha, haM⟩ : ∃ a ∈ N, a ∉ M := by
      by_contra! hcon
      have := Finset.card_le_card (fun a ha => hcon a ha : N ⊆ M)
      omega
    rcases path _ M N le_rfl hM hN a ha haM with ⟨d, hd, hdM, hda, h1⟩ | ⟨d, hd, hdN, h1, -⟩
    · refine ⟨_, fun z hz => by simp [hz], ?_, ?_, h1⟩
      · rw [Finset.card_insert_of_notMem (by simp [hda.symm, haM]), Finset.card_insert_of_notMem hdM]; omega
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_union] at hz ⊢
        rcases hz with rfl | rfl | hz <;> tauto
    · have hc : (insert d (N.erase a)).card = N.card := by
        rw [Finset.card_insert_of_notMem (by simp [hdN]), Finset.card_erase_add_one ha]
      obtain ⟨M', h2, h3, h4, h5⟩ := ih M (insert d (N.erase a)) (by
        have : insert d (N.erase a) \ M ⊆ (N \ M).erase a := fun z hz => by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hz ⊢
          rcases hz with ⟨rfl | hz, h⟩
          · exact absurd hd h
          · exact ⟨hz.1, hz.2, h⟩
        have h6 := Finset.card_le_card this
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨ha, haM⟩)] at h6
        omega) hM h1 (by omega)
      refine ⟨M', h2, h3, fun z hz => ?_, h5⟩
      have := h4 hz
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at this ⊢
      rcases this with h | rfl | h <;> tauto

/-- Every matching can be changed into a maximum matching that still covers all vertices covered before. -/
theorem exists_max_superset {U M : Finset W} (hU : M ⊆ U) (hM : Matchable H M) : ∃ M', M ⊆ M' ∧ IsMax H U M' := by
  obtain ⟨M', h1, h2⟩ := (U.powerset.filter fun N => M ⊆ N ∧ Matchable H N).exists_max_image Finset.card
    ⟨M, by simp [hU, hM]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1 h2
  refine ⟨M', h1.2.1, h1.1, h1.2.2, fun N hN hNm => ?_⟩
  by_contra hlt
  obtain ⟨M'', h3, h4, h5, h6⟩ := augment _ M' N le_rfl h1.2.2 hNm (not_le.1 hlt)
  have := h2 M'' ⟨h5.trans (Finset.union_subset h1.1 hN), h1.2.1.trans h3, h6⟩
  omega

theorem exists_max (H : SimpleGraph W) (U : Finset W) : ∃ M, IsMax H U M :=
  let ⟨M, _, h⟩ := exists_max_superset (H := H) (Finset.empty_subset U) matchable_empty; ⟨M, h⟩

theorem mem_of_not_exposed {U M : Finset W} {a : W} (ha : a ∈ U) (h : ¬Exposed H U a) (hM : IsMax H U M) : a ∈ M := by
  by_contra h1; exact h ⟨ha, M, hM, h1⟩

/-- The vertices of a path of odd length have a perfect matching. -/
theorem matchable_path : ∀ k, ∀ {a b : W} (p : H.Walk a b), p.length ≤ k → p.IsPath → Odd p.length → Matchable H p.support.toFinset := by
  intro k
  induction k with
  | zero => intro a b p hk _ ho; have := ho.pos; omega
  | succ k ih =>
    intro a b p hk hp ho
    cases p with
    | nil => simp at ho
    | @cons _ c _ hac q =>
      cases q with
      | nil =>
        have := matchable_add (matchable_empty (H := H)) (by simp) (by simp) hac
        simpa using this
      | @cons _ d _ hcd q =>
        simp only [SimpleGraph.Walk.length_cons] at hk ho
        simp only [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
        have := matchable_add (ih q (by omega) hp.1.1 (by
          rcases ho with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)) (a := a) (b := c) (by simpa using hp.2.2) (by simpa using hp.1.2) hac
        simpa using this

/-- An odd cycle without any one of its vertices has a perfect matching. -/
theorem matchable_cycle {a : W} (p : H.Walk a a) (hp : p.IsCycle) (ho : Odd p.length) {b : W} (hb : b ∈ p.support) :
    Matchable H (p.support.toFinset.erase b) := by
  have hc := hp.rotate hb
  have hl : (p.rotate b hb).length = p.length := SimpleGraph.Walk.length_rotate ..
  have hs : ∀ z, z ∈ (p.rotate b hb).support ↔ z ∈ p.support := fun z => SimpleGraph.Walk.mem_support_rotate_iff ..
  have h3 := hc.three_le_length
  generalize p.rotate b hb = r at hc hl hs h3
  cases r with
  | nil => simp at h3
  | cons hab q =>
    have hq := ((SimpleGraph.Walk.cons_isCycle_iff _ _).1 hc).1
    have hq' := hq.reverse
    have e1 : ∀ z, z ∈ q.reverse.support ↔ z ∈ q.support := by simp
    have e2 : q.reverse.length = q.length := by simp
    generalize q.reverse = r at hq' e1 e2
    simp only [SimpleGraph.Walk.length_cons] at hl h3
    cases r with
    | nil => simp at e2; omega
    | cons hbc r =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq'
      simp only [SimpleGraph.Walk.length_cons] at e2
      have := matchable_path _ r le_rfl hq'.1 (by
        obtain ⟨s, hs⟩ := ho; exact ⟨s - 1, by omega⟩)
      convert this using 1
      ext z
      rw [Finset.mem_erase, List.mem_toFinset, List.mem_toFinset, ← hs, SimpleGraph.Walk.support_cons, List.mem_cons, ← e1,
        SimpleGraph.Walk.support_cons, List.mem_cons]
      constructor
      · tauto
      · intro h; exact ⟨fun e => hq'.2 (e ▸ h), Or.inr (Or.inr h)⟩

/-- **Two joined exposed vertices lie on an odd cycle of exposed vertices.** -/
theorem odd_cycle {U : Finset W} {u v : W} (hu : Exposed H U u) (hv : Exposed H U v) (huv : H.Adj u v) :
    ∃ (a : W) (p : H.Walk a a), p.IsCycle ∧ Odd p.length ∧ ∀ b ∈ p.support, Exposed H U b := by
  obtain ⟨huU, M, hM, huM⟩ := hu
  obtain ⟨hvU, N, hN, hvN⟩ := hv
  -- no maximum matching misses both
  have both : ∀ L ⊆ U, L.card = N.card → Matchable H L → u ∉ L → v ∉ L → False := fun L hL hc hm h1 h2 => by
    have := hN.2.2 _ (Finset.insert_subset huU (Finset.insert_subset hvU hL)) (matchable_add hm h1 h2 huv)
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, h1]), Finset.card_insert_of_notMem h2] at this
    omega
  have huN : u ∈ N := by by_contra h; exact both N hN.1 rfl hN.2.1 h hvN
  rcases path _ M N le_rfl hM.2.1 hN.2.1 u huN huM with ⟨d, hd, hdM, hdu, h1⟩ | ⟨d, hd, hdN, h1, p, h2, h3, h4, h5⟩
  · have := hM.2.2 _ (Finset.insert_subset huU (Finset.insert_subset (hN.1 hd) hM.1)) h1
    rw [Finset.card_insert_of_notMem (by simp [hdu.symm, huM]), Finset.card_insert_of_notMem hdM] at this
    omega
  have hdu : d ≠ u := fun e => huM (e ▸ hd)
  have hdv : d = v := by
    by_contra hne
    refine both _ (Finset.insert_subset (hM.1 hd) ((Finset.erase_subset _ _).trans hN.1)) ?_ h1 (by simp [hdu.symm])
      (by simp [Ne.symm hne, hvN])
    rw [Finset.card_insert_of_notMem (by simp [hdN]), Finset.card_erase_add_one huN]
  subst hdv
  have edge : s(d, u) ∉ p.edges := fun he => by
    cases p with
    | nil => simp at he
    | @cons _ b _ hab q =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at h2
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have hb : d = b := by
          rw [Sym2.eq_iff] at he
          rcases he with ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hdu
          · exact h
        subst hb
        rw [SimpleGraph.Walk.isPath_iff_nil] at h2
        rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_eq_zero_iff.2 h2.1] at h3
        simp at h3
      · exact h2.2 (q.snd_mem_support_of_mem_edges he)
  have hc : (SimpleGraph.Walk.cons huv.symm p).IsCycle := (SimpleGraph.Walk.cons_isCycle_iff _ _).2 ⟨h2, edge⟩
  have ho : Odd (SimpleGraph.Walk.cons huv.symm p).length := by rw [SimpleGraph.Walk.length_cons]; exact h3.add_one
  refine ⟨_, _, hc, ho, fun b hb => ?_⟩
  have hbp : b ∈ p.support := by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact p.end_mem_support
    · exact hb
  have hsupp : (SimpleGraph.Walk.cons huv.symm p).support.toFinset = p.support.toFinset := by
    ext z; rw [SimpleGraph.Walk.support_cons]; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
    exact ⟨by rintro (rfl | h); exacts [p.end_mem_support, h], Or.inr⟩
  have h6 := matchable_cycle _ hc ho hb
  rw [hsupp] at h6
  have h7 := matchable_union h5 h6 (Finset.disjoint_left.2 fun z hz hz' =>
    (Finset.mem_sdiff.1 hz).2 (Finset.mem_of_mem_erase hz'))
  have hbN : b ∈ insert d N := Finset.mem_insert.2 (h4 b hbp)
  have e : insert d N \ p.support.toFinset ∪ p.support.toFinset.erase b = (insert d N).erase b := by
    ext z
    have := fun h => Finset.mem_insert.2 (h4 z h)
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
    by_cases hz : z ∈ p.support
    · have := this hz; tauto
    · have : z ≠ b := fun e => hz (e ▸ hbp)
      tauto
  rw [e] at h7
  have hs := Finset.insert_subset hvU hN.1
  refine ⟨hs hbN, _, ⟨(Finset.erase_subset _ _).trans hs, h7, fun L hL hm => ?_⟩, by simp⟩
  rw [Finset.card_erase_of_mem hbN, Finset.card_insert_of_notMem hvN, Nat.add_sub_cancel]
  exact hN.2.2 L hL hm

end OneException
