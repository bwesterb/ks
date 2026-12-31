import TwoHoles.Graph

/-! # Graphs without a pentagon: the selection (1) and the identity (2) of 052e -/

open Classical TriangleRules OddHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma mem_second {v u : V} : u ∈ second G v ↔ u ≠ v ∧ ¬G.Adj v u ∧ ∃ p, G.Adj v p ∧ G.Adj p u := by simp [second]
lemma mem_mates {v u : V} : u ∈ mates G v ↔ G.Adj v u ∧ (cn G v u).Nonempty := by simp [mates]
lemma mem_extra {v u : V} : u ∈ extra G v ↔ G.Adj v u ∧ cn G v u = ∅ := by simp [extra]

/-- Two joined members of the second sphere have a common neighbour next to `v`. -/
lemma parent (nr : ∀ c, ¬Ring G c) {v u w : V} (hu : u ∈ second G v) (hw : w ∈ second G v) (uw : G.Adj u w) :
    ∃ p, G.Adj v p ∧ G.Adj p u ∧ G.Adj p w := by
  obtain ⟨u1, u2, p, vp, pu⟩ := mem_second.1 hu
  obtain ⟨w1, w2, q, vq, qw⟩ := mem_second.1 hw
  by_cases e : p = q
  · exact ⟨p, vp, pu, e ▸ qw⟩
  · exfalso
    have pw : p ≠ w := fun e => w2 (e ▸ vp)
    have uq : u ≠ q := fun e => u2 (e ▸ vq)
    refine nr ![v, p, u, w, q] ⟨?_, fun l => ?_⟩
    · rw [← List.nodup_ofFn]
      simp only [List.ofFn_succ, List.ofFn_zero]
      simp [vp.ne, vq.ne, u1.symm, w1.symm, pu.ne, uw.ne, pw, uq, qw.ne', e]
    · fin_cases l
      exacts [vp, pu, uw, qw.symm, vq.symm]

/-- The second sphere induces a matching and isolated vertices. -/
lemma matching (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) {v u w w' : V} (hu : u ∈ second G v) (hw : w ∈ second G v) (hw' : w' ∈ second G v)
    (uw : G.Adj u w) (uw' : G.Adj u w') : w = w' := by
  obtain ⟨p, vp, pu, pw⟩ := parent nr hu hw uw
  obtain ⟨p', vp', pu', pw'⟩ := parent nr hu hw' uw'
  obtain rfl := h4 v u (mem_second.1 hu).1.symm p p' vp pu.symm vp' pu'.symm
  exact h4 p u pu.ne w w' pw uw pw' uw'

/-- A base without `v` and its neighbours meets the second sphere at most once. -/
lemma second_once (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) {v : V} {t : Finset V} (ht : t ∈ bases G) (hn : ∀ u ∈ t, ¬G.Adj v u) :
    (t.filter fun u => u ∈ second G v).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu w hw
  by_contra e
  rw [Finset.mem_filter] at hu hw
  obtain ⟨p, vp, pu, pw⟩ := parent nr hu.2 hw.2 (adj_of ht hu.1 hw.1 e)
  exact hn p (mem_of_two h4 ht hu.1 hw.1 e pu pw) vp

/-- **(1) of 052e**: `U(v) + J(v) ≥ 1` at every vertex of an uncolourable graph without four-cycle and without pentagon. -/
theorem one (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (unc : GraphUncolourable G (bases G)) (v : V) : 1 ≤ far G v + spoil G v := by
  by_contra hn
  have h0 : far G v = 0 := by omega
  have hJ : ¬∃ u ∈ second G v, ∃ w ∈ second G v, G.Adj u w ∧ 2 ≤ r G u ∧ 2 ≤ r G w := fun h => by
    have : spoil G v = 1 := by unfold spoil; rw [if_pos h]
    omega
  -- shared vertices first
  let key : V → ℕ := fun u => (if 2 ≤ r G u then 0 else Fintype.card V) + (Fintype.equivFin V u).val
  have kinj : ∀ u w, key u = key w → u = w := by
    intro u w e
    have hu := (Fintype.equivFin V u).2; have hw := (Fintype.equivFin V w).2
    simp only [key] at e
    refine (Fintype.equivFin V).injective (Fin.ext ?_)
    split_ifs at e <;> omega
  have kpref : ∀ u w, 2 ≤ r G u → ¬2 ≤ r G w → key u < key w := by
    intro u w h1 h2
    have hu := (Fintype.equivFin V u).2
    simp only [key]; rw [if_pos h1, if_neg h2]; omega
  obtain ⟨t, ht, hmiss⟩ := unc ({v} ∪ {u | u ∈ second G v ∧ ∀ w ∈ second G v, G.Adj u w → key u < key w}) (by
    rintro u (rfl | ⟨hu, hu'⟩) w (rfl | ⟨hw, hw'⟩) a
    · exact G.loopless.irrefl _ a
    · exact (mem_second.1 hw).2.1 a
    · exact (mem_second.1 hu).2.1 a.symm
    · exact absurd (hu' w hw a) (not_lt.2 (hw' u hu a.symm).le))
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, not_or] at hmiss
  -- of a matched pair one is taken
  have pair : ∀ u ∈ second G v, ∀ w ∈ second G v, G.Adj u w → key u < key w → ∀ w' ∈ second G v, G.Adj u w' → key u < key w' :=
    fun u hu w hw a h w' hw' a' => matching h4 nr hu hw hw' a a' ▸ h
  by_cases h1 : ∃ p ∈ t, G.Adj v p
  · obtain ⟨p, hp, vp⟩ := h1
    have hc : ((t.erase p)).card = 2 := by rw [Finset.card_erase_of_mem hp, (mem_bases.1 ht).card_eq]
    obtain ⟨u, w, uw, e⟩ := Finset.card_eq_two.1 hc
    have hu := Finset.mem_erase.1 (show u ∈ t.erase p by rw [e]; simp)
    have hw := Finset.mem_erase.1 (show w ∈ t.erase p by rw [e]; simp)
    have sec : ∀ y ∈ t, y ≠ p → y ∈ second G v := fun y hy yp =>
      mem_second.2 ⟨(hmiss y hy).1, fun a => (hmiss v (mem_of_two h4 ht hp hy yp.symm vp a)).1 rfl, p, vp, adj_of ht hp hy yp.symm⟩
    have a := adj_of ht hu.2 hw.2 uw
    have su := sec u hu.2 hu.1
    have sw := sec w hw.2 hw.1
    rcases lt_trichotomy (key u) (key w) with h | h | h
    · exact (hmiss u hu.2).2 ⟨su, pair u su w sw a h⟩
    · exact uw (kinj _ _ h)
    · exact (hmiss w hw.2).2 ⟨sw, pair w sw u su a.symm h⟩
  · push Not at h1
    have : ∃ u ∈ t, u ∈ second G v := by
      by_contra hs
      push Not at hs
      have : t ∈ {t ∈ bases G | ∀ u ∈ t, u ≠ v ∧ ¬G.Adj v u ∧ ∀ p, G.Adj v p → ¬G.Adj p u} := by
        refine Finset.mem_filter.2 ⟨ht, fun u hu => ⟨(hmiss u hu).1, h1 u hu, fun p vp pu => hs u hu (mem_second.2 ⟨(hmiss u hu).1, h1 u hu, p, vp, pu⟩)⟩⟩
      exact absurd h0 (Finset.card_pos.2 ⟨t, this⟩).ne'
    obtain ⟨u, hu, su⟩ := this
    refine (hmiss u hu).2 ⟨su, fun w sw a => ?_⟩
    -- `u` lies in this base and in a touched one
    obtain ⟨p, vp, pu, pw⟩ := parent nr su sw a
    have hb := base_of pu pw a
    have hne : t ≠ {p, u, w} := fun e => h1 p (e ▸ by simp) vp
    have r2 : 2 ≤ r G u := by
      have : ({t, {p, u, w}} : Finset (Finset V)) ⊆ {t ∈ bases G | u ∈ t} := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact Finset.mem_filter.2 ⟨ht, hu⟩
        · exact Finset.mem_filter.2 ⟨hb, by simp⟩
      have := Finset.card_le_card this
      rwa [Finset.card_pair hne] at this
    exact kpref u w r2 fun rw' => hJ ⟨u, su, w, sw, a, r2, rw'⟩

/-! ### Sums over mates and extra neighbours -/

lemma nbr_split {M : Type*} [AddCommMonoid M] (v : V) (g : V → M) :
    ∑ u with G.Adj v u, g u = ∑ u ∈ mates G v, g u + ∑ u ∈ extra G v, g u := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter fun u => G.Adj v u) (fun u => (cn G v u).Nonempty), Finset.filter_filter, Finset.filter_filter]
  unfold mates extra; congr 2
  ext u; simp [Finset.not_nonempty_iff_eq_empty]

lemma mates_card (h4 : NoFourCycle G) (v : V) : (mates G v).card = 2 * r G v := by
  rw [← sum_cn h4, nbr_split, Finset.sum_eq_zero (s := extra G v) fun u hu => by rw [cn_comm, (mem_extra.1 hu).2, Finset.card_empty], add_zero, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨a, h⟩ := mem_mates.1 hu
  rw [cn_comm]
  exact le_antisymm (Finset.card_pos.2 h) (cn_le h4 a.ne)

lemma mates_symm {u v : V} : u ∈ mates G v ↔ v ∈ mates G u := by rw [mem_mates, mem_mates, cn_comm, G.adj_comm]
lemma extra_symm {u v : V} : u ∈ extra G v ↔ v ∈ extra G u := by rw [mem_extra, mem_extra, cn_comm, G.adj_comm]

lemma swap_mates {M : Type*} [AddCommMonoid M] (f : V → V → M) : ∑ v, ∑ u ∈ mates G v, f v u = ∑ v, ∑ u ∈ mates G v, f u v :=
  Finset.sum_comm' fun v u => by simpa using mates_symm
lemma swap_extra {M : Type*} [AddCommMonoid M] (f : V → V → M) : ∑ v, ∑ u ∈ extra G v, f v u = ∑ v, ∑ u ∈ extra G v, f u v :=
  Finset.sum_comm' fun v u => by simpa using extra_symm

lemma sum_r : ∑ v, r G v = 3 * (bases G).card := by
  have : ∑ v, r G v = ∑ t ∈ bases G, t.card := by
    simp only [r, mult, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by simp
  rw [this, Finset.sum_const_nat fun t ht => (mem_bases.1 ht).card_eq, mul_comm]

/-- `k(v) + 2 r(v)` as a sum over mates and extra neighbours. -/
lemma k_split (h4 : NoFourCycle G) (v : V) : ∑ u ∈ mates G v, r G u + ∑ u ∈ extra G v, r G u = k G v + 2 * r G v := by
  rw [← nbr_split, k_eq h4]

/-- **(2) of 052e** (without subtraction): `U(v) + 3 r + ∑_{p ∼ v} k(p) + ∑_{p extra} r(p) = T + d r`, with `d = 2 r + e`. -/
theorem second_identity (h4 : NoFourCycle G) (nr : ∀ c, ¬Ring G c) (v : V) :
    far G v + 3 * r G v + (∑ p ∈ mates G v, k G p + ∑ p ∈ extra G v, k G p) + ∑ p ∈ extra G v, r G p = (bases G).card + (2 * r G v + ex G v) * r G v := by
  -- first count
  have c1 : ∑ u ∈ second G v, r G u + r G v + far G v = (bases G).card + k G v := by
    have e1 : ∑ u ∈ second G v, r G u = ∑ t ∈ bases G, (t.filter fun u => u ∈ second G v).card := by
      simp only [r, mult, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp [and_comm]
    have e2 : r G v = ∑ t ∈ bases G, if v ∈ t then 1 else 0 := by unfold r mult; rw [Finset.card_filter]
    have e3 : far G v = ∑ t ∈ bases G, if ∀ u ∈ t, u ≠ v ∧ ¬G.Adj v u ∧ ∀ p, G.Adj v p → ¬G.Adj p u then 1 else 0 := by unfold far; rw [Finset.card_filter]
    have e4 : k G v = ∑ t ∈ bases G, if v ∉ t ∧ ∃ u ∈ t, G.Adj v u then 1 else 0 := by unfold k; rw [Finset.card_filter]
    rw [e1, e2, e3, e4, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hv : v ∈ t
    · have h0 : (t.filter fun u => u ∈ second G v) = ∅ := Finset.filter_eq_empty_iff.2 fun u hu hs =>
        (mem_second.1 hs).2.1 (adj_of ht hv hu (mem_second.1 hs).1.symm)
      rw [h0, if_pos hv, if_neg (fun h => (h v hv).1 rfl), if_neg (fun h => h.1 hv)]; rfl
    · by_cases hn : ∃ p ∈ t, G.Adj v p
      · obtain ⟨p, hp, vp⟩ := hn
        have h0 : (t.filter fun u => u ∈ second G v) = t.erase p := by
          ext u; rw [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hu, hs⟩; exact ⟨fun e => (mem_second.1 hs).2.1 (e ▸ vp), hu⟩
          · rintro ⟨up, hu⟩
            exact ⟨hu, mem_second.2 ⟨fun e => hv (e ▸ hu), fun a => hv (mem_of_two h4 ht hp hu up.symm vp a), p, vp, adj_of ht hp hu up.symm⟩⟩
        rw [h0, if_neg hv, if_neg (fun h => (h p hp).2.1 vp), if_pos ⟨hv, p, hp, vp⟩, Finset.card_erase_of_mem hp, (mem_bases.1 ht).card_eq]
      · have h1 := second_once h4 nr ht (v := v) (by push Not at hn; exact hn)
        have hk : ¬(v ∉ t ∧ ∃ u ∈ t, G.Adj v u) := fun h => hn h.2
        rw [if_neg hv, if_neg hk]
        push Not at hn
        rcases Nat.eq_zero_or_pos (t.filter fun u => u ∈ second G v).card with h2 | h2
        · rw [h2, if_pos]
          intro u hu
          refine ⟨fun e => hv (e ▸ hu), hn u hu, fun p vp pu => ?_⟩
          exact Finset.notMem_empty u ((Finset.card_eq_zero.1 h2) ▸ Finset.mem_filter.2 ⟨hu, mem_second.2 ⟨fun e => hv (e ▸ hu), hn u hu, p, vp, pu⟩⟩)
        · obtain ⟨u, hu⟩ := Finset.card_pos.1 h2
          rw [Finset.mem_filter] at hu
          rw [if_neg]
          · omega
          · intro h
            obtain ⟨-, -, p, vp, pu⟩ := mem_second.1 hu.2
            exact (h u hu.1).2.2 p vp pu
  -- second count: paths of length two
  have c2 : ∑ p with G.Adj v p, (k G p + 2 * r G p) = (∑ p with G.Adj v p, r G v) + ∑ u ∈ mates G v, r G u + ∑ u ∈ second G v, r G u := by
    have e1 : ∀ p ∈ Finset.univ.filter (fun p => G.Adj v p), k G p + 2 * r G p =
        r G v + ∑ u with G.Adj v u, (if G.Adj p u then r G u else 0) + ∑ u ∈ second G v, if G.Adj p u then r G u else 0 := by
      intro p hp
      have vp : G.Adj v p := by simpa using hp
      rw [← k_eq h4, ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
      have : (Finset.univ.filter fun u => G.Adj p u) = insert v ((Finset.univ.filter fun u => G.Adj v u ∧ G.Adj p u) ∪ (second G v).filter fun u => G.Adj p u) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union, mem_second]
        constructor
        · intro a
          by_cases e : u = v
          · exact .inl e
          · by_cases b : G.Adj v u
            · exact .inr (.inl ⟨b, a⟩)
            · exact .inr (.inr ⟨⟨e, b, p, vp, a⟩, a⟩)
        · rintro (rfl | h | h)
          exacts [vp.symm, h.2, h.2]
      rw [this, Finset.sum_insert, Finset.sum_union, add_assoc]
      · rw [Finset.disjoint_left]
        intro u hu hu'
        exact (mem_second.1 (Finset.mem_filter.1 hu').1).2.1 (Finset.mem_filter.1 hu).2.1
      · simp [mem_second]
    rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm, nbr_split, Finset.sum_eq_zero (s := extra G v), add_zero]
      · refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨a, w, hw⟩ := mem_mates.1 hu
        rw [mem_cn] at hw
        rw [Finset.sum_eq_single w]
        · rw [if_pos hw.2]
        · intro p hp hne
          rw [if_neg]
          intro pu
          exact hne (h4 v u a.ne p w (by simpa using hp) pu.symm hw.1.symm hw.2.symm)
        · intro h; exact absurd (by simpa using hw.1.symm) h
      · intro u hu
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [if_neg]
        intro pu
        have : p ∈ cn G v u := mem_cn.2 ⟨by simpa using (Finset.mem_filter.1 hp).2.symm, pu⟩
        rw [(mem_extra.1 hu).2] at this; simp at this
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u hu => ?_
      obtain ⟨u1, u2, p, vp, pu⟩ := mem_second.1 hu
      rw [Finset.sum_eq_single p]
      · rw [if_pos pu]
      · intro q hq hne
        rw [if_neg]
        intro qu
        exact hne (h4 v u u1.symm q p (by simpa using hq) qu.symm vp pu.symm)
      · intro h; exact absurd (by simpa using vp) h
  have c3 := k_split h4 v
  have c4 := mates_card h4 v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, nbr_split v (fun _ => r G v), nbr_split v (k G), nbr_split v (r G), Finset.sum_const, Finset.sum_const, c4] at c2
  simp only [smul_eq_mul] at c2
  unfold ex
  have e : (2 * r G v + (extra G v).card) * r G v = 2 * r G v * r G v + (extra G v).card * r G v := by ring
  rw [e]
  omega

end TwoHoles
