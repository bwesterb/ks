import ThirteenHoles.Statement

/-! # 052f, section 3: contacts of a pentagon with the bases disjoint from it, the inequality (5) -/

open Classical TriangleRules OddHoles TwoHoles

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ThirteenHoles
variable {V : Type} [Fintype V] {G : SimpleGraph V} {c : Fin 5 → V}

/-! ### The classes M and Q -/

/-- The shared members of `Fᵢ` in a common base with `c i` (class M). -/
noncomputable def con (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ sha G c i | (cn G u (c i)).Nonempty}

/-- The shared members of `Fᵢ` in no common base with `c i` (class Q). -/
noncomputable def ext (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset V := {u ∈ sha G c i | cn G u (c i) = ∅}

lemma con_ext (i : Fin 5) : (con G c i).card + (ext G c i).card = (sha G c i).card := by
  rw [con, ext, ← Finset.card_filter_add_card_filter_not (s := sha G c i) (fun u => (cn G u (c i)).Nonempty)]
  congr 3; ext u; exact Finset.not_nonempty_iff_eq_empty.symm

/-- The bases that meet the ring in `c i` only. -/
noncomputable def alone (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Finset (Finset V) := {t ∈ bases G | c i ∈ t ∧ c (i + 1) ∉ t ∧ c (i + 4) ∉ t}

lemma prs_alone (i : Fin 5) : prs G c i ⊆ alone G c i := by
  intro t ht
  simp only [prs, alone, Finset.mem_filter] at ht ⊢
  have no : ∀ j, c j ∉ only G c i := fun j hj => (mem_near.1 (Finset.mem_filter.1 hj).1).1 j rfl
  refine ⟨ht.1, ht.2.1, fun h => ?_, fun h => ?_⟩
  · by_cases e : c (i + 1) = c i
    · exact no i (by
        obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (s := t) (by rw [(mem_bases.1 ht.1).card_eq]; norm_num) (c i)
        have := ht.2.2 u hu huv
        exact absurd ((mem_near.1 (Finset.mem_filter.1 this).1).2.1) (by
          have h3 := (Finset.mem_filter.1 this).2 (i + 1) (ix_ne i).1.symm
          rwa [e] at h3))
    · exact no _ (ht.2.2 _ h e)
  · by_cases e : c (i + 4) = c i
    · obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (s := t) (by rw [(mem_bases.1 ht.1).card_eq]; norm_num) (c i)
      have := ht.2.2 u hu huv
      have h3 := (Finset.mem_filter.1 this).2 (i + 4) (ix_ne i).2.2.2.1.symm
      rw [e] at h3
      exact h3 (mem_near.1 (Finset.mem_filter.1 this).1).2.1
    · exact no _ (ht.2.2 _ h e)

/-- **(4)**: `M` at `xᵢ` is at most `hᵢ + uᵢ`. -/
lemma con_le (i : Fin 5) : (con G c i).card ≤ (alone G c i).card + (prs G c i).card := by
  have sub : con G c i ⊆ (alone G c i).biUnion fun t => {u ∈ t | u ∈ only G c i} := by
    intro u hu
    have hu1 := Finset.mem_filter.1 hu
    have hu2 := (Finset.mem_filter.1 hu1.1).1
    have hu3 := Finset.mem_filter.1 hu2
    obtain ⟨w, hw⟩ := hu1.2
    rw [mem_cn] at hw
    have hb := base_of (mem_near.1 hu3.1).2.1 hw.1.symm hw.2.symm
    have no : ∀ j ≠ i, c j ∉ ({u, c i, w} : Finset V) := fun j hj hm =>
      hu3.2 j hj (adj_of hb (by simp) hm ((mem_near.1 hu3.1).1 j).symm)
    refine Finset.mem_biUnion.2 ⟨{u, c i, w}, ?_, Finset.mem_filter.2 ⟨by simp, hu2⟩⟩
    rw [alone, Finset.mem_filter]
    exact ⟨hb, by simp, no _ (ix_ne i).1.symm, no _ (ix_ne i).2.2.2.1.symm⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  have pc : (prs G c i).card = ∑ t ∈ alone G c i, if t ∈ prs G c i then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext t; rw [Finset.mem_filter]; exact ⟨fun h => ⟨prs_alone i h, h⟩, fun h => h.2⟩
  rw [pc, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht := Finset.mem_filter.1 ht
  have ni : c i ∉ only G c i := fun h => (mem_near.1 (Finset.mem_filter.1 h).1).1 i rfl
  have s1 : {u ∈ t | u ∈ only G c i} ⊆ t.erase (c i) := fun u hu => by
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.2 ⟨fun e => ni (e ▸ hu.2), hu.1⟩
  have s2 : (t.erase (c i)).card = 2 := by rw [Finset.card_erase_of_mem ht.2.1, (mem_bases.1 ht.1).card_eq]
  have s3 := Finset.card_le_card s1
  split_ifs with hp
  · omega
  · by_contra hn
    have := Finset.eq_of_subset_of_card_le s1 (by omega)
    refine hp (Finset.mem_filter.2 ⟨ht.1, ht.2.1, fun u hu hui => ?_⟩)
    have hu' : u ∈ t.erase (c i) := Finset.mem_erase.2 ⟨hui, hu⟩
    rw [← this] at hu'
    exact (Finset.mem_filter.1 hu').2

/-! ### Members of one free base -/

/-- Two rays of a base disjoint from the ring, joined to `c i` and to `c j`: these two are neither equal nor consecutive. -/
lemma apart (h4 : NoFourCycle G) (hc : Ring G c) {t : Finset V} (ht : t ∈ free G c) {u v : V} (ut : u ∈ t) (vt : v ∈ t) (huv : u ≠ v) {i j : Fin 5}
    (au : G.Adj u (c i)) (av : G.Adj v (c j)) : j = i + 2 ∨ j = i + 3 := by
  rw [free, Finset.mem_filter] at ht
  have uv := adj_of ht.1 ut vt huv
  have nt : ∀ w ∈ t, ∀ l, c l ≠ w := fun w hw l e => ht.2 l (e ▸ hw)
  have next : ∀ (i : Fin 5) (u v : V), (∀ l, c l ≠ u) → (∀ l, c l ≠ v) → G.Adj u v → G.Adj u (c i) → G.Adj v (c (i + 1)) → False := fun i u v nu nv uv au av =>
    nu (i + 1) (h4 (c i) v (nv i) _ _ (hc.adj i) av au.symm uv.symm)
  rcases ix_cases i j with rfl | rfl | rfl | rfl | rfl
  · exact absurd (mem_of_two h4 ht.1 ut vt huv au.symm av.symm) (ht.2 _)
  · exact (next i u v (nt u ut) (nt v vt) uv au av).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (next (i + 4) v u (nt v vt) (nt u ut) uv.symm av (by rw [(TwoHoles.ix i).2.2.2.2.2.2.2.2.2.2.2.2.1]; exact au)).elim

lemma three_apart : ∀ i j l : Fin 5, (j = i + 2 ∨ j = i + 3) → (l = i + 2 ∨ l = i + 3) → (l = j + 2 ∨ l = j + 3) → False := by decide

/-- A base disjoint from the ring contains at most two rays that are joined to it. -/
lemma two_touch (h4 : NoFourCycle G) (hc : Ring G c) {t : Finset V} (ht : t ∈ free G c) : {u ∈ t | ∃ j, G.Adj u (c j)}.card ≤ 2 := by
  by_contra hn
  obtain ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩ := Finset.two_lt_card_iff.1 (not_le.1 hn)
  rw [Finset.mem_filter] at hu hv hw
  obtain ⟨ut, i, ai⟩ := hu
  obtain ⟨vt, j, aj⟩ := hv
  obtain ⟨wt, l, al⟩ := hw
  exact three_apart i j l (apart h4 hc ht ut vt uv ai aj) (apart h4 hc ht ut wt uw ai al) (apart h4 hc ht vt wt vw aj al)

lemma opp : ∀ i j : Fin 5, (j = i + 2 ∨ j = i + 3) → (j = i + 1 + 2 ∨ j = i + 1 + 3) → j = i + 3 := by decide

lemma no_opp : ∀ i j : Fin 5, j = i + 3 → j + 1 = i + 3 → False := by decide

lemma single_pair : ∀ i j : Fin 5, ({j} : Finset (Fin 5)) = {i, i + 1} → False := by decide

lemma third_two {i : Fin 5} {w : V} (hw : w ∈ thirds G c i) : G.Adj w (c i) ∧ G.Adj w (c (i + 1)) := mem_cn.1 (Finset.mem_filter.1 hw).1

/-- If a ray of the base completes the edge `i`, any other ray joined to the ring is joined to the opposite ray `c (i + 3)` only. -/
lemma third_opposite (h4 : NoFourCycle G) (hc : Ring G c) {t : Finset V} (ht : t ∈ free G c) {i j : Fin 5} {w v : V} (hw : w ∈ thirds G c i) (wt : w ∈ t) (vt : v ∈ t)
    (hv : v ≠ w) (av : G.Adj v (c j)) : j = i + 3 := by
  exact opp i j (apart h4 hc ht wt vt hv.symm (third_two hw).1 av) (apart h4 hc ht wt vt hv.symm (third_two hw).2 av)

/-- Two completed edges have no common free base. -/
lemma third_one (h4 : NoFourCycle G) (hc : Ring G c) {t : Finset V} (ht : t ∈ free G c) {i j : Fin 5} {w v : V} (hw : w ∈ thirds G c i) (hv : v ∈ thirds G c j)
    (wt : w ∈ t) (vt : v ∈ t) : v = w := by
  by_contra hn
  exact no_opp i j (third_opposite h4 hc ht hw wt vt hn (third_two hv).1) (third_opposite h4 hc ht hw wt vt hn (third_two hv).2)

lemma ring5 {a b d e f : V} (h1 : G.Adj a b) (h2 : G.Adj b d) (h3 : G.Adj d e) (h4 : G.Adj e f) (h5 : G.Adj f a) (n1 : a ≠ d) (n2 : a ≠ e) (n3 : b ≠ e)
    (n4 : b ≠ f) (n5 : d ≠ f) : Ring G ![a, b, d, e, f] := by
  refine ⟨?_, fun l => ?_⟩
  · rw [← List.nodup_ofFn]
    simp only [List.ofFn_succ, List.ofFn_zero]
    simp [h1.ne, h2.ne, h3.ne, h4.ne, h5.ne', n1, n2, n3, n4, n5]
  · fin_cases l
    exacts [h1, h2, h3, h4, h5]

/-- **A private ray and a completed edge have no common free base**, if the ring has as many private rays as possible. -/
lemma pri_third (h4 : NoFourCycle G) (hc : Ring G c) (tame : ∀ c', Ring G c' → Tame G c')
    (max : (∃ i, r G (c i) ≤ 1) ∨ ∀ c', Ring G c' → ∀ i, 2 ≤ r G (c' i)) {t : Finset V} (ht : t ∈ free G c) {i j : Fin 5} {u w : V} (hu : u ∈ pri G c j)
    (hw : w ∈ thirds G c i) (ut : u ∈ t) (wt : w ∈ t) : False := by
  have ru := (Finset.mem_filter.1 hu).2
  have rw' := (Finset.mem_filter.1 hw).2
  have au := (mem_near.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1).2.1
  have nuw : u ≠ w := by rintro rfl; omega
  have hj := third_opposite h4 hc ht hw wt ut nuw au
  subst hj
  have ht' := Finset.mem_filter.1 ht
  have nt : ∀ w ∈ t, ∀ l, w ≠ c l := fun w hw l e => ht'.2 l (e ▸ hw)
  have uw := adj_of ht'.1 ut wt nuw
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
  have R1 : Ring G ![u, w, c i, c (i + 4), c (i + 3)] :=
    ring5 uw (third_two hw).1 a5.symm a4.symm au.symm (nt u ut _) (nt u ut _) (nt w wt _) (nt w wt _) (fun e => n3 (hc.inj e))
  have R2 : Ring G ![u, w, c (i + 1), c (i + 2), c (i + 3)] :=
    ring5 uw (third_two hw).2 a2 a3 au.symm (nt u ut _) (nt u ut _) (nt w wt _) (nt w wt _) (fun e => n13 (hc.inj e))
  have T1 := (tame _ R1 0 ru).1
  have T2 := (tame _ R2 0 ru).1
  change 2 ≤ r G w ∧ 2 ≤ r G (c i) ∧ 2 ≤ r G (c (i + 4)) ∧ 2 ≤ r G (c (i + 3)) at T1
  change 2 ≤ r G w ∧ 2 ≤ r G (c (i + 1)) ∧ 2 ≤ r G (c (i + 2)) ∧ 2 ≤ r G (c (i + 3)) at T2
  rcases max with ⟨l, hl⟩ | max
  · rcases ix_cases i l with rfl | rfl | rfl | rfl | rfl <;> omega
  · have := max _ R1 0
    change 2 ≤ r G u at this
    omega

/-- **A private ray and a member of Q have no common free base.** -/
lemma pri_ext (h4 : NoFourCycle G) (hc : Ring G c) (tame : ∀ c', Ring G c' → Tame G c') {t : Finset V} (ht : t ∈ free G c) {i j : Fin 5} {u q : V}
    (hu : u ∈ pri G c j) (hq : q ∈ ext G c i) (ut : u ∈ t) (qt : q ∈ t) : False := by
  have ru := (Finset.mem_filter.1 hu).2
  have hq1 := Finset.mem_filter.1 hq
  have rq := (Finset.mem_filter.1 hq1.1).2
  have aq := (mem_near.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq1.1).1).1).2.1
  have au := (mem_near.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).1).2.1
  have nuq : u ≠ q := by rintro rfl; omega
  have hj := apart h4 hc ht ut qt nuq au aq
  have ht' := Finset.mem_filter.1 ht
  have nt : ∀ w ∈ t, ∀ l, w ≠ c l := fun w hw l e => ht'.2 l (e ▸ hw)
  have uq := adj_of ht'.1 ut qt nuq
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges j
  obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne j
  have e0 : (cn G (c i) q).card = 0 := by rw [cn_comm, hq1.2]; rfl
  rcases hj with rfl | rfl
  · have R : Ring G ![u, c j, c (j + 1), c (j + 2), q] :=
      ring5 au a1 a2 aq.symm uq.symm (nt u ut _) (nt u ut _) (fun e => n2 (hc.inj e)) (nt q qt _).symm (nt q qt _).symm
    have := (tame _ R 0 ru).2.2.2
    change (cn G (c (j + 2)) q).card = 1 at this
    omega
  · have R : Ring G ![u, c j, c (j + 4), c (j + 3), q] :=
      ring5 au a5.symm a4.symm aq.symm uq.symm (nt u ut _) (nt u ut _) (fun e => n3 (hc.inj e)) (nt q qt _).symm (nt q qt _).symm
    have := (tame _ R 0 ru).2.2.2
    change (cn G (c (j + 3)) q).card = 1 at this
    omega

/-! ### The count -/

lemma sum_inc (S : Finset (Finset V)) (A : Finset V) : ∑ t ∈ S, {v ∈ A | v ∈ t}.card = ∑ v ∈ A, {t ∈ S | v ∈ t}.card := by
  simp only [Finset.card_filter]; exact Finset.sum_comm

/-- All members of the sets `W i` together. -/
noncomputable def tog (W : Fin 5 → Finset V) : Finset V := Finset.univ.biUnion W

lemma tog_card {W : Fin 5 → Finset V} {P : Fin 5 → Finset (Fin 5)} (hP : Function.Injective P) (hW : ∀ i, ∀ u ∈ W i, pat G c u = P i) :
    (tog W).card = ∑ i, (W i).card := by
  refine Finset.card_biUnion fun i _ j _ hij => ?_
  rw [Function.onFun, Finset.disjoint_left]
  exact fun u hu hu' => hij (hP ((hW i u hu).symm.trans (hW j u hu')))

lemma mem_tog {W : Fin 5 → Finset V} {u : V} : u ∈ tog W ↔ ∃ i, u ∈ W i := by simp [tog]

/-- **The count of section 3**, before (5): `2Q ≤ 2(D - P - A) + min(A, Q)`. -/
theorem contacts (h4 : NoFourCycle G) (hc : Ring G c) (tame : ∀ c', Ring G c' → Tame G c')
    (one : ∀ t ∈ free G c, ∀ i j u v, u ∈ pri G c i → v ∈ pri G c j → u ∈ t → v ∈ t → u = v)
    (max : (∃ i, r G (c i) ≤ 1) ∨ ∀ c', Ring G c' → ∀ i, 2 ≤ r G (c' i)) :
    2 * ∑ i, (ext G c i).card + 2 * ∑ i, (pri G c i).card + 2 * ∑ i, (thirds G c i).card ≤
      2 * (free G c).card + min (∑ i, (thirds G c i).card) (∑ i, (ext G c i).card) := by
  have memQ : ∀ {i u}, u ∈ ext G c i → u ∈ only G c i ∧ 2 ≤ r G u ∧ cn G u (c i) = ∅ := fun hu => by
    have h1 := Finset.mem_filter.1 hu
    have h2 := Finset.mem_filter.1 h1.1
    exact ⟨h2.1, h2.2, h1.2⟩
  have cQ := tog_card (G := G) (c := c) (W := ext G c) (P := fun i => {i}) Finset.singleton_injective fun i u hu => pat_only (memQ hu).1
  have cP := tog_card (G := G) (c := c) (W := pri G c) (P := fun i => {i}) Finset.singleton_injective fun i u hu => pat_only (Finset.mem_filter.1 hu).1
  have cT := tog_card (G := G) (c := c) (W := thirds G c) (P := fun i => {i, i + 1}) (by decide) fun i u hu => pat_thirds h4 hc hu
  rw [← cQ, ← cP, ← cT]
  set Q := tog (ext G c)
  set P := tog (pri G c)
  set Θ := tog (thirds G c)
  -- lower bounds of the incidences
  have sQ : 2 * Q.card ≤ ∑ t ∈ free G c, {v ∈ Q | v ∈ t}.card := by
    rw [sum_inc, mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    obtain ⟨i, hi⟩ := mem_tog.1 hv
    obtain ⟨h1, h2, h3⟩ := memQ hi
    refine h2.trans (Finset.card_le_card fun t ht => ?_)
    rw [Finset.mem_filter] at ht
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht.1, fun j hj => ?_⟩, ht.2⟩
    have hv' := Finset.mem_filter.1 h1
    have n := (mem_near.1 hv'.1).1 j
    have a := adj_of ht.1 ht.2 hj n.symm
    by_cases e : j = i
    · subst e
      obtain ⟨w, hw, -⟩ := third_of ht.1 ht.2 hj n.symm
      rw [h3] at hw; simp at hw
    · exact hv'.2 j e a
  have sP : P.card ≤ ∑ t ∈ free G c, {v ∈ P | v ∈ t}.card := by
    rw [sum_inc, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨i, hi⟩ := mem_tog.1 hv
    obtain ⟨t, h1, h2⟩ := only_free (Finset.mem_filter.1 hi).1
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨h1, h2⟩⟩
  have sT : Θ.card ≤ ∑ t ∈ free G c, {v ∈ Θ | v ∈ t}.card := by
    rw [sum_inc, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨i, hi⟩ := mem_tog.1 hv
    have hi' := Finset.mem_filter.1 hi
    have av := mem_cn.1 hi'.1
    have q := r_eq av.1
    have := cn_le h4 av.1.ne
    obtain ⟨t, h1, h2, h3⟩ := away_pos.1 (show 1 ≤ TwoHoles.away G v (c i) by omega)
    refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h1, fun j hj => ?_⟩, h2⟩⟩
    have pt := pat_thirds h4 hc hi
    have n := (mem_near.1 (third_near h4 hc (.inl rfl) hi'.1 hi'.2)).1 j
    have : j ∈ pat G c v := by simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and]; exact adj_of h1 h2 hj n.symm
    rw [pt] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · exact h3 hj
    · exact h3 (mem_of_two h4 h1 h2 hj n.symm av.1.symm (hc.adj i))
  -- the bases with a completed edge and a member of Q
  have sX : ∑ t ∈ free G c, (if {v ∈ Θ | v ∈ t}.card = 0 then 0 else {v ∈ Q | v ∈ t}.card) ≤ Q.card := by
    have e : ∑ t ∈ free G c, (if {v ∈ Θ | v ∈ t}.card = 0 then 0 else {v ∈ Q | v ∈ t}.card) =
        ∑ t ∈ free G c with {v ∈ Θ | v ∈ t}.card ≠ 0, {v ∈ Q | v ∈ t}.card := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp_all
    rw [e, sum_inc, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨j, hj⟩ := mem_tog.1 hv
    have hv1 := memQ hj
    have av := (mem_near.1 (Finset.mem_filter.1 hv1.1).1).2.1
    rw [Finset.card_le_one]
    have get : ∀ t ∈ {t ∈ {t ∈ free G c | {v ∈ Θ | v ∈ t}.card ≠ 0} | v ∈ t}, t ∈ free G c ∧ v ∈ t ∧ ∃ i w, w ∈ thirds G c i ∧ w ∈ t ∧ v ≠ w ∧ j = i + 3 := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero ht.1.2)
      rw [Finset.mem_filter] at hw
      obtain ⟨i, hi⟩ := mem_tog.1 hw.1
      have nvw : v ≠ w := by
        rintro rfl
        exact single_pair _ _ ((pat_only hv1.1).symm.trans (pat_thirds h4 hc hi))
      exact ⟨ht.1.1, ht.2, i, w, hi, hw.2, nvw, third_opposite h4 hc ht.1.1 hi hw.2 ht.2 nvw av⟩
    intro s hs t ht
    obtain ⟨s1, s2, i, w, hw, ws, nw, ei⟩ := get s hs
    obtain ⟨t1, t2, i', w', hw', wt, nw', ei'⟩ := get t ht
    have : i = i' := add_right_cancel (ei.symm.trans ei')
    subst this
    have : w = w' := Finset.card_le_one.1 (cn_le h4 (hc.adj i).ne) w (Finset.mem_filter.1 hw).1 w' (Finset.mem_filter.1 hw').1
    subst this
    exact base_unique h4 (Finset.mem_filter.1 s1).1 (Finset.mem_filter.1 t1).1 nw s2 ws t2 wt
  -- one base
  have each : ∀ t ∈ free G c, {v ∈ Q | v ∈ t}.card + 2 * {v ∈ P | v ∈ t}.card + 2 * {v ∈ Θ | v ∈ t}.card ≤
      2 + (if {v ∈ Θ | v ∈ t}.card = 0 then 0 else {v ∈ Q | v ∈ t}.card) ∧
      (if {v ∈ Θ | v ∈ t}.card = 0 then 0 else {v ∈ Q | v ∈ t}.card) ≤ {v ∈ Θ | v ∈ t}.card := by
    intro t ht
    have p1 : {v ∈ P | v ∈ t}.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      rw [Finset.mem_filter] at hu hv
      obtain ⟨i, hi⟩ := mem_tog.1 hu.1
      obtain ⟨j, hj⟩ := mem_tog.1 hv.1
      exact one t ht i j u v hi hj hu.2 hv.2
    have t1 : {v ∈ Θ | v ∈ t}.card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
      rw [Finset.mem_filter] at hu hv
      obtain ⟨i, hi⟩ := mem_tog.1 hu.1
      obtain ⟨j, hj⟩ := mem_tog.1 hv.1
      exact third_one h4 hc ht hj hi hv.2 hu.2
    have pt : {v ∈ P | v ∈ t}.card = 0 ∨ {v ∈ Θ | v ∈ t}.card = 0 := by
      by_contra hn; push Not at hn
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
      rw [Finset.mem_filter] at hu hw
      obtain ⟨i, hi⟩ := mem_tog.1 hu.1
      obtain ⟨j, hj⟩ := mem_tog.1 hw.1
      exact pri_third h4 hc tame max ht hi hj hu.2 hw.2
    have pq : {v ∈ P | v ∈ t}.card = 0 ∨ {v ∈ Q | v ∈ t}.card = 0 := by
      by_contra hn; push Not at hn
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
      obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
      rw [Finset.mem_filter] at hu hw
      obtain ⟨i, hi⟩ := mem_tog.1 hu.1
      obtain ⟨j, hj⟩ := mem_tog.1 hw.1
      exact pri_ext h4 hc tame ht hi hj hu.2 hw.2
    have qt : {v ∈ Q | v ∈ t}.card + {v ∈ Θ | v ∈ t}.card ≤ 2 := by
      rw [← Finset.card_union_of_disjoint]
      · refine (Finset.card_le_card fun u hu => ?_).trans (two_touch h4 hc ht)
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hu
        rcases hu with ⟨hu, ut⟩ | ⟨hu, ut⟩
        · obtain ⟨i, hi⟩ := mem_tog.1 hu
          exact Finset.mem_filter.2 ⟨ut, i, (mem_near.1 (Finset.mem_filter.1 (memQ hi).1).1).2.1⟩
        · obtain ⟨i, hi⟩ := mem_tog.1 hu
          exact Finset.mem_filter.2 ⟨ut, i, (third_two hi).1⟩
      · rw [Finset.disjoint_left]
        intro u hu hu'
        rw [Finset.mem_filter] at hu hu'
        obtain ⟨i, hi⟩ := mem_tog.1 hu.1
        obtain ⟨j, hj⟩ := mem_tog.1 hu'.1
        exact single_pair _ _ ((pat_only (memQ hi).1).symm.trans (pat_thirds h4 hc hj))
    split_ifs with h0 <;> omega
  have S1 := Finset.sum_le_sum fun t ht => (each t ht).1
  have S2 := Finset.sum_le_sum fun t ht => (each t ht).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at S1
  generalize ∑ t ∈ free G c, (if {v ∈ Θ | v ∈ t}.card = 0 then 0 else {v ∈ Q | v ∈ t}.card) = X at *
  omega

end ThirteenHoles
