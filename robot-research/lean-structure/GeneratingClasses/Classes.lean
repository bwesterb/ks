import GeneratingClasses.Main
import OddCycleMoves.Setup

/-! # Two label classes that each generate the system (107i, sections 1 and 2) -/

open scoped Classical
open Finset TriangleRules OneCut OneFailure UnreachedComponent TwoExceptions
open SevenPairs (reached subset_reached)
open OddCycleMoves (Sys Proper cls bad mul Flat)

namespace GeneratingClasses

variable {V : Type} [Fintype V] {x : V → E}

theorem mem_bases {t : Finset V} : t ∈ Cutting.bases x ↔ (orthGraph x).IsNClique 3 t := Cutting.mem_bases

/-- Ray-critical systems are systems in the sense of `OddCycleMoves`. -/
theorem sys (hx : RayCritical x) : Sys (orthGraph x) (Cutting.bases x) where
  clique t ht := ⟨(mem_bases.1 ht).card_eq, fun v hv w hw n => (mem_bases.1 ht).isClique hv hw n⟩
  all a b c h1 h2 h3 := ⟨{a, b, c}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h3, h2⟩), by simp, by simp, by simp⟩
  sq a b c d h1 h2 k1 k2 k3 k4 := square_of_ks hx.ks a b c d h1 h2 k1 k2 k3 k4
  covered v := by
    obtain ⟨a, b, h1, h2, h3⟩ := inBase_of_critical hx v
    exact ⟨{v, a, b}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩), by simp⟩
  none := by
    rintro ⟨S, i, m⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := hx.ks.uncolourable (fun z => z ∈ S) fun v hv w hw n o => i v hv w hw ⟨n, o⟩
    obtain ⟨z, zS, zt⟩ := m {u, v, w} (mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩⟩))
    simp only [mem_insert, mem_singleton] at zt
    rcases zt with rfl | rfl | rfl
    exacts [hu zS, hv zS, hw zS]

theorem mul_eq (v : V) : mul (Cutting.bases x) v = mult (orthGraph x) v := by
  rw [mult_card]; unfold mul
  congr 1

/-- **A label that fails at one base only** gives a selection with one failure. -/
theorem one_failure {H : Finset V} {c : V → Fin 3} (p : Proper (orthGraph x) H c) {j : Fin 3} {t : Finset V} (e : bad (Cutting.bases x) H c j = {t}) :
    ∃ F : Fin 3 → V, IsOneFailure (orthGraph x) {v | v ∈ cls H c j} F ∧ ∀ v, v ∈ t ↔ ∃ i, F i = v := by
  have ht := mem_filter.1 (e ▸ mem_singleton_self t : t ∈ bad (Cutting.bases x) H c j)
  have tc := mem_bases.1 ht.1
  obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 tc
  refine ⟨![a, b, d], ⟨fun i k n => ?_, fun v hv w hw k => ?_, fun i k => ?_, fun u v w k => ?_⟩, fun v => by simp [Fin.exists_fin_succ, eq_comm]⟩
  · fin_cases i <;> fin_cases k <;> first | exact absurd rfl n | simpa using h1 | simpa using h2 | simpa using h3 | simpa using h1.symm | simpa using h2.symm | simpa using h3.symm
  · have hv := (mem_filter.1 (show v ∈ cls H c j from hv)).2; have hw := (mem_filter.1 (show w ∈ cls H c j from hw)).2
    exact p v w hv.1 hw.1 k (hv.2.trans hw.2.symm)
  · have k := (mem_filter.1 (show ![a, b, d] i ∈ cls H c j from k)).2
    exact ht.2 _ (by fin_cases i <;> simp) k.1 k.2
  · by_contra n
    simp only [not_or, Set.mem_setOf_eq] at n
    have hb : ({u, v, w} : Finset V) ∈ bad (Cutting.bases x) H c j := mem_filter.2 ⟨mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 k), fun r hr rH q => by
      have m : r ∈ cls H c j := mem_filter.2 ⟨mem_univ _, rH, q⟩
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [n.1 m, n.2.1 m, n.2.2.1 m]⟩
    rw [e, mem_singleton] at hb
    refine n.2.2.2 fun i => ?_
    have : ![a, b, d] i ∈ ({u, v, w} : Finset V) := by rw [hb]; fin_cases i <;> simp
    simpa using this

/-- The number of labels that fail at a base is the number of its holes. -/
theorem fails_at (S : Sys (orthGraph x) (Cutting.bases x)) {H : Finset V} {c : V → Fin 3} (p : Proper (orthGraph x) H c) {t : Finset V} (ht : t ∈ Cutting.bases x) :
    #(univ.filter fun j => t ∈ bad (Cutting.bases x) H c j) = #(t ∩ H) := by
  have e : (univ.filter fun j : Fin 3 => t ∈ bad (Cutting.bases x) H c j) = univ \ (t \ H).image c := by
    ext j; simp only [bad, mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
    exact ⟨fun h r hr => h.2 r hr.1 hr.2, fun h => ⟨ht, fun r h1 h2 => h r ⟨h1, h2⟩⟩⟩
  rw [e, card_sdiff_of_subset (subset_univ _), card_image_of_injOn fun r hr s hs k => ?_, card_univ, Fintype.card_fin]
  · have := card_sdiff_add_card_inter t H
    rw [(S.clique t ht).1] at this; omega
  · have hr := mem_sdiff.1 hr; have hs := mem_sdiff.1 hs
    by_contra n
    exact p r s hr.2 hs.2 ((S.clique t ht).2 r hr.1 s hs.1 n) k

/-- **Section 1**: with two holes in a flat system two labels fail just once, each at a base with a ray that is in two bases. -/
theorem two_labels (S : Sys (orthGraph x) (Cutting.bases x)) (fl : Flat (Cutting.bases x)) {a b : V} (ab : a ≠ b) {c : V → Fin 3} (p : Proper (orthGraph x) {a, b} c) :
    ∃ j k, j ≠ k ∧ ∀ i, i = j ∨ i = k → ∃ t, bad (Cutting.bases x) {a, b} c i = {t} ∧ ∃ h ∈ t, h ∈ ({a, b} : Finset V) ∧ mul (Cutting.bases x) h = 2 := by
  have f := S.failures p
  rw [sum_pair ab, Fin.sum_univ_three] at f
  have f0 := S.fails p 0; have f1 := S.fails p 1; have f2 := S.fails p 2
  have ha := fl a; have hb := fl b
  -- each failure is at a base with a hole
  have hole : ∀ j, ∀ t ∈ bad (Cutting.bases x) {a, b} c j, t ∈ Cutting.bases x ∧ ∃ h ∈ t, h ∈ ({a, b} : Finset V) := fun j t ht => by
    have tB := (mem_filter.1 ht).1
    have : 0 < #(t ∩ {a, b}) := by rw [← fails_at S p tB]; exact card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, ht⟩⟩
    obtain ⟨h, hh⟩ := card_pos.1 this
    exact ⟨tB, h, (mem_inter.1 hh).1, (mem_inter.1 hh).2⟩
  by_cases both : mul (Cutting.bases x) a = 2 ∧ mul (Cutting.bases x) b = 2
  · have pk : ∃ j k : Fin 3, j ≠ k ∧ #(bad (Cutting.bases x) {a, b} c j) = 1 ∧ #(bad (Cutting.bases x) {a, b} c k) = 1 := by
      have : (#(bad (Cutting.bases x) {a, b} c 0) = 1 ∧ #(bad (Cutting.bases x) {a, b} c 1) = 1) ∨ (#(bad (Cutting.bases x) {a, b} c 0) = 1 ∧ #(bad (Cutting.bases x) {a, b} c 2) = 1) ∨
        (#(bad (Cutting.bases x) {a, b} c 1) = 1 ∧ #(bad (Cutting.bases x) {a, b} c 2) = 1) := by omega
      rcases this with h | h | h
      exacts [⟨0, 1, by decide, h⟩, ⟨0, 2, by decide, h⟩, ⟨1, 2, by decide, h⟩]
    obtain ⟨j, k, jk, h1, h2⟩ := pk
    refine ⟨j, k, jk, fun i hi => ?_⟩
    have : #(bad (Cutting.bases x) {a, b} c i) = 1 := by rcases hi with rfl | rfl <;> assumption
    obtain ⟨t, e⟩ := card_eq_one.1 this
    obtain ⟨-, h, ht, hh⟩ := hole i t (e ▸ mem_singleton_self t)
    refine ⟨t, e, h, ht, hh, ?_⟩
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl
    exacts [both.1, both.2]
  · -- one shared hole: every label fails once
    have one : ∀ i, #(bad (Cutting.bases x) {a, b} c i) = 1 := fun i => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
      rcases this with rfl | rfl | rfl <;> omega
    obtain ⟨h, hh, h2⟩ : ∃ h ∈ ({a, b} : Finset V), mul (Cutting.bases x) h = 2 := by
      by_cases k : mul (Cutting.bases x) a = 2
      · exact ⟨a, by simp, k⟩
      · exact ⟨b, by simp, by omega⟩
    obtain ⟨s, t, st, e⟩ := card_eq_two.1 h2
    have hs := mem_filter.1 (e ▸ (by simp : s ∈ ({s, t} : Finset (Finset V))) : s ∈ {t ∈ Cutting.bases x | h ∈ t})
    have ht := mem_filter.1 (e ▸ (by simp : t ∈ ({s, t} : Finset (Finset V))) : t ∈ {t ∈ Cutting.bases x | h ∈ t})
    have lab : ∀ t ∈ Cutting.bases x, h ∈ t → ∃ j, t ∈ bad (Cutting.bases x) {a, b} c j := fun t ht hm => by
      have : 0 < #(univ.filter fun j => t ∈ bad (Cutting.bases x) {a, b} c j) := by rw [fails_at S p ht]; exact card_pos.2 ⟨h, mem_inter.2 ⟨hm, hh⟩⟩
      obtain ⟨j, hj⟩ := card_pos.1 this; exact ⟨j, (mem_filter.1 hj).2⟩
    have sing : ∀ j t, t ∈ bad (Cutting.bases x) {a, b} c j → bad (Cutting.bases x) {a, b} c j = {t} := fun j t m => by
      obtain ⟨u, e⟩ := card_eq_one.1 (one j); rw [e] at m ⊢; rw [mem_singleton.1 m]
    obtain ⟨j, hj⟩ := lab s hs.1 hs.2
    obtain ⟨k, hk⟩ := lab t ht.1 ht.2
    refine ⟨j, k, fun q => st ?_, fun i hi => ?_⟩
    · subst q; rw [sing j s hj, mem_singleton] at hk; exact hk.symm
    · rcases hi with rfl | rfl
      exacts [⟨s, sing _ s hj, h, hs.2, hh, h2⟩, ⟨t, sing _ t hk, h, ht.2, hh, h2⟩]

/-- **Two disjoint label classes each generate the system**, from any proper labelling off two holes, if every ray is in at most two bases. -/
theorem two_classes (Q : Cited) (R : Runs) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) (hT : (Cutting.bases x).card ≤ 14) (fl : Flat (Cutting.bases x)) {a b : V} (ab : a ≠ b) {c : V → Fin 3}
    (p : Proper (orthGraph x) {a, b} c) : ∃ j k, j ≠ k ∧ Disjoint (cls {a, b} c j) (cls {a, b} c k) ∧
      ∀ i, i = j ∨ i = k → #(bad (Cutting.bases x) {a, b} c i) = 1 ∧ reached x {v | v ∈ cls {a, b} c i} = Set.univ := by
  obtain ⟨j, k, jk, h⟩ := two_labels (sys hx) fl ab p
  refine ⟨j, k, jk, Finset.disjoint_left.2 fun v h1 h2 => jk ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2), fun i hi => ?_⟩
  obtain ⟨t, e, v, vt, -, v2⟩ := h i hi
  refine ⟨by rw [e, card_singleton], ?_⟩
  obtain ⟨F, hF, tF⟩ := one_failure p e
  refine (generates Q R hx hn hT hF).resolve_right fun J => ?_
  obtain ⟨l, rfl⟩ := (tF v).1 vt
  have := J.2.1 l
  rw [← mul_eq, v2] at this; omega

theorem nx : ∀ j : Fin 3, j + 1 ≠ j := by decide
theorem th : ∀ j u v w : Fin 3, u ≠ j → v ≠ j → u ≠ v → w ≠ j → w = u ∨ w = v := by decide

/-- **The same without a bound on the number of bases and without the searches**, for two holes in two bases each and in no common base: *every* class that fails once generates. -/
theorem generates_shared (Q : Generation) (W : ForcedOne.OneNeeds 25) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {a b : V} {c : V → Fin 3} (p : Proper (orthGraph x) {a, b} c)
    (a2 : 2 ≤ mul (Cutting.bases x) a) (b2 : 2 ≤ mul (Cutting.bases x) b) (sep : ∀ t ∈ Cutting.bases x, a ∈ t → b ∉ t) {j : Fin 3} (one : #(bad (Cutting.bases x) {a, b} c j) = 1) :
    reached x {v | v ∈ cls {a, b} c j} = Set.univ := by
  have S := sys hx
  obtain ⟨t, e⟩ := card_eq_one.1 one
  obtain ⟨F, hF, tF⟩ := one_failure p e
  have tB := (mem_filter.1 (e ▸ mem_singleton_self t : t ∈ bad (Cutting.bases x) {a, b} c j))
  rcases Q.obstacle hx hn hF with h | o
  · exact Set.compl_empty_iff.1 h
  exfalso
  have FB : ∀ i, F i ∈ t := fun i => (tF _).2 ⟨i, rfl⟩
  -- the missed base has exactly one hole `h`; the other is `k`
  obtain ⟨h, k, ht, h2, k2, pr, kt⟩ : ∃ h k, h ∈ t ∧ 2 ≤ mul (Cutting.bases x) h ∧ 2 ≤ mul (Cutting.bases x) k ∧ (∀ v, v ∈ ({a, b} : Finset V) ↔ v = h ∨ v = k) ∧ k ∉ t := by
    have : 0 < #(t ∩ {a, b}) := by rw [← fails_at S p tB.1]; exact card_pos.2 ⟨j, mem_filter.2 ⟨mem_univ _, e ▸ mem_singleton_self t⟩⟩
    obtain ⟨h, hh⟩ := card_pos.1 this
    obtain ⟨ht, hh⟩ := mem_inter.1 hh
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact ⟨h, b, ht, a2, b2, fun v => by simp, sep t tB.1 ht⟩
    · exact ⟨h, a, ht, b2, a2, fun v => by simp [or_comm], fun q => sep t tB.1 q ht⟩
  have kO : k ∉ outside x {v | v ∈ cls {a, b} c j} := fun q => by
    have := o.mult_other k q fun i q => kt (q ▸ FB i)
    rw [← mul_eq] at this; omega
  set O := outside x {v | v ∈ cls {a, b} c j} with hO
  set m := mu x {v | v ∈ cls {a, b} c j} with hm
  have out := outer_of hx hF o
  -- the two other labels on `O - h`
  have lab : ∀ v ∈ O, v ≠ h → v ∉ ({a, b} : Finset V) ∧ c v ≠ j := fun v vO vh => by
    have n : v ∉ ({a, b} : Finset V) := fun q => by rcases (pr v).1 q with q | q; exacts [vh q, kO (q ▸ vO)]
    exact ⟨n, fun q => vO (subset_reached (show v ∈ cls {a, b} c j from mem_filter.2 ⟨mem_univ _, n, q⟩))⟩
  obtain ⟨i0, hi0⟩ := (tF h).1 ht
  -- choose the label `l` of the partner of `h`, if there is one
  obtain ⟨l, lj, hl⟩ : ∃ l, l ≠ j ∧ (m h ≠ h → c (m h) = l) := by
    by_cases q : m h = h
    · exact ⟨j + 1, nx j, fun r => absurd q r⟩
    · exact ⟨c (m h), (lab _ (out.maps h (hi0 ▸ o.axes i0)) q).2, fun _ => rfl⟩
  have third : ∀ u v w : Fin 3, u ≠ j → v ≠ j → u ≠ v → w ≠ j → w = u ∨ w = v := th j
  -- one of the other axes has the label `l`
  obtain ⟨i, ih, il⟩ : ∃ i, F i ≠ h ∧ c (F i) = l := by
    have ex : ∀ i0 : Fin 3, ∃ i1 i2 : Fin 3, i1 ≠ i0 ∧ i2 ≠ i0 ∧ i1 ≠ i2 := by decide
    obtain ⟨i1, i2, n1, n2, n3⟩ := ex i0
    have inj : ∀ {u v}, u ≠ v → F u ≠ F v := fun n => (hF.base _ _ n).ne
    have l1 := lab (F i1) (o.axes i1) (hi0 ▸ inj n1)
    have l2 := lab (F i2) (o.axes i2) (hi0 ▸ inj n2)
    rcases third _ _ l l1.2 l2.2 (p _ _ l1.1 l2.1 (hF.base _ _ n3)) lj with q | q
    · exact ⟨i1, hi0 ▸ inj n1, q.symm⟩
    · exact ⟨i2, hi0 ▸ inj n2, q.symm⟩
  have av : ¬Shut (orthGraph x) O m (F i) := by
    intro sh
    obtain ⟨v, vO, n, v1, v2⟩ := sh {v | v ∈ O ∧ v ≠ h ∧ c v = l} (fun v hv => hv.1) (fun v hv w hw q => p v w (lab v hv.1 hv.2.1).1 (lab w hw.1 hw.2.1).1 q (hv.2.2.trans hw.2.2.symm))
      ⟨o.axes i, ih, il⟩
    have mO := out.maps v vO
    by_cases vh : v = h
    · subst vh; exact v2 ⟨mO, n, hl n⟩
    by_cases mh : m v = h
    · have q : m h = v := by rw [← mh]; exact out.inv v vO
      refine v1 ⟨vO, vh, ?_⟩
      rw [← q]; exact hl (by rw [q]; exact vh)
    · have h1 := lab v vO vh; have h2 := lab _ mO mh
      rcases third _ _ l h1.2 h2.2 (p _ _ h1.1 h2.1 (out.adj v vO n)) lj with q | q
      · exact v1 ⟨vO, vh, q.symm⟩
      · exact v2 ⟨mO, mh, q.symm⟩
  have J := justF hx hF o (three_of_available W hx hn hF o i av)
  have := J.2.1 i0
  rw [← mul_eq, hi0] at this; omega

/-- **At 29 rays and thirteen bases one of the generating classes has at most ten rays.** -/
theorem class_of_ten (Q : Cited) (R : Runs) (hx : RayCritical x) (h29 : Fintype.card V = 29) (hT : (Cutting.bases x).card = 13) (fl : Flat (Cutting.bases x)) {a b : V} (ab : a ≠ b) {c : V → Fin 3}
    (p : Proper (orthGraph x) {a, b} c) : ∃ j, #(cls {a, b} c j) ≤ 10 ∧ reached x {v | v ∈ cls {a, b} c j} = Set.univ := by
  obtain ⟨j, k, jk, -, h⟩ := two_classes Q R hx (by omega) (by omega) fl ab p
  have S := sys hx
  obtain ⟨l, lj, lk, all⟩ : ∃ l, l ≠ j ∧ l ≠ k ∧ ∀ f : Fin 3 → ℕ, ∑ i, f i = f j + f k + f l := by
    have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cs j with rfl | rfl | rfl <;> rcases cs k with rfl | rfl | rfl
    · exact absurd rfl jk
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; omega⟩
    · exact ⟨2, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; omega⟩
    · exact absurd rfl jk
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; omega⟩
    · exact ⟨1, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; omega⟩
    · exact ⟨0, by decide, by decide, fun f => by rw [Fin.sum_univ_three]; omega⟩
    · exact absurd rfl jk
  have f := S.failures p
  rw [all, sum_pair ab, (h j (Or.inl rfl)).1, (h k (Or.inr rfl)).1] at f
  have fa := fl a; have fb := fl b
  -- the third class meets at least eleven bases
  have hit : 11 ≤ ∑ t ∈ Cutting.bases x, #(t ∩ cls {a, b} c l) := by
    have e : ∑ t ∈ Cutting.bases x, (#(t ∩ cls {a, b} c l) + if t ∈ bad (Cutting.bases x) {a, b} c l then 1 else 0) = 13 := by
      rw [← hT, card_eq_sum_ones]
      refine sum_congr rfl fun t ht => ?_
      rw [S.class_inter p l ht]; split_ifs <;> rfl
    rw [sum_add_distrib, ← card_filter] at e
    have : #((Cutting.bases x).filter fun t => t ∈ bad (Cutting.bases x) {a, b} c l) ≤ #(bad (Cutting.bases x) {a, b} c l) := card_le_card fun t ht => (mem_filter.1 ht).2
    omega
  rw [← OddCycleMoves.sum_mul] at hit
  have six : ∑ v ∈ cls {a, b} c l, mul (Cutting.bases x) v ≤ #(cls {a, b} c l) * 2 := sum_le_card_nsmul _ _ 2 fun v _ => fl v
  have tot : ∑ i, #(cls {a, b} c i) = 27 := by
    have e : ∑ i, #(cls {a, b} c i) = #(univ \ ({a, b} : Finset V)) := by
      rw [card_eq_sum_card_fiberwise (f := c) (t := univ) fun _ _ => mem_univ _]
      refine sum_congr rfl fun i _ => ?_
      congr 1; ext v; simp [cls]
    rw [e, card_sdiff_of_subset (subset_univ _), card_univ, card_pair ab, h29]
  rw [all] at tot
  by_cases q : #(cls {a, b} c j) ≤ 10
  · exact ⟨j, q, (h j (Or.inl rfl)).2⟩
  · exact ⟨k, by omega, (h k (Or.inr rfl)).2⟩

end GeneratingClasses
