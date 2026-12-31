import ClosedNeighbourhood.Sizes

/-! # Section 4: a set of horizontal rays that can be deleted together -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} {x : V → E} {v h : V} {S W A U c : Set V}

/-- A contact set of two rays that contains two different rays `a`, `b`. -/
theorem two_eq {s : Set V} (h2 : s.ncard = 2) {a b w : V} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hw : w ∈ s) :
    w = a ∨ w = b := by
  obtain ⟨p, q, -, rfl⟩ := Set.ncard_eq_two.1 h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hw
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- **The rays of `U ⊆ W` can be restored when `v = 0`** (any system of rays, KS or not).  A ray `h` without marked contacts gets a 1 and its
contacts get 0; one with exactly two contacts gets a 1 if both are 0. -/
theorem restore (hx : IsRays x) (hU : U ⊆ removable x v) (hc : IsColouring x Uᶜ c) (hv : v ∉ c) :
    ∃ c', IsColouring x Set.univ c' ∧ v ∉ c' := by
  let N : Set V := {h | ∀ a ∈ contact x v h, ¬Marked x v a}
  let off : Set V := {a | ∃ h ∈ U, h ∈ N ∧ a ∈ contact x v h}
  let new : Set V := {h | h ∈ U ∧ (h ∈ N ∨ ∀ a ∈ contact x v h, a ∉ c)}
  have vU : ∀ h ∈ U, Orth x v h := fun h hh => (hU hh).1.1
  have hnew : ∀ h ∈ new, ∀ a, a ∈ c \ off ∪ new → ¬Orth x h a := by
    rintro h ⟨hh, hN⟩ a (⟨ha, ho⟩ | ⟨ha, -⟩) o
    · by_cases va : Orth x v a
      · exact (hU hh).1.2 a va o
      · have hav : a ≠ v := by rintro rfl; exact hv ha
        have : a ∈ contact x v h := ⟨⟨hav, va⟩, o⟩
        rcases hN with hN | hN
        exacts [ho ⟨h, hh, hN, this⟩, hN a this ha]
    · exact (hU hh).1.2 a (vU a ha) o
  refine ⟨c \ off ∪ new, col_mk (fun _ _ => trivial) ?_ ?_, ?_⟩
  · rintro a (ha | ha) b hb
    · rcases hb with hb | hb
      exacts [col_indep hx hc ha.1 hb.1, fun o => hnew b hb a (Or.inl ha) (orth_symm o)]
    · exact hnew a ha b hb
  · intro a b d _ _ _ ab ad bd
    -- a base with a ray of `U`
    have key : ∀ h p q, h ∈ U → Orth x h p → Orth x h q → Orth x p q →
        h ∈ c \ off ∪ new ∨ p ∈ c \ off ∪ new ∨ q ∈ c \ off ∪ new := by
      intro h p q hh hp hq pq
      by_cases hn : h ∈ new
      · exact Or.inl (Or.inr hn)
      have hN : h ∉ N := fun k => hn ⟨hh, Or.inl k⟩
      have h2 := (hU hh).2.resolve_left hN
      have : ∃ w ∈ contact x v h, w ∈ c := by
        by_contra k; push Not at k; exact hn ⟨hh, Or.inr k⟩
      obtain ⟨w, hw, hwc⟩ := this
      have pv : p ≠ v := by rintro rfl; exact (hU hh).1.2 q pq hq
      have qv : q ≠ v := by rintro rfl; exact (hU hh).1.2 p (orth_symm pq) hp
      have pr := isPair_of hx (vU h hh) hp hq pq pv qv
      have hoff : w ∉ off := by
        rintro ⟨g, hg, gN, hw'⟩
        exact hN (horizontal_unique hx hw.1 (vU g hg) (vU h hh) hw'.2 hw.2 ▸ gN)
      rcases two_eq h2 ⟨pr.left, hp⟩ ⟨pr.right, hq⟩ (hx.ne_of_orth pq) hw with rfl | rfl
      exacts [Or.inr (Or.inl (Or.inl ⟨hwc, hoff⟩)), Or.inr (Or.inr (Or.inl ⟨hwc, hoff⟩))]
    by_cases ha : a ∈ U
    · exact key a b d ha ab ad bd
    by_cases hb : b ∈ U
    · have := key b a d hb (orth_symm ab) bd ad; tauto
    by_cases hd : d ∈ U
    · have := key d a b hd (orth_symm ad) (orth_symm bd) ab; tauto
    -- a base without rays of `U`: its 1 is not switched off
    have stay : ∀ w ∈ ({a, b, d} : Set V), w ∈ c → w ∉ off := by
      rintro w hw - ⟨h, hh, hN, hwh⟩
      refine base_cases (v := v) hx ab ad bd (fun k => ?_) (fun g p q vg pq e => ?_) (fun k1 k2 k3 => ?_)
      · -- `w` would be at a right angle to `v`
        have o : ∀ w', v ∈ ({a, b, d} : Set V) → w' ∈ ({a, b, d} : Set V) → w' ≠ v → Orth x v w' := by
          have ba := orth_symm ab
          have da := orth_symm ad
          have db := orth_symm bd
          rintro w' (rfl | rfl | rfl) (rfl | rfl | rfl) hne <;> first | exact absurd rfl hne | assumption
        exact hwh.1.2 (o w (by rcases k with rfl | rfl | rfl <;> simp) hw hwh.1.1)
      · have hg : g ∉ U := by
          have : g ∈ ({a, b, d} : Set V) := by rw [e]; simp
          rcases this with rfl | rfl | rfl <;> assumption
        rw [e] at hw
        rcases hw with rfl | rfl | rfl
        · exact hwh.1.2 vg
        · exact hg (horizontal_unique hx hwh.1 vg (vU h hh) pq.ha hwh.2 ▸ hh)
        · exact hg (horizontal_unique hx hwh.1 vg (vU h hh) pq.hb hwh.2 ▸ hh)
      · refine hN w hwh ⟨![a, b, d], isBase_of ab ad bd, by intro i; fin_cases i <;> assumption, ?_⟩
        rcases hw with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    rcases col_hit hc ha hb hd ab ad bd with k | k | k
    exacts [Or.inl (Or.inl ⟨k, stay a (by simp) k⟩), Or.inr (Or.inl (Or.inl ⟨k, stay b (by simp) k⟩)),
      Or.inr (Or.inr (Or.inl ⟨k, stay d (by simp) k⟩))]
  · rintro (k | k)
    exacts [hv k.1, orth_irr hx v (vU v k.1)]

/-- **Every subset of `W`, when deleted, forces `v` to 1.** -/
theorem forced_one (hx : IsKS x) (hU : U ⊆ removable x v) : AllOne x Uᶜ v := fun c hc => by
  by_contra hv
  obtain ⟨c', hc', -⟩ := restore hx.isRays hU hc hv
  exact (isKS_iff.1 hx).2 ⟨c', hc'⟩

/-! ### What is discarded -/

/-- Every ray lies in a base (true in a ray-critical system). -/
def Covered (x : V → E) : Prop := ∀ a, ∃ b d, Orth x a b ∧ Orth x a d ∧ Orth x b d

theorem covered_of [Fintype V] (hx : RayCritical x) : Covered x := fun a => by
  by_contra hn
  push Not at hn
  have hr := hx.ks.isRays
  obtain ⟨c, hc⟩ := colouring_of_needed (A := ({a}ᶜ : Set V)) hr (hx.needed a) (by simp)
  refine (isKS_iff.1 hx.ks).2 ⟨c, col_mk (fun _ _ => trivial) (fun _ h _ h' => col_indep hr hc h h') fun p q r _ _ _ pq pr qr => ?_⟩
  exact col_hit hc (fun e : p = a => hn q r (e ▸ pq) (e ▸ pr) qr) (fun e : q = a => hn p r (e ▸ orth_symm pq) (e ▸ qr) pr)
    (fun e : r = a => hn p q (e ▸ orth_symm pr) (e ▸ orth_symm qr) pq) pq pr qr

theorem removable_hor (hU : U ⊆ removable x v) : U ⊆ horizontal x v := fun _ h => (hU h).1.1
theorem not_mem_U (hx : IsRays x) (hU : U ⊆ removable x v) : v ∉ U := fun h => orth_irr hx v (removable_hor hU h)

/-- A horizontal ray outside `U`, with all its neighbours, is kept. -/
theorem neighbours_kept (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) (vh : Orth x v h) (hh : h ∉ U) :
    h ∈ kept x v U ∧ ∀ w, Orth x h w → w ∈ kept x v U := by
  have vU := not_mem_U hx hU
  -- mates of rays in a base with `h` are outside `U`
  have out : ∀ a b, Orth x h a → Orth x h b → Orth x a b → a ∉ U := by
    intro a b ha hb ab k
    by_cases bv : b = v
    · subst bv; exact (hU k).1.2 h vh (orth_symm ha)
    by_cases av : a = v
    · subst av; exact vU k
    exact (active_of hx vh ha hb ab av bv).2 (hU k).1.1
  have base : ∀ a b, Orth x h a → Orth x h b → Orth x a b → h ∈ kept x v U ∧ a ∈ kept x v U ∧ b ∈ kept x v U :=
    fun a b ha hb ab => triple_kept ha hb ab hh (out a b ha hb ab) (out b a hb ha (orth_symm ab))
  obtain ⟨a, b, ha, hb, ab⟩ := hc h
  refine ⟨(base a b ha hb ab).1, fun w hw => ?_⟩
  by_cases wv : w = v
  · subst wv; exact self_kept
  by_cases vw : Orth x v w
  · exact (base w v hw (orth_symm vh) (orth_symm vw)).2.1
  -- `w` is active; its base has no other horizontal ray than `h`
  obtain ⟨p, q, wp, wq, pq⟩ := hc w
  have ok : ∀ p q, Orth x w p → Orth x w q → Orth x p q → p ∉ U := by
    intro p q wp wq pq k
    exact hh (horizontal_unique hx ⟨wv, vw⟩ vh (hU k).1.1 hw (orth_symm wp) ▸ k)
  exact (triple_kept wp wq pq (fun k => vw (hU k).1.1) (ok p q wp wq pq) (ok q p wq wp (orth_symm pq))).1

/-- **The discarded rays**: `U` and the unmarked contacts of its members. -/
theorem kept_compl (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) (w : V) :
    w ∉ kept x v U ↔ w ∈ U ∨ ∃ h ∈ U, w ∈ contact x v h ∧ ¬Marked x v w := by
  have vU := not_mem_U hx hU
  constructor
  · intro hw
    by_contra hn
    push Not at hn
    obtain ⟨wU, hn⟩ := hn
    have wv : w ≠ v := by rintro rfl; exact hw self_kept
    by_cases vw : Orth x v w
    · exact hw (neighbours_kept hx hc hU vw wU).1
    obtain ⟨p, q, wp, wq, pq⟩ := hc w
    have ha : w ∈ active x v := ⟨wv, vw⟩
    by_cases hm : Marked x v w
    · obtain ⟨T, hT, hA, i, rfl⟩ := hm
      exact hw (Or.inr ⟨T, hT, fun i k => (hA i).2 (hU k).1.1, i, rfl⟩)
    have ok : ∀ p q, Orth x w p → Orth x w q → Orth x p q → p ∉ U := by
      intro p q wp wq pq k
      exact hm (hn p k ⟨ha, orth_symm wp⟩)
    exact hw (triple_kept wp wq pq wU (ok p q wp wq pq) (ok q p wq wp (orth_symm pq))).1
  · rintro (hw | ⟨h, hh, hw, hm⟩) k
    · exact kept_not vU k hw
    · rcases k with rfl | ⟨T, hT, hTU, i, rfl⟩
      · exact hw.1.1 rfl
      -- the base of `T i` is not untouched and does not contain `v`: it contains the horizontal ray of `T i`, which is `h`
      have hnv : ∀ j, T j ≠ v := by
        intro j e
        by_cases ij : j = i
        · subst ij; exact hw.1.1 e
        · exact hw.1.2 (e ▸ hT j i ij)
      have : ∃ j, Orth x v (T j) := by
        by_contra hn
        push Not at hn
        exact hm ⟨T, hT, fun j => ⟨hnv j, hn j⟩, i, rfl⟩
      obtain ⟨j, hj⟩ := this
      have ij : j ≠ i := by rintro rfl; exact hw.1.2 hj
      exact hTU j (horizontal_unique hx hw.1 hj (hU hh).1.1 (hT j i ij) hw.2 ▸ hh)

section count
variable [Fintype V]

/-- **`n' = n - c`.** -/
theorem kept_card (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) :
    (kept x v U).ncard + lostRays x v U = Fintype.card V := by
  classical
  have e : (kept x v U)ᶜ = U ∪ ⋃ h ∈ Finset.univ.filter (· ∈ U), {a | a ∈ contact x v h ∧ ¬Marked x v a} := by
    ext w
    rw [Set.mem_compl_iff, kept_compl hx hc hU]
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    rfl
  have h1 := Set.ncard_add_ncard_compl (kept x v U)
  rw [Nat.card_eq_fintype_card, e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)] at h1
  · have h2 : (⋃ h ∈ Finset.univ.filter (· ∈ U), {a | a ∈ contact x v h ∧ ¬Marked x v a}).ncard =
        ∑ h with h ∈ U, {a | a ∈ contact x v h ∧ ¬Marked x v a}.ncard := by
      have conv : ∀ s : Set V, s.ncard = s.toFinite.toFinset.card := fun s => Set.ncard_eq_toFinset_card s s.toFinite
      rw [Finset.sum_congr rfl fun h _ => conv _, ← Finset.card_biUnion, ← Set.ncard_coe_finset]
      · congr 1; ext w; simp
      · intro h hh k hk hne
        refine Finset.disjoint_left.2 fun a h1 h2 => hne ?_
        have h1 := ((Set.Finite.mem_toFinset _).1 h1).1
        have h2 := ((Set.Finite.mem_toFinset _).1 h2).1
        exact horizontal_unique hx h1.1 (hU (Finset.mem_filter.1 hh).2).1.1 (hU (Finset.mem_filter.1 hk).2).1.1 h1.2 h2.2
    unfold lostRays
    rw [h2] at h1
    convert h1
  · refine Set.disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨h, -, hw', -⟩ := Set.mem_iUnion₂.1 hw'
    exact hw'.1.2 (hU hw).1.1

/-- **`T' = T - b`.** -/
theorem kept_bases (hx : IsRays x) (hU : U ⊆ removable x v) :
    (basesIn x (kept x v U)).card + lostBases x v U = (Cutting.bases x).card := by
  classical
  obtain ⟨F, hF, hm⟩ := lostBases_eq hx (removable_hor hU)
  rw [← hF, ← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    rw [Finset.mem_union, mem_basesIn_kept (not_mem_U hx hU), hm, mem_bases]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ht
      by_cases k : ∃ h ∈ U, h ∈ t
      · refine Or.inr ⟨ht, fun hv => ?_, k⟩
        obtain ⟨h, hh, hht⟩ := k
        -- an unpaired ray is in no base with `v`
        have hne : h ≠ v := hor_ne hx (hU hh).1.1
        obtain ⟨d, hd⟩ : ∃ d, d ∈ (t.erase v).erase h := by
          apply Finset.card_pos.1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hht⟩), Finset.card_erase_of_mem hv, ht.card_eq]; norm_num
        simp only [Finset.mem_erase] at hd
        have o : ∀ {a b}, a ∈ t → b ∈ t → a ≠ b → Orth x a b := fun ha hb hab => (orthGraph_adj.1 (ht.isClique ha hb hab)).2
        exact (hU hh).1.2 d (o hv hd.2.2 (Ne.symm hd.2.1)) (o hht hd.2.2 (Ne.symm hd.1))
      · push Not at k
        exact Or.inl ⟨ht, fun a ha h => k a h ha⟩
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    rw [mem_basesIn_kept (not_mem_U hx hU)] at h1
    obtain ⟨-, -, h, hh, hht⟩ := (hm t).1 h2
    exact h1.2 h hht hh

omit [Fintype V] in
/-- **No surviving horizontal ray loses a neighbour.** -/
theorem kept_deg (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) (vh : Orth x v h) (hh : h ∉ U) :
    degIn x (kept x v U) h = (horizontal x h).ncard := by
  unfold degIn
  congr 1; ext w
  exact ⟨fun k => k.2, fun k => ⟨(neighbours_kept hx hc hU vh hh).2 w k, k⟩⟩

/-- **No surviving horizontal ray loses a base.** -/
theorem kept_mult (hx : IsRays x) (hc : Covered x) (hU : U ⊆ removable x v) (vh : Orth x v h) (hh : h ∉ U) :
    multIn x (kept x v U) h = (Cutting.through x h).card := by
  classical
  unfold multIn
  congr 1
  ext t
  rw [Finset.mem_filter, mem_basesIn, mem_through]
  refine ⟨fun k => ⟨k.1.1, k.2⟩, fun k => ⟨⟨k.1, fun a ha => ?_⟩, k.2⟩⟩
  obtain ⟨h1, h2⟩ := neighbours_kept hx hc hU vh hh
  by_cases e : a = h
  · exact e ▸ h1
  · exact h2 a (orthGraph_adj.1 (k.1.isClique k.2 ha (Ne.symm e))).2

omit [Fintype V] in
/-- A mate of `v` is outside `U`. -/
theorem mate_not (hU : U ⊆ removable x v) {a b : V} (vb : Orth x v b) (ab : Orth x a b) : a ∉ U :=
  fun h => (hU h).1.2 b vb ab

end count

end ClosedNeighbourhood
