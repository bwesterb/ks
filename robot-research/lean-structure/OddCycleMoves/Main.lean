import OddCycleMoves.Setup

/-! # The hand theorem of 107g -/

open scoped Classical
open SimpleGraph Finset

namespace OddCycleMoves

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-! ### Partners and moves in terms of labellings -/

/-- **A partner**: with the holes `x` and `v` there is a proper labelling with the class `C`; the other two labels are free. -/
def Partner (G : SimpleGraph V) (x : V) (C : Finset V) (v : V) : Prop := v ≠ x ∧ v ∉ C ∧ ∃ c j, Proper G {x, v} c ∧ cls {x, v} c j = C

/-- **A move** between two partners: such a labelling in which `w` is the only labelled neighbour of the hole `v` with its label; then `v` takes this label and `w` becomes the hole. -/
def MoveTo (G : SimpleGraph V) (x : V) (C : Finset V) (v w : V) : Prop := v ≠ x ∧ v ∉ C ∧ w ≠ x ∧ w ∉ C ∧ G.Adj v w ∧
  ∃ c j, Proper G {x, v} c ∧ cls {x, v} c j = C ∧ ∀ z, z ∉ ({x, v} : Finset V) → G.Adj v z → c z = c w → z = w

theorem fin3 : ∀ j s t : Fin 3, decide (s = j + 1) = decide (t = j + 1) → s ≠ j → t ≠ j → s = t := by decide
theorem add3 : (∀ j : Fin 3, j + 1 ≠ j) ∧ (∀ j : Fin 3, j + 2 ≠ j) ∧ ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
theorem cs3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

/-- Three labels from two: `j` on `C`. -/
noncomputable def lift (C : Finset V) (j : Fin 3) (c : V → Bool) (r : V) : Fin 3 := if r ∈ C then j else if c r then j + 1 else j + 2

theorem lift_proper {x v : V} {C : Finset V} (iC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) (j : Fin 3) {c : V → Bool} (o : Off (rem G (insert x C)) v c) : Proper G {x, v} (lift C j c) := by
  intro a b ha hb k
  simp only [mem_insert, mem_singleton, not_or] at ha hb
  have n1 : j ≠ j + 1 := by revert j; decide
  have n2 : j ≠ j + 2 := by revert j; decide
  have n3 : j + 1 ≠ j + 2 := by revert j; decide
  unfold lift
  by_cases aC : a ∈ C <;> by_cases bC : b ∈ C
  · exact absurd k (iC a aC b bC)
  · rw [if_pos aC, if_neg bC]; split_ifs <;> assumption
  · rw [if_neg aC, if_pos bC]; split_ifs <;> exact Ne.symm (by assumption)
  · rw [if_neg aC, if_neg bC]
    have := o a b ⟨k, by simp [ha.1, aC], by simp [hb.1, bC]⟩ ha.2 hb.2
    revert this
    cases c a <;> cases c b
    · simp
    · intro _; simpa using n3.symm
    · intro _; simpa using n3
    · simp

theorem lift_cls {x v : V} {C : Finset V} (xC : x ∉ C) (vC : v ∉ C) (j : Fin 3) (c : V → Bool) : cls {x, v} (lift C j c) j = C := by
  have n1 : j + 1 ≠ j := by revert j; decide
  have n2 : j + 2 ≠ j := by revert j; decide
  ext r
  simp only [cls, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or, lift]
  constructor
  · rintro ⟨-, h⟩
    by_contra k
    rw [if_neg k] at h; split_ifs at h
    exacts [n1 h, n2 h]
  · intro h
    exact ⟨⟨fun e => xC (e ▸ h), fun e => vC (e ▸ h)⟩, if_pos h⟩

/-- Two labels from three. -/
theorem lower {x v : V} {C : Finset V} {c : V → Fin 3} {j : Fin 3} (p : Proper G {x, v} c) (e : cls {x, v} c j = C) : Off (rem G (insert x C)) v fun r => decide (c r = j + 1) := by
  intro a b ⟨k, ha, hb⟩ av bv q
  simp only [mem_insert, not_or] at ha hb
  have na : a ∉ ({x, v} : Finset V) := by simp [ha.1, av]
  have nb : b ∉ ({x, v} : Finset V) := by simp [hb.1, bv]
  have ja : c a ≠ j := fun h => ha.2 (e ▸ mem_filter.2 ⟨mem_univ _, na, h⟩)
  have jb : c b ≠ j := fun h => hb.2 (e ▸ mem_filter.2 ⟨mem_univ _, nb, h⟩)
  exact p a b na nb k (fin3 j _ _ q ja jb)

theorem Mark.notMem {D : Finset V} (n : ¬Two (rem G D)) {v : V} (m : Mark (rem G D) v) : v ∉ D := by
  rw [two_iff] at n
  push Not at n
  obtain ⟨u, p, hp, odd⟩ := n
  obtain ⟨e, he, ve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).1 (m u p hp odd)
  induction e using Sym2.ind with
  | _ a b =>
    have ad : (rem G D).Adj a b := p.adj_of_mem_edges he
    rcases Sym2.mem_iff.1 ve with rfl | rfl
    exacts [ad.2.1, ad.2.2]

/-- **The partners are the common vertices of the odd cycles of `K = G - C - x`.** -/
theorem partner_iff {x v : V} {C : Finset V} (iC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) (xC : x ∉ C) (n : ¬Two (rem G (insert x C))) : Partner G x C v ↔ Mark (rem G (insert x C)) v := by
  constructor
  · rintro ⟨-, -, c, j, p, e⟩
    exact (mark_iff v).2 ⟨_, lower p e⟩
  · intro m
    have h := m.notMem n
    simp only [mem_insert, not_or] at h
    obtain ⟨c, o⟩ := (mark_iff v).1 m
    exact ⟨h.1, h.2, lift C 0 c, 0, lift_proper iC 0 o, lift_cls xC h.2 0 c⟩

/-- **The moves are their common edges.** -/
theorem move_iff {x v w : V} {C : Finset V} (iC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b) (xC : x ∉ C) (n : ¬Two (rem G (insert x C))) : MoveTo G x C v w ↔ Common (rem G (insert x C)) v w := by
  constructor
  · rintro ⟨vx, vC, wx, wC, a, c, j, p, e, f⟩
    have a' : (rem G (insert x C)).Adj v w := ⟨a, by simp [vx, vC], by simp [wx, wC]⟩
    refine (common_iff_free n a').2 ⟨_, lower p e, a', fun z k q => ?_⟩
    have hz := k.2.2
    simp only [mem_insert, not_or] at hz
    have nz : z ∉ ({x, v} : Finset V) := by simp [hz.1, k.1.ne.symm]
    have nw : w ∉ ({x, v} : Finset V) := by simp [wx, a.ne.symm]
    refine f z nz k.1 ?_
    have jz : c z ≠ j := fun h => hz.2 (e ▸ mem_filter.2 ⟨mem_univ _, nz, h⟩)
    have jw : c w ≠ j := fun h => wC (e ▸ mem_filter.2 ⟨mem_univ _, nw, h⟩)
    exact fin3 j _ _ q jz jw
  · intro h
    have a := h.1
    obtain ⟨c, o, f⟩ := (common_iff_free n a).1 h
    have hv := a.2.1; have hw := a.2.2
    simp only [mem_insert, not_or] at hv hw
    refine ⟨hv.1, hv.2, hw.1, hw.2, a.1, lift C 0 c, 0, lift_proper iC 0 o, lift_cls xC hv.2 0 c, fun z hz k e => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hz
    unfold lift at e
    rw [if_neg hw.2] at e
    by_cases zC : z ∈ C
    · rw [if_pos zC] at e; revert e; cases c w <;> simp
    · rw [if_neg zC] at e
      refine f.2 z ⟨k, by simp [hv.1, hv.2], by simp [hz.1, zC]⟩ ?_
      revert e; cases c w <;> cases c z <;> simp

/-! ### The two cases of section 2 -/

/-- What section 2 gives: `b` bases are met twice by `D`, the others once. -/
structure Good (G : SimpleGraph V) (B : Finset (Finset V)) (D : Finset V) (b : ℕ) : Prop where
  odd : ¬Two (rem G D)
  two : ∀ v, Mark (rem G D) v → mul B v = 2
  opp : ∀ v, Mark (rem G D) v → Opposite G B D v
  meets : ∀ t ∈ B, 1 ≤ #(t ∩ D)
  total : ∑ t ∈ B, #(t ∩ D) = #B + b

theorem Sys.pair (S : Sys G B) {D t : Finset V} (ht : t ∈ B) (e : #(t ∩ D) = 1) {v : V} (vt : v ∈ t) (vD : v ∉ D) : ∃ a ∈ t, a ∉ D ∧ a ≠ v ∧ ∀ r ∈ t, r ∉ D → r = v ∨ r = a := by
  have c := card_sdiff_add_card_inter t D
  rw [(S.clique t ht).1, e] at c
  have h : #((t \ D).erase v) = 1 := by rw [card_erase_of_mem (mem_sdiff.2 ⟨vt, vD⟩)]; omega
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  have ma := mem_erase.1 (ha ▸ mem_singleton_self a)
  have ma' := mem_sdiff.1 ma.2
  refine ⟨a, ma'.1, ma'.2, ma.1, fun r rt rD => ?_⟩
  by_cases k : r = v
  · exact Or.inl k
  · exact Or.inr (mem_singleton.1 (ha ▸ mem_erase.2 ⟨k, mem_sdiff.2 ⟨rt, rD⟩⟩))

theorem Exact.not_two (S : Sys G B) {D : Finset V} (e : Exact B D) : ¬Two (rem G D) := by
  rintro ⟨c, h⟩
  refine S.none ⟨univ.filter fun r => r ∉ D ∧ c r = true, fun v hv w hw a => ?_, fun t ht => ?_⟩
  · have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
    exact h v w ⟨a, hv.1, hw.1⟩ (hv.2.trans hw.2.symm)
  · have c0 := card_sdiff_add_card_inter t D
    rw [(S.clique t ht).1, e t ht] at c0
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #(t \ D))
    have hv := mem_sdiff.1 hv
    obtain ⟨a, at', aD, av, -⟩ := S.pair ht (e t ht) hv.1 hv.2
    have := h v a ⟨(S.clique t ht).2 v hv.1 a at' av.symm, hv.2, aD⟩
    cases q : c v
    · exact ⟨a, mem_filter.2 ⟨mem_univ _, aD, by rw [q] at this; revert this; cases c a <;> simp⟩, at'⟩
    · exact ⟨v, mem_filter.2 ⟨mem_univ _, hv.2, q⟩, hv.1⟩

/-- **Any exact transversal, any multiplicities**: every mark has two required neighbours on opposite sides of one component; so it is in at least two bases. -/
theorem Exact.opposite (S : Sys G B) {D : Finset V} (e : Exact B D) {v : V} (m : Mark (rem G D) v) : Opposite G B D v := by
  obtain ⟨c, o⟩ := (mark_iff v).1 m
  refine opposite_of D o ?_
  rintro ⟨c', o', h⟩
  have vD := m.notMem (e.not_two S)
  refine S.none ⟨univ.filter fun r => r ∉ D ∧ r ≠ v ∧ c' r = true, fun a ha b hb k => ?_, fun t ht => ?_⟩
  · have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
    exact o' a b ⟨k, ha.1, hb.1⟩ ha.2.1 hb.2.1 (ha.2.2.trans hb.2.2.symm)
  · by_cases vt : v ∈ t
    · obtain ⟨a, at', aD, av, -⟩ := S.pair ht (e t ht) vt vD
      exact ⟨a, mem_filter.2 ⟨mem_univ _, aD, av, h a (mem_filter.2 ⟨mem_univ _, aD, av, t, ht, vt, at'⟩)⟩, at'⟩
    · have c0 := card_sdiff_add_card_inter t D
      rw [(S.clique t ht).1, e t ht] at c0
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #(t \ D))
      have hu := mem_sdiff.1 hu
      obtain ⟨a, at', aD, au, -⟩ := S.pair ht (e t ht) hu.1 hu.2
      have nu : u ≠ v := fun q => vt (q ▸ hu.1)
      have na : a ≠ v := fun q => vt (q ▸ at')
      have := o' u a ⟨(S.clique t ht).2 u hu.1 a at' au.symm, hu.2, aD⟩ nu na
      cases q : c' u
      · exact ⟨a, mem_filter.2 ⟨mem_univ _, aD, na, by rw [q] at this; revert this; cases c' a <;> simp⟩, at'⟩
      · exact ⟨u, mem_filter.2 ⟨mem_univ _, hu.2, nu, q⟩, hu.1⟩

theorem Exact.shared (S : Sys G B) {D : Finset V} (e : Exact B D) {v : V} (m : Mark (rem G D) v) : 2 ≤ mul B v := by
  have vD := m.notMem (e.not_two S)
  obtain ⟨a, ha, b, hb, p, hp, odd⟩ := e.opposite S m
  have ab : a ≠ b := by
    rintro rfl
    obtain ⟨c, o⟩ := (mark_iff v).1 m
    have := o.parity p hp
    rw [if_pos rfl] at this; rw [Nat.odd_iff] at odd; omega
  obtain ⟨aD, av, s, hs, vs, as⟩ := (mem_filter.1 ha).2
  obtain ⟨bD, bv, t, ht, vt, bt⟩ := (mem_filter.1 hb).2
  refine one_lt_card.2 ⟨s, mem_filter.2 ⟨hs, vs⟩, t, mem_filter.2 ⟨ht, vt⟩, fun q => ?_⟩
  subst q
  obtain ⟨z, -, -, -, h⟩ := S.pair hs (e s hs) vs vD
  exact ab (((h a as aD).resolve_left av).trans ((h b bt bD).resolve_left bv).symm)

theorem Exact.good (S : Sys G B) (fl : Flat B) {D : Finset V} (e : Exact B D) : Good G B D 0 where
  odd := e.not_two S
  two v m := le_antisymm (fl v) (e.shared S m)
  opp v m := e.opposite S m
  meets t ht := (e t ht).ge
  total := by rw [sum_congr rfl e, sum_const, smul_eq_mul, mul_one, add_zero]

/-- In case 2 both holes are shared. -/
theorem shared_holes (S : Sys G B) (fl : Flat B) {x y : V} (xy : x ≠ y) {c : V → Fin 3} (p : Proper G {x, y} c) (no : ∀ h ∈ ({x, y} : Finset V), ∀ j, ¬Exact B (insert h (cls {x, y} c j))) :
    mul B x = 2 ∧ mul B y = 2 := by
  have f := S.failures p
  rw [sum_pair xy, Fin.sum_univ_three] at f
  have f0 := S.fails p 0; have f1 := S.fails p 1; have f2 := S.fails p 2
  have hx := fl x; have hy := fl y
  have key : ∀ h ∈ ({x, y} : Finset V), mul B h = 1 → mul B x + mul B y ≤ 3 → False := by
    intro h hh h1 le
    obtain ⟨t, et⟩ := card_eq_one.1 h1
    have ht := mem_filter.1 (et ▸ mem_singleton_self t)
    -- some label fails at the base of the hole
    have : ∃ j, t ∈ bad B {x, y} c j := by
      by_contra k
      push Not at k
      have all : ∀ j, ∃ r ∈ t, r ≠ h ∧ c r = j := fun j => by
        by_contra q
        push Not at q
        refine k j (mem_filter.2 ⟨ht.1, fun r rt rH e => q r rt (fun e' => rH (e' ▸ hh)) e⟩)
      have sub : (univ : Finset (Fin 3)) ⊆ (t.erase h).image c := fun j _ => by
        obtain ⟨r, rt, rh, e⟩ := all j; exact mem_image.2 ⟨r, mem_erase.2 ⟨rh, rt⟩, e⟩
      have := (card_le_card sub).trans card_image_le
      rw [card_univ, Fintype.card_fin, card_erase_of_mem ht.2, (S.clique t ht.1).1] at this; omega
    obtain ⟨j, hj⟩ := this
    have one : #(bad B {x, y} c j) = 1 := by
      rcases cs3 j with rfl | rfl | rfl <;> omega
    refine no h hh j (S.exact p hh ?_)
    obtain ⟨s, es⟩ := card_eq_one.1 one
    have : t = s := mem_singleton.1 (es ▸ hj)
    rw [es, et, this]
  constructor
  · by_contra k
    exact key x (by simp) (by omega) (by omega)
  · by_contra k
    exact key y (by simp) (by omega) (by omega)

/-- **Case 2 of section 2**: no labelling with two holes gives an exact transversal. -/
theorem case_two (S : Sys G B) (fl : Flat B) (no : ∀ x y c, x ≠ y → Proper G {x, y} c → ∀ h ∈ ({x, y} : Finset V), ∀ j, ¬Exact B (insert h (cls {x, y} c j)))
    {x y : V} (xy : x ≠ y) {c : V → Fin 3} (p : Proper G {x, y} c) {j : Fin 3} {t₀ : Finset V} (b0 : bad B {x, y} c j = {t₀}) (x0 : x ∈ t₀) :
    Good G B (insert x (cls {x, y} c j)) 1 := by
  set C := cls {x, y} c j with hC
  have xC : x ∉ C := notMem_cls (by simp)
  have iC : ∀ a ∈ C, ∀ b ∈ C, ¬G.Adj a b := fun a ha b hb k => by
    have ha := (mem_filter.1 ha).2; have hb := (mem_filter.1 hb).2
    exact p a b ha.1 hb.1 k (ha.2.trans hb.2.symm)
  have m0 := mem_filter.1 (b0 ▸ mem_singleton_self t₀ : t₀ ∈ bad B {x, y} c j)
  have cC : ∀ t ∈ B, #(t ∩ C) = if t = t₀ then 0 else 1 := fun t ht => by
    rw [hC, S.class_inter p j ht, b0]; simp only [mem_singleton]
  have x2 := (shared_holes S fl xy p (no x y c xy p)).1
  -- the other base at `x`
  obtain ⟨t₁, h1, x1, n1, only⟩ : ∃ t₁ ∈ B, x ∈ t₁ ∧ t₁ ≠ t₀ ∧ ∀ t ∈ B, x ∈ t → t = t₀ ∨ t = t₁ := by
    have h : #({t ∈ B | x ∈ t}.erase t₀) = 1 := by rw [card_erase_of_mem (mem_filter.2 ⟨m0.1, x0⟩)]; change mul B x - 1 = 1; omega
    obtain ⟨t₁, e⟩ := card_eq_one.1 h
    have m := mem_erase.1 (e ▸ mem_singleton_self t₁)
    have m' := mem_filter.1 m.2
    refine ⟨t₁, m'.1, m'.2, m.1, fun t ht xt => ?_⟩
    by_cases k : t = t₀
    · exact Or.inl k
    · exact Or.inr (mem_singleton.1 (e ▸ mem_erase.2 ⟨k, mem_filter.2 ⟨ht, xt⟩⟩))
  have cD : ∀ t ∈ B, #(t ∩ insert x C) = if t = t₁ then 2 else 1 := fun t ht => by
    rw [inter_insert' xC, cC t ht]
    by_cases k0 : t = t₀
    · subst k0; rw [if_pos x0, if_pos rfl, if_neg n1.symm]
    · by_cases k1 : t = t₁
      · subst k1; rw [if_pos x1, if_neg k0, if_pos rfl]
      · rw [if_neg fun k => (only t ht k).elim k0 k1, if_neg k0, if_neg k1]
  have D1 : ∀ t ∈ B, t ≠ t₁ → #(t ∩ insert x C) = 1 := fun t ht n => by rw [cD t ht, if_neg n]
  have n2 : ¬Two (rem G (insert x C)) := by
    rintro ⟨d, h⟩
    have c1 := card_sdiff_add_card_inter t₁ (insert x C)
    rw [(S.clique t₁ h1).1, cD t₁ h1, if_pos rfl] at c1
    obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < #(t₁ \ insert x C))
    have hs := mem_sdiff.1 hs
    refine S.none ⟨univ.filter fun r => r ∉ insert x C ∧ d r = d s, fun v hv w hw a => ?_, fun t ht => ?_⟩
    · have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
      exact h v w ⟨a, hv.1, hw.1⟩ (hv.2.trans hw.2.symm)
    · by_cases k : t = t₁
      · exact ⟨s, mem_filter.2 ⟨mem_univ _, hs.2, rfl⟩, k ▸ hs.1⟩
      · have c0 := card_sdiff_add_card_inter t (insert x C)
        rw [(S.clique t ht).1, D1 t ht k] at c0
        obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #(t \ insert x C))
        have hv := mem_sdiff.1 hv
        obtain ⟨a, at', aD, av, -⟩ := S.pair ht (D1 t ht k) hv.1 hv.2
        have := h v a ⟨(S.clique t ht).2 v hv.1 a at' av.symm, hv.2, aD⟩
        by_cases q : d v = d s
        · exact ⟨v, mem_filter.2 ⟨mem_univ _, hv.2, q⟩, hv.1⟩
        · exact ⟨a, mem_filter.2 ⟨mem_univ _, aD, by revert this q; cases d a <;> cases d v <;> cases d s <;> simp⟩, at'⟩
  -- a labelling for every partner, and its failures
  have lab : ∀ v, v ∉ insert x C → ∀ d, Off (rem G (insert x C)) v d → x ≠ v ∧ Proper G {x, v} (lift C j d) ∧ bad B {x, v} (lift C j d) j = {t₀} ∧
      mul B v = 2 ∧ ∑ i, #(bad B {x, v} (lift C j d) i) = 4 := by
    intro v vD d o
    simp only [mem_insert, not_or] at vD
    have p' := lift_proper iC j o
    have xv : x ≠ v := fun e => vD.1 e.symm
    have sh := shared_holes S fl xv p' (no x v _ xv p')
    refine ⟨xv, p', ?_, sh.2, by rw [S.failures p', sum_pair xv, sh.1, sh.2]⟩
    ext t
    rw [mem_singleton]
    constructor
    · intro h
      have ht := (mem_filter.1 h).1
      have := S.class_inter p' j ht
      rw [lift_cls xC vD.2, cC t ht, if_pos h] at this
      by_contra k; rw [if_neg k] at this; exact one_ne_zero this
    · rintro rfl
      by_contra h
      have := S.class_inter p' j m0.1
      rw [lift_cls xC vD.2, cC t m0.1, if_neg h, if_pos rfl] at this
      exact zero_ne_one this
  have two : ∀ v, Mark (rem G (insert x C)) v → mul B v = 2 := fun v m => by
    obtain ⟨d, o⟩ := (mark_iff v).1 m; exact (lab v (m.notMem n2) d o).2.2.2.1
  -- if one label fails at both bases of the partner, there is an exact transversal
  have stop : ∀ v, v ∉ insert x C → ∀ d, Off (rem G (insert x C)) v d → ∀ k, k ≠ j → (∀ t ∈ B, v ∈ t → t ∈ bad B {x, v} (lift C j d) k) → False := by
    intro v vD d o k kj h
    obtain ⟨xv, p', bj, v2, tot⟩ := lab v vD d o
    refine no x v _ xv p' v (by simp) k (S.exact p' (by simp) ?_)
    have sub : {t ∈ B | v ∈ t} ⊆ bad B {x, v} (lift C j d) k := fun t ht => h t (mem_filter.1 ht).1 (mem_filter.1 ht).2
    refine (eq_of_subset_of_card_le sub ?_).symm
    change _ ≤ mul B v
    have f0 := S.fails p' 0; have f1 := S.fails p' 1; have f2 := S.fails p' 2
    have cj : #(bad B {x, v} (lift C j d) j) = 1 := by rw [bj, card_singleton]
    rw [Fin.sum_univ_three] at tot
    rw [v2]
    have cs : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cs j with rfl | rfl | rfl <;> rcases cs k with rfl | rfl | rfl <;> first | exact absurd rfl kj | omega
  refine ⟨n2, two, fun v m => ?_, fun t ht => by rw [cD t ht]; split_ifs <;> norm_num, ?_⟩
  · have vD := m.notMem n2
    have vD' := vD
    simp only [mem_insert, not_or] at vD'
    obtain ⟨d, o⟩ := (mark_iff v).1 m
    have j1 : j + 1 ≠ j := add3.1 j
    have j2 : j + 2 ≠ j := add3.2.1 j
    have j12 : j + 1 ≠ j + 2 := add3.2.2 j
    -- the partner is not in the doubly met base
    have v1 : v ∉ t₁ := by
      intro v1
      obtain ⟨xv, p', bj, v2, tot⟩ := lab v vD d o
      have c1 := cC t₁ h1
      rw [if_neg n1] at c1
      obtain ⟨r, er⟩ := card_eq_one.1 c1
      have hr := mem_inter.1 (er ▸ mem_singleton_self r)
      have mem1 : ∀ s ∈ t₁, s ∉ ({x, v} : Finset V) → s ∈ C := by
        intro s hs hn
        simp only [mem_insert, mem_singleton, not_or] at hn
        have rx : r ≠ x := fun e => xC (e ▸ hr.2)
        have rv : r ≠ v := fun e => vD'.2 (e ▸ hr.2)
        have sub : {x, v, r} ⊆ t₁ := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          exacts [x1, v1, hr.1]
        have e := eq_of_subset_of_card_le sub (by rw [(S.clique t₁ h1).1, card_eq_three.2 ⟨x, v, r, xv, rx.symm, rv.symm, rfl⟩])
        rw [← e] at hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with h | h | h
        exacts [absurd h hn.1, absurd h hn.2, h ▸ hr.2]
      have bad1 : ∀ k, k ≠ j → t₁ ∈ bad B {x, v} (lift C j d) k := fun k kj => mem_filter.2 ⟨h1, fun s hs hn e => by
        unfold lift at e; rw [if_pos (mem1 s hs hn)] at e; exact kj e.symm⟩
      -- the other base at the partner
      obtain ⟨t₂, h2, v22, n12, only2⟩ : ∃ t₂ ∈ B, v ∈ t₂ ∧ t₂ ≠ t₁ ∧ ∀ t ∈ B, v ∈ t → t = t₁ ∨ t = t₂ := by
        have h : #({t ∈ B | v ∈ t}.erase t₁) = 1 := by rw [card_erase_of_mem (mem_filter.2 ⟨h1, v1⟩)]; change mul B v - 1 = 1; omega
        obtain ⟨t₂, e⟩ := card_eq_one.1 h
        have m := mem_erase.1 (e ▸ mem_singleton_self t₂)
        have m' := mem_filter.1 m.2
        refine ⟨t₂, m'.1, m'.2, m.1, fun t ht vt => ?_⟩
        by_cases k : t = t₁
        · exact Or.inl k
        · exact Or.inr (mem_singleton.1 (e ▸ mem_erase.2 ⟨k, mem_filter.2 ⟨ht, vt⟩⟩))
      have n02 : t₂ ≠ t₀ := fun e => n1 (S.eq h1 m0.1 xv x1 v1 x0 (e ▸ v22))
      -- a label other than `j` fails there
      have : ∃ k, k ≠ j ∧ t₂ ∈ bad B {x, v} (lift C j d) k := by
        by_contra q
        push Not at q
        have all : ∀ k, ∃ r ∈ t₂, r ≠ v ∧ lift C j d r = k := fun k => by
          by_contra z
          push Not at z
          have hb : t₂ ∈ bad B {x, v} (lift C j d) k := mem_filter.2 ⟨h2, fun r rt rH e => z r rt (fun e' => rH (by simp [e'])) e⟩
          by_cases kj : k = j
          · rw [kj, bj] at hb; exact n02 (mem_singleton.1 hb)
          · exact q k kj hb
        have sub : (univ : Finset (Fin 3)) ⊆ (t₂.erase v).image (lift C j d) := fun k _ => by
          obtain ⟨r, rt, rh, e⟩ := all k; exact mem_image.2 ⟨r, mem_erase.2 ⟨rh, rt⟩, e⟩
        have := (card_le_card sub).trans card_image_le
        rw [card_univ, Fintype.card_fin, card_erase_of_mem v22, (S.clique t₂ h2).1] at this; omega
      obtain ⟨k, kj, hk⟩ := this
      exact stop v vD d o k kj fun t ht vt => by
        rcases only2 t ht vt with rfl | rfl
        exacts [bad1 k kj, hk]
    refine opposite_of _ o ?_
    rintro ⟨d', o', h⟩
    refine stop v vD d' o' (j + 2) j2 fun t ht vt => mem_filter.2 ⟨ht, fun r rt rH e => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at rH
    unfold lift at e
    by_cases rC : r ∈ C
    · rw [if_pos rC] at e; exact j2 e.symm
    · rw [if_neg rC, h r (mem_filter.2 ⟨mem_univ _, by simp [rH.1, rC], rH.2, t, ht, vt, rt⟩)] at e
      exact j12 (by simpa using e)
  · rw [sum_congr rfl cD, show (fun t => if t = t₁ then 2 else 1) = fun t => 1 + if t = t₁ then 1 else 0 from funext fun t => by split_ifs <;> rfl]
    rw [sum_add_distrib, sum_ite_eq' B t₁, if_pos h1, sum_const, smul_eq_mul, mul_one]

/-! ### Counting, and the theorem -/

/-- **(2)**: `|K| + ℓ ≤ 2 T - b`. -/
theorem Good.count (S : Sys G B) {D : Finset V} {b : ℕ} (g : Good G B D b) : #(univ \ D) + #{v | Mark (rem G D) v} + b ≤ 2 * #B := by
  have e : ∑ v ∈ univ \ D, mul B v + (#B + b) = 3 * #B := by
    rw [sum_mul, ← g.total, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht => ?_
    rw [show t ∩ (univ \ D) = t \ D by ext; simp, card_sdiff_add_card_inter, (S.clique t ht).1]
  have le : ∑ v ∈ univ \ D, (1 + if Mark (rem G D) v then 1 else 0) ≤ ∑ v ∈ univ \ D, mul B v := by
    refine sum_le_sum fun v _ => ?_
    split_ifs with m
    · rw [g.two v m]
    · obtain ⟨t, ht, vt⟩ := S.covered v
      exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter] at le
  have : (univ \ D).filter (fun v => Mark (rem G D) v) = (univ.filter fun v => Mark (rem G D) v) := by
    ext v; simp only [mem_filter, mem_sdiff, mem_univ, true_and, and_iff_right_iff_imp]; exact fun m => m.notMem g.odd
  rw [this] at le
  omega

theorem Good.girth (S : Sys G B) {D : Finset V} {b : ℕ} (g : Good G B D b) : Girth (rem G D) where
  tri a b c h1 h2 h3 := by
    obtain ⟨t, ht, a1, b1, c1⟩ := S.all a b c h1.1 h2.1 h3.1
    obtain ⟨r, hr⟩ := card_pos.1 (g.meets t ht)
    have hr := mem_inter.1 hr
    have e := eq_of_subset_of_card_le (s := {a, b, c}) (t := t) (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption) (by rw [(S.clique t ht).1, card_eq_three.2 ⟨a, b, c, h1.1.ne, h3.1.ne, h2.1.ne, rfl⟩])
    have q := hr.1
    rw [← e] at q
    simp only [mem_insert, mem_singleton] at q
    rcases q with rfl | rfl | rfl
    exacts [h1.2.1 hr.2, h1.2.2 hr.2, h2.2.2 hr.2]
  sq a b c d h1 h2 k1 k2 k3 k4 := S.sq a b c d h1 h2 k1.1 k2.1 k3.1 k4.1

/-- **The conclusion of the hand theorem** for `D = C ∪ {x}`: `K` is not bipartite; all partners are in two bases, and every move is on an edge of a base; the partners and moves are an odd
cycle, or a disjoint union of `g` paths, and `ℓ + 2 g + b / 2 ≤ T`. -/
structure Outcome (G : SimpleGraph V) (B : Finset (Finset V)) (D : Finset V) (b : ℕ) : Prop where
  odd : ¬Two (rem G D)
  shared : ∀ v, Mark (rem G D) v → mul B v = 2
  base : ∀ v w, Common (rem G D) v w → ∃ t ∈ B, v ∈ t ∧ w ∈ t
  form : ((∃ n f, Ring (rem G D) n f ∧ (∀ v, Mark (rem G D) v ↔ ∃ i < n, f i = v) ∧ ∀ v w, Common (rem G D) v w ↔ ∃ i < n, s(f i, f (i + 1)) = s(v, w)) ∧
      2 * #{v | Mark (rem G D) v} + b ≤ 2 * #B) ∨
    ((moves (rem G D)).IsAcyclic ∧ (∀ v, (moves (rem G D)).degree v ≤ 2) ∧
      2 * #{v | Mark (rem G D) v} + 4 * Fintype.card (moves (rem G D)).ConnectedComponent + b ≤ 2 * #B)

theorem Good.outcome (S : Sys G B) {D : Finset V} {b : ℕ} (g : Good G B D b) (m : ∃ v, Mark (rem G D) v) : Outcome G B D b := by
  have c := g.count S
  refine ⟨g.odd, g.two, fun v w h => (g.opp v h.mark).common S (h.mark.notMem g.odd) h, ?_⟩
  rcases shape_le (g.girth S) g.odd m (univ \ D) (fun v w a => mem_sdiff.2 ⟨mem_univ _, a.2.1⟩) with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, h2, by omega⟩

/-- **The hand theorem of 107g.**  In a flat system with a proper labelling off two holes there are such a labelling, a hole `x` and a class `C` of it for which the conclusion holds;
with `b = 0` if some choice gives an exact transversal, otherwise with `b = 1`. -/
theorem main (S : Sys G B) (fl : Flat B) (h : ∃ x y c, x ≠ y ∧ Proper G {x, y} c) :
    ∃ x y c j b, x ≠ y ∧ Proper G {x, y} c ∧ b ≤ 1 ∧ (b = 0 → Exact B (insert x (cls {x, y} c j))) ∧ Partner G x (cls {x, y} c j) y ∧ Outcome G B (insert x (cls {x, y} c j)) b := by
  have sw : ∀ x y : V, ({x, y} : Finset V) = {y, x} := fun x y => pair_comm x y
  have my : ∀ x y c j, x ≠ y → Proper G {x, y} c → Partner G x (cls {x, y} c j) y := fun x y c j xy p => ⟨xy.symm, notMem_cls (by simp), c, j, p, rfl⟩
  have mk : ∀ x y c j, x ≠ y → Proper G {x, y} c → Mark (rem G (insert x (cls {x, y} c j))) y := fun x y c j xy p => (mark_iff y).2 ⟨_, lower p rfl⟩
  by_cases no : ∀ x y c, x ≠ y → Proper G {x, y} c → ∀ h ∈ ({x, y} : Finset V), ∀ j, ¬Exact B (insert h (cls {x, y} c j))
  · obtain ⟨x, y, c, xy, p⟩ := h
    have sh := shared_holes S fl xy p (no x y c xy p)
    have f := S.failures p
    rw [sum_pair xy, sh.1, sh.2, Fin.sum_univ_three] at f
    have f0 := S.fails p 0; have f1 := S.fails p 1; have f2 := S.fails p 2
    obtain ⟨j, hj⟩ : ∃ j, #(bad B {x, y} c j) = 1 := by
      by_contra k
      push Not at k
      have := k 0; have := k 1; have := k 2; omega
    obtain ⟨t₀, e⟩ := card_eq_one.1 hj
    have m0 := mem_filter.1 (e ▸ mem_singleton_self t₀ : t₀ ∈ bad B {x, y} c j)
    -- a base without a hole has all three labels
    have hole : x ∈ t₀ ∨ y ∈ t₀ := by
      by_contra k
      rw [not_or] at k
      have inj : #(t₀.image c) = 3 := by
        rw [card_image_of_injOn fun r hr s hs q => ?_, (S.clique t₀ m0.1).1]
        by_contra n
        have nh : ∀ r ∈ t₀, r ∉ ({x, y} : Finset V) := fun r hr q => by
          simp only [mem_insert, mem_singleton] at q
          rcases q with rfl | rfl
          exacts [k.1 hr, k.2 hr]
        exact p r s (nh r hr) (nh s hs) ((S.clique t₀ m0.1).2 r hr s hs n) q
      have all : t₀.image c = univ := eq_univ_of_card _ (by rw [inj, Fintype.card_fin])
      obtain ⟨r, hr, q⟩ := mem_image.1 (all ▸ mem_univ j)
      refine m0.2 r hr (fun z => ?_) q
      simp only [mem_insert, mem_singleton] at z
      rcases z with rfl | rfl
      exacts [k.1 hr, k.2 hr]
    rcases hole with h0 | h0
    · exact ⟨x, y, c, j, 1, xy, p, le_rfl, fun q => absurd q one_ne_zero, my x y c j xy p, (case_two S fl no xy p e h0).outcome S ⟨y, mk x y c j xy p⟩⟩
    · rw [sw x y] at p e
      exact ⟨y, x, c, j, 1, xy.symm, p, le_rfl, fun q => absurd q one_ne_zero, my y x c j xy.symm p, (case_two S fl no xy.symm p e h0).outcome S ⟨x, mk y x c j xy.symm p⟩⟩
  · push Not at no
    obtain ⟨x, y, c, xy, p, h, hh, j, e⟩ := no
    simp only [mem_insert, mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact ⟨h, y, c, j, 0, xy, p, zero_le_one, fun _ => e, my h y c j xy p, (e.good S fl).outcome S ⟨y, mk h y c j xy p⟩⟩
    · rw [sw x h] at p e
      exact ⟨h, x, c, j, 0, xy.symm, p, zero_le_one, fun _ => e, my h x c j xy.symm p, (e.good S fl).outcome S ⟨x, mk h x c j xy.symm p⟩⟩

/-- **With thirteen bases** there are at most four paths, and four paths need four or five partners. -/
theorem thirteen {ℓ g b : ℕ} (h : 2 * ℓ + 4 * g + b ≤ 2 * 13) (gl : g ≤ ℓ) : g ≤ 4 ∧ (g = 4 → ℓ = 4 ∨ ℓ = 5) := by omega

end OddCycleMoves
