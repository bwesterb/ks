import InternalRays.Statement
import LooseFull.Family
import ExtraPairThirty.Main

/-! # The theorem of 094d -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together triangle)
open CommonMate (Extra)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat)
open NineOff (OnAxis avoid)
open EightOffFrame (off side)
open QuadrantSwitches (untouched allBases mem_untouched)
open ExtraPairThirty (sideAt one_plane)

namespace InternalRays

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

/-- In a base of degree two a ray in two bases has another such ray beside it. -/
theorem mate (h : Flat x) (i : Internal x u) {B : Finset V} (hB : B ∈ bases (orthGraph x)) (uB : u ∈ B) : ∃ p ∈ B, p ≠ u ∧ mul (orthGraph x) p = 2 := by
  have d := i.2 ⟨B, hB⟩ uB
  rw [h.degree] at d
  obtain ⟨p, hp, n⟩ := Finset.exists_mem_ne (by rw [d]; norm_num : 1 < (B.filter fun v => mul (orthGraph x) v = 2).card) u
  exact ⟨p, (Finset.mem_filter.1 hp).1, n, (Finset.mem_filter.1 hp).2⟩

/-- **Two sides at each internal ray of an extra pair**: the other bases of its two mates. -/
theorem two_sides (h : Flat x) (a : Extra (orthGraph x) u v) (i : Internal x u) : 2 ≤ (side x {u, v} u).card := by
  have hG := h.thin
  have put : ∀ B ∈ bases (orthGraph x), u ∈ B → ∃ p ∈ B, p ≠ u ∧ ∃ t ∈ side x {u, v} u, p ∈ t := by
    intro B hB uB
    obtain ⟨p, pB, n, p2⟩ := mate h i hB uB
    obtain ⟨t, ht, pt, ne, -⟩ := LooseFull.other p2 hB pB
    have up := LooseFull.base_adj hB uB pB n.symm
    refine ⟨p, pB, n, t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, fun w hw wt => ?_⟩, p, pt, up⟩, pt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ne (LooseFull.base_eq hG ht hB n pt wt pB uB)
    · by_cases pw : p = w
      · exact a.2 ⟨B, hB, uB, pw ▸ pB⟩
      · exact a.2 ⟨_, triangle a.1 up (LooseFull.base_adj ht wt pt (Ne.symm pw)), by simp, by simp⟩
  have c := i.1
  rw [LooseFull.mul_eq] at c
  obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 c
  have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
  have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  obtain ⟨p, pA, pu, t, ht, pt⟩ := put A mA.1 mA.2
  obtain ⟨q, qB, qu, s, hs, qs⟩ := put B mB.1 mB.2
  refine Finset.one_lt_card.2 ⟨t, ht, s, hs, fun ts => ?_⟩
  subst ts
  have pq : p ≠ q := fun k => AB (LooseFull.base_eq hG mA.1 mB.1 pu pA mA.2 (k ▸ qB) mB.2)
  have tt := Finset.mem_filter.1 (Finset.mem_filter.1 ht).1
  exact tt.2 u (by simp) (LooseFull.mem_of_two hG tt.1 pt qs pq (LooseFull.base_adj mA.1 pA mA.2 pu) (LooseFull.base_adj mB.1 qB mB.2 qu))

theorem sides_of (P : SixUntouched.EveryPlane) (A2 : LooseFull.AtMostTwoLoose) (hc : RayCritical x) (fl : Flat x) (nf : NoFull x) (a : Extra (orthGraph x) u v)
    (iu : Internal x u) (iv : Internal x v) : ∃ s₁ s₂ s₃, Sides x u v s₁ s₂ s₃ ∧ 2 ≤ s₁ ∧ s₁ ≤ 3 ∧ 2 ≤ s₂ ∧ s₂ ≤ 3 ∧ s₁ + s₂ + s₃ ≤ 5 := by
  have h := hc.ks
  have hN : Fintype.card V ≤ 30 := by rw [fl.order]; norm_num
  have hT : NineOff.numB x = 13 := fl.thirteen
  have mu := iu.1; have mv := iv.1
  have a' := NineOff.Extra.symm a
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  have A := EightOffFrame.axes_extra a
  have c9 : (off x {u, v}).card = 9 := by
    have ce := NineOff.count_extra a
    rw [← EightOffFrame.off_pair] at ce; omega
  have up := fun {b} hb => (EightOffFrame.untouched_add (x := x) A (a := b) hb).1
  have hu := up (b := u) (by simp); have hv := up (b := v) (by simp)
  have pu := P x h hN (x u) (h.ne_zero u); have pv := P x h hN (x v) (h.ne_zero v)
  have lu := two_sides fl a iu; have lv := two_sides fl a' iv
  rw [sw] at lv
  -- the frame
  obtain ⟨e, he, e0, e1, ax⟩ := NineOff.frame_of_pair h a.1
  have on : ∀ z, OnAxis x e z ↔ z = u ∨ z = v := fun z => (ax z).trans ⟨fun q => by
    rcases q with q | q | ⟨q1, q2⟩
    exacts [Or.inl q, Or.inr q, absurd ⟨_, triangle a.1 q1 q2, by simp, by simp⟩ a.2], fun q => by rcases q with q | q; exacts [Or.inl q, Or.inr (Or.inl q)]⟩
  have av : ∀ t, t ∈ off x {u, v} ↔ t ∈ avoid x e := fun t => by
    rw [EightOffFrame.off_pair, Finset.mem_filter, EightOffFrame.mem_avoid]
    refine and_congr_right fun _ => ⟨fun q z zt o => ?_, fun q => ⟨fun ut => q u ut ((on u).2 (Or.inl rfl)), fun vt => q v vt ((on v).2 (Or.inr rfl))⟩⟩
    rcases (on z).1 o with rfl | rfl
    exacts [q.1 zt, q.2 zt]
  have p0 : e 2 ≠ 0 := by
    intro q; have := he.1 2; rw [q, norm_zero] at this; exact zero_ne_one this
  have ou : ⟪e 2, x u⟫_ℝ = 0 := by
    obtain ⟨i, hi⟩ := (on u).2 (Or.inl rfl)
    have i0 : i = 0 := by
      by_contra n
      have := (e0 v).2 a.1
      have hh := hi 0 (Ne.symm n)
      exact ((e0 u).1 hh).1 rfl
    exact hi 2 (by rw [i0]; decide)
  have ov : ⟪e 2, x v⟫_ℝ = 0 := by
    obtain ⟨i, hi⟩ := (on v).2 (Or.inr rfl)
    have i0 : i = 1 := by
      by_contra n
      exact ((e1 v).1 (hi 1 (Ne.symm n))).1 rfl
    exact hi 2 (by rw [i0]; decide)
  have no : ∀ z, ∀ r : ℝ, x z ≠ r • e 2 := by
    intro z r q
    have o : OnAxis x e z := ⟨2, fun j hj => by rw [q, real_inner_smul_right, he.2 hj, mul_zero]⟩
    have r1 : ⟪x z, x z⟫_ℝ = 0 := by
      nth_rw 1 [q]
      rw [real_inner_smul_left]
      rcases (on z).1 o with rfl | rfl
      exacts [by rw [ou, mul_zero], by rw [ov, mul_zero]]
    exact h.ne_zero z (inner_self_eq_zero.1 r1)
  have six3 := P x h hN (e 2) p0
  have sub3 : untouched x (allBases x) (e 2) ∪ sideAt x u v (e 2) ⊆ off x {u, v} := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨t1, t2⟩ := mem_untouched.1 ht
      rw [EightOffFrame.off_pair]
      exact Finset.mem_filter.2 ⟨t1, fun ut => t2 _ ut ou, fun vt => t2 _ vt ov⟩
    · exact (Finset.mem_filter.1 ht).1
  have dis3 : Disjoint (untouched x (allBases x) (e 2)) (sideAt x u v (e 2)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨k, k1, k2⟩ := (Finset.mem_filter.1 h2).2
    exact (mem_untouched.1 h1).2 k k1 k2
  have c3 := Finset.card_le_card sub3
  rw [Finset.card_union_of_disjoint dis3] at c3
  -- no base is a side of two labels
  have d1 : Disjoint (side x {u, v} u) (side x {u, v} v) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨o, y, y1, y2⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, z, z1, z2⟩ := Finset.mem_filter.1 h2
    exact absurd (one_plane h he ((av t).1 o) y1 z1 ((e0 y).2 y2) ((e1 z).2 z2)) (by decide)
  have d2 : Disjoint (side x {u, v} u) (sideAt x u v (e 2)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨o, y, y1, y2⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, z, z1, z2⟩ := Finset.mem_filter.1 h2
    exact absurd (one_plane h he ((av t).1 o) y1 z1 ((e0 y).2 y2) z2) (by decide)
  have d3 : Disjoint (side x {u, v} v) (sideAt x u v (e 2)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨o, y, y1, y2⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, z, z1, z2⟩ := Finset.mem_filter.1 h2
    exact absurd (one_plane h he ((av t).1 o) y1 z1 ((e1 y).2 y2) z2) (by decide)
  -- at least four interior bases, as the third axis is absent
  have four := SixUntouched.four_off h p0 no (a := e 0) (b := e 1) ⟨he.1 0, he.1 1, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  have tot : (side x {u, v} u).card + (side x {u, v} v).card + (sideAt x u v (e 2)).card + 4 ≤ (off x {u, v}).card := by
    rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d3⟩)]
    refine (Nat.add_le_add_left four _).trans ?_
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun t ht => ?_
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht <;> exact (Finset.mem_filter.1 ht).1
        · exact (Finset.mem_filter.1 ht).1
      · exact sub3 (Finset.mem_union_left _ (Finset.mem_filter.1 ht).1)
    · rw [Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨q1, q2⟩ := Finset.mem_filter.1 h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · obtain ⟨-, y, y1, y2⟩ := Finset.mem_filter.1 h1; exact (q2 y y1).1 ((e0 y).2 y2)
        · obtain ⟨-, y, y1, y2⟩ := Finset.mem_filter.1 h1; exact (q2 y y1).2 ((e1 y).2 y2)
      · exact Finset.disjoint_left.1 dis3 q1 h1
  refine ⟨_, _, _, ⟨hc, fl, nf, A2 V x fl, a, ⟨iu, iv⟩, c9, rfl, rfl, ⟨e 2, p0, ou, ov, no, rfl, d1, d2, d3⟩⟩, lu, ?_, lv, ?_, ?_⟩ <;> omega

theorem Sides.symm {s₁ s₂ s₃ : ℕ} (S : Sides x u v s₁ s₂ s₃) : Sides x v u s₂ s₁ s₃ := by
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  obtain ⟨p, p0, pu, pv, no, c, d1, d2, d3⟩ := S.third
  have sp : sideAt x v u p = sideAt x u v p := by unfold sideAt; rw [sw]
  exact ⟨S.crit, S.flat, S.no_full, S.loose, NineOff.Extra.symm S.extra, S.internal.symm, by rw [sw]; exact S.nine, by rw [sw]; exact S.second, by rw [sw]; exact S.first,
    ⟨p, p0, pv, pu, no, by rw [sp]; exact c, by rw [sw]; exact d1.symm, by rw [sw, sp]; exact d3, by rw [sw, sp]; exact d2⟩⟩

/-- **The theorem of 094d.** -/
theorem internalApart (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (P : SixUntouched.EveryPlane) (R : Runs) : InternalApart := by
  intro V _ x fl nf u v iu iv a
  by_contra n
  have ex : Extra (orthGraph x) u v := ⟨a, n⟩
  obtain ⟨s₁, s₂, s₃, S, h1, h2, h3, h4, h5⟩ := sides_of P A2 (fl.critical H) fl nf ex iu iv
  rcases (show (s₁ = 2 ∧ s₂ = 2 ∧ s₃ = 0) ∨ (s₁ = 2 ∧ s₂ = 2 ∧ s₃ = 1) ∨ (s₁ = 2 ∧ s₂ = 3 ∧ s₃ = 0) ∨ (s₁ = 3 ∧ s₂ = 2 ∧ s₃ = 0) by omega) with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [R.r220 x u v S, R.r221 x u v S, R.r230 x u v S, R.r230 x v u S.symm]

theorem matchingFree (A : InternalApart) : MatchingFree := by
  intro V _ x fl nf M hM hd u hu v hv a
  obtain ⟨t, ht, ut, vt⟩ := A V x fl nf u v (hM u hu) (hM v hv) a
  exact a.ne (hd t ht u hu v hv ut vt)

end InternalRays
