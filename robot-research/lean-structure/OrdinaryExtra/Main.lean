import OrdinaryExtra.Statement
import LooseFull.Main
import ExtraPairThirty.Main

/-! # The theorem of 094f -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together triangle)
open CommonMate (Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat)
open NineOff (OnAxis avoid)
open EightOffFrame (off side)
open QuadrantSwitches (untouched allBases mem_untouched)
open ExtraPairThirty (sideAt one_plane)

namespace OrdinaryExtra

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

theorem le_two (h : Flat x) (v : V) : mul (orthGraph x) v ≤ 2 := by have := h.once_or_twice v; omega

/-- **Each ordinary mate gives a side**: its other base. -/
theorem mates_le_sides (h : Flat x) (a : Extra (orthGraph x) u v) : sharedMates (orthGraph x) u ≤ (side x {u, v} u).card := by
  have hG := h.thin
  have put : ∀ p, (orthGraph x).Adj u p ∧ Together (orthGraph x) u p ∧ 2 ≤ mul (orthGraph x) p → ∃ t ∈ side x {u, v} u, p ∈ t := by
    rintro p ⟨up, ⟨B, hB, uB, pB⟩, p2⟩
    obtain ⟨t, ht, pt, ne, -⟩ := LooseFull.other (le_antisymm (le_two h p) p2) hB pB
    refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, fun w hw wt => ?_⟩, p, pt, up⟩, pt⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ne (LooseFull.base_eq hG ht hB up.ne wt pt uB pB)
    · by_cases pw : p = w
      · exact a.2 ⟨B, hB, uB, pw ▸ pB⟩
      · exact a.2 ⟨_, triangle a.1 up (LooseFull.base_adj ht wt pt (Ne.symm pw)), by simp, by simp⟩
  choose! f hf using put
  refine Finset.card_le_card_of_injOn f (fun p hp => (hf p (Finset.mem_filter.1 hp).2).1) fun p hp q hq e => ?_
  have hp := (Finset.mem_filter.1 hp).2; have hq := (Finset.mem_filter.1 hq).2
  by_contra pq
  have tt := Finset.mem_filter.1 (Finset.mem_filter.1 (hf p hp).1).1
  exact tt.2 u (by simp) (LooseFull.mem_of_two hG tt.1 (hf p hp).2 (e ▸ (hf q hq).2) pq hp.1.symm hq.1.symm)

theorem setup (P : SixUntouched.EveryPlane) (A2 : LooseFull.AtMostTwoLoose) (FD : LooseFull.FullDisjoint) (T : SlidingBasis.TwoPendants) (hc : RayCritical x) (fl : Flat x)
    (a : Extra (orthGraph x) u v) (mu : mul (orthGraph x) u = 2) (mv : mul (orthGraph x) v = 2) : Setup x u v := by
  have h := hc.ks
  have hN : Fintype.card V ≤ 30 := by rw [fl.order]; norm_num
  have hT : NineOff.numB x = 13 := fl.thirteen
  have a' := NineOff.Extra.symm a
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  have A := EightOffFrame.axes_extra a
  have c9 : (off x {u, v}).card = 9 := by
    have ce := NineOff.count_extra a
    rw [← EightOffFrame.off_pair] at ce; omega
  have up := fun {b} hb => (EightOffFrame.untouched_add (x := x) A (a := b) hb).1
  have hu := up (b := u) (by simp); have hv := up (b := v) (by simp)
  have pu := P x h hN (x u) (h.ne_zero u); have pv := P x h hN (x v) (h.ne_zero v)
  have lu := mates_le_sides fl a; have lv := mates_le_sides fl a'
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
  refine ⟨hc, fl, A2 V x fl, T V x fl, fun P Q hP hQ k => ?_, a, ⟨mu, mv⟩, c9, ⟨lu, by omega⟩, ⟨lv, by omega⟩, e 2, p0, ou, ov, no, by omega, d1, d2, d3⟩
  obtain ⟨w, wP, wQ⟩ := k.2
  exact Finset.disjoint_left.1 (FD V x fl P.1 Q.1 P.2 Q.2 (fun e => k.ne (Subtype.ext e)) hP hQ) wP wQ

theorem Setup.symm (S : Setup x u v) : Setup x v u := by
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  obtain ⟨p, p0, pu, pv, no, c, d1, d2, d3⟩ := S.third
  have sp : sideAt x v u p = sideAt x u v p := by unfold sideAt; rw [sw]
  exact ⟨S.crit, S.flat, S.loose, S.pendants, S.apart, NineOff.Extra.symm S.extra, S.twice.symm, by rw [sw]; exact S.nine, by rw [sw]; exact S.second, by rw [sw]; exact S.first,
    p, p0, pv, pu, no, by rw [sw, sp]; omega, by rw [sw]; exact d1.symm, by rw [sw, sp]; exact d3, by rw [sw, sp]; exact d2⟩

theorem Pairs.symm {a b : ℕ} (p : Pairs x u a b) : Pairs x u b a := by
  obtain ⟨A, hA, B, hB, n, uA, uB, e, f⟩ := p
  exact ⟨B, hB, A, hA, n.symm, uB, uA, f, e⟩

/-- `z` is the sum of the numbers of ordinary mates in the two bases, at most two in each. -/
theorem exists_pairs (h : Flat x) (u2 : mul (orthGraph x) u = 2) : ∃ a b, Pairs x u a b ∧ a ≤ 2 ∧ b ≤ 2 ∧ sharedMates (orthGraph x) u = a + b := by
  have hG := h.thin
  have c := u2
  rw [LooseFull.mul_eq] at c
  obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 c
  have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
  have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
  have le : ∀ C ∈ bases (orthGraph x), u ∈ C → (matesIn x C u).card ≤ 2 := fun C hC uC => by
    have : matesIn x C u ⊆ C.erase u := fun p hp => by
      obtain ⟨p1, p2, -⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_erase.2 ⟨p2, p1⟩
    have := Finset.card_le_card this
    rwa [Finset.card_erase_of_mem uC, LooseFull.base_card hC] at this
  refine ⟨_, _, ⟨A, mA.1, B, mB.1, AB, mA.2, mB.2, rfl, rfl⟩, le A mA.1 mA.2, le B mB.1 mB.2, ?_⟩
  rw [← Finset.card_union_of_disjoint]
  · unfold sharedMates; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, matesIn]
    constructor
    · rintro ⟨up, ⟨C, hC, uC, pC⟩, p2⟩
      have p2 := le_antisymm (le_two h p) p2
      have : C ∈ (bases (orthGraph x)).filter fun t => u ∈ t := Finset.mem_filter.2 ⟨hC, uC⟩
      rw [e] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      exacts [Or.inl ⟨pC, up.ne.symm, p2⟩, Or.inr ⟨pC, up.ne.symm, p2⟩]
    · rintro (⟨pC, pu, p2⟩ | ⟨pC, pu, p2⟩)
      exacts [⟨LooseFull.base_adj mA.1 mA.2 pC pu.symm, ⟨A, mA.1, mA.2, pC⟩, p2.ge⟩, ⟨LooseFull.base_adj mB.1 mB.2 pC pu.symm, ⟨B, mB.1, mB.2, pC⟩, p2.ge⟩]
  · rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨p1, pu, -⟩ := Finset.mem_filter.1 h1
    exact AB (LooseFull.base_eq hG mA.1 mB.1 pu p1 mA.2 (Finset.mem_filter.1 h2).1 mB.2)

/-- The codes give `z`. -/
theorem exists_code (h : Flat x) (u2 : mul (orthGraph x) u = 2) (z3 : sharedMates (orthGraph x) u ≤ 3) :
    (HasCode x u 0 ∧ sharedMates (orthGraph x) u = 0) ∨ (HasCode x u 1 ∧ sharedMates (orthGraph x) u = 1) ∨ ((HasCode x u 2 ∨ HasCode x u 3) ∧ sharedMates (orthGraph x) u = 2) ∨
      (HasCode x u 4 ∧ sharedMates (orthGraph x) u = 3) := by
  obtain ⟨a, b, p, ha, hb, e⟩ := exists_pairs h u2
  rw [e] at z3 ⊢
  have q := p.symm
  interval_cases a <;> interval_cases b <;> simp_all [HasCode]

/-- **The theorem of 094f.** -/
theorem fewMates (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (FD : LooseFull.FullDisjoint) (T : SlidingBasis.TwoPendants) (P : SixUntouched.EveryPlane) (R : Runs) :
    FewMates := by
  intro V _ x fl u v mu mv a n
  have S := setup P A2 FD T (fl.critical H) fl ⟨a, n⟩ mu mv
  have S' := S.symm
  obtain ⟨p, -, -, -, -, c5, -⟩ := S.third
  have h1 := S.first; have h2 := S.second
  rcases exists_code fl mu (by omega) with ⟨c, z⟩ | ⟨c, z⟩ | ⟨c, z⟩ | ⟨c, z⟩ <;> rcases exists_code fl mv (by omega) with ⟨d, w⟩ | ⟨d, w⟩ | ⟨d, w⟩ | ⟨d, w⟩ <;>
    first
    | exact ⟨by omega, by omega, by omega⟩
    | omega
    | exfalso
  · exact R.r04 x u v S c d
  · exact R.r14 x u v S c d
  · rcases c with c | c <;> rcases d with d | d
    exacts [R.r22 x u v S c d, R.r23 x u v S c d, R.r23 x v u S' d c, R.r33 x u v S c d]
  · rcases c with c | c
    exacts [R.r24 x u v S c d, R.r34 x u v S c d]
  · exact R.r04 x v u S' d c
  · exact R.r14 x v u S' d c
  · rcases d with d | d
    exacts [R.r24 x v u S' d c, R.r34 x v u S' d c]

theorem matchingFree (A : FewMates) : MatchingFree := by
  intro V _ x fl M hM hd u hu v hv a
  by_cases t : ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  · obtain ⟨t, ht, ut, vt⟩ := t
    exact a.ne (hd t ht u hu v hv ut vt)
  · have := A V x fl u v (hM u hu).1 (hM v hv).1 a t
    have := (hM u hu).2; have := (hM v hv).2; omega

theorem privateOnly (A : FewMates) : PrivateOnly := by
  intro V _ x fl u u2 z v a
  refine (fl.once_or_twice v).resolve_right fun v2 => ?_
  have := (A V x fl u v u2 v2 a.1 a.2).1
  omega

end OrdinaryExtra
