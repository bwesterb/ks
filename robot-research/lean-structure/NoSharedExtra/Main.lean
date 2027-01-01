import NoSharedExtra.Count
import ExtraPairThirty.Main
import InternalRays.Main

/-! # The theorem of 094g -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together triangle)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat kk)
open NineOff (OnAxis avoid)
open EightOffFrame (off side)
open QuadrantSwitches (untouched allBases mem_untouched)
open ExtraPairThirty (sideAt one_plane)
open InternalRays (NoFull)

namespace NoSharedExtra

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

/-- The frame of an extra pair of ordinary rays (as in 094f): nine bases off it, at most five of them in the three planes, none counted twice. -/
theorem frame (P : SixUntouched.EveryPlane) (hc : RayCritical x) (fl : Flat x)
    (a : Extra (orthGraph x) u v) (mu : mul (orthGraph x) u = 2) (mv : mul (orthGraph x) v = 2) : (off x {u, v}).card = 9 ∧
    (sharedMates (orthGraph x) u ≤ (side x {u, v} u).card ∧ (side x {u, v} u).card ≤ 3) ∧ (sharedMates (orthGraph x) v ≤ (side x {u, v} v).card ∧ (side x {u, v} v).card ≤ 3) ∧
    ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧
    (side x {u, v} u).card + (side x {u, v} v).card + (sideAt x u v p).card ≤ 5 ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p) := by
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
  have lu := OrdinaryExtra.mates_le_sides fl a; have lv := OrdinaryExtra.mates_le_sides fl a'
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
  exact ⟨c9, ⟨lu, by omega⟩, ⟨lv, by omega⟩, e 2, p0, ou, ov, no, by omega, d1, d2, d3⟩

/-- An extra pair of ordinary rays, the ray with fewer ordinary mates first. -/
def Pr (x : V → E) (p : V × V) : Prop := Extra (orthGraph x) p.1 p.2 ∧ mul (orthGraph x) p.1 = 2 ∧ mul (orthGraph x) p.2 = 2 ∧ sharedMates (orthGraph x) p.1 ≤ sharedMates (orthGraph x) p.2

/-- **Section 1**: with an extra pair of ordinary rays there is one as in `Ranked`. -/
theorem exists_ranked (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (P : SixUntouched.EveryPlane) (Z : ForcedOne.OneNeeds 25) (fl : Flat x) (nf : NoFull x)
    (a : Extra (orthGraph x) u v) (mu : mul (orthGraph x) u = 2) (mv : mul (orthGraph x) v = 2) : ∃ p q a b, a ≤ b ∧ Ranked x p q a b := by
  have hc := fl.critical H
  have sw : ∀ p q : V, ({q, p} : Finset V) = {p, q} := fun p q => Finset.pair_comm q p
  -- what holds for every such pair
  have all : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → kk (orthGraph x) p + kk (orthGraph x) q = 4 + (side x {p, q} p).card + (side x {p, q} q).card ∧
      (side x {p, q} p).card + (side x {p, q} q).card ≤ 5 ∧ 1 ≤ (side x {p, q} p).card ∧ 1 ≤ (side x {p, q} q).card := by
    intro p q b hp hq
    have b' := NineOff.Extra.symm b
    obtain ⟨-, -, -, _, -, -, -, -, c, -⟩ := frame P hc fl b hp hq
    have k1 := kk_eq b hq; have k2 := kk_eq b' hp
    have s1 := side_pos Z fl b hp; have s2 := side_pos Z fl b' hq
    rw [sw] at k2 s2
    exact ⟨by omega, by omega, s1, s2⟩
  let key : V × V → ℕ := fun p => 10000 * sharedMates (orthGraph x) p.1 + 100 * sharedMates (orthGraph x) p.2 + (kk (orthGraph x) p.1 + kk (orthGraph x) p.2)
  have ne : (Finset.univ.filter (Pr x)).Nonempty := by
    rcases le_total (sharedMates (orthGraph x) u) (sharedMates (orthGraph x) v) with l | l
    exacts [⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, a, mu, mv, l⟩⟩, ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, NineOff.Extra.symm a, mv, mu, l⟩⟩]
  obtain ⟨⟨p, q⟩, hm, mx⟩ := Finset.exists_max_image _ key ne
  obtain ⟨-, b, hp, hq, l⟩ := Finset.mem_filter.1 hm
  simp only at b hp hq l
  obtain ⟨c9, lp, lq, T⟩ := frame P hc fl b hp hq
  obtain ⟨k, c5, s1, s2⟩ := all p q b hp hq
  have zq := (le_two_mates fl nf hq).1
  refine ⟨p, q, _, _, l, ⟨hc, fl, nf, A2 V x fl, b, ⟨hp, hq⟩, ⟨rfl, rfl⟩, c9, ⟨s1, lp⟩, ⟨s2, lq⟩, T, fun p' q' b' hp' hq' l' => ?_, fun p' q' b' hp' hq' => ?_⟩⟩
  · have m := mx (p', q') (Finset.mem_filter.2 ⟨Finset.mem_univ _, b', hp', hq', l'⟩)
    simp only [key] at m
    obtain ⟨k', c5', -⟩ := all p' q' b' hp' hq'
    have zq' := (le_two_mates fl nf hq').1
    omega
  · obtain ⟨k', c5', -⟩ := all p' q' b' hp' hq'
    omega

/-- The two further tests hold in every such family. -/
theorem tests (Z : ForcedOne.OneNeeds 25) (S : FiveIndependent.SixHavePair) (fl : Flat x) : Tests x := by
  refine ⟨fun v hv z => two_extras Z fl hv z, fun M six two d => ?_⟩
  obtain ⟨v, hv, w, hw, a⟩ := S V x fl M six two
  exact ⟨v, hv, w, hw, a, fun ⟨t, ht, vt, wt⟩ => a.ne (d t ht v hv w hw vt wt)⟩

/-- **The theorem of 094g**, from 087g (`H`), 094 (`A2`), "at least six bases avoid every plane" (`P`), 093 (`Z`), 094d (`I`), 097h (`S`) and the five rows. -/
theorem noExtra (H : LooseFull.ThirteenBases) (A2 : LooseFull.AtMostTwoLoose) (P : SixUntouched.EveryPlane) (Z : ForcedOne.OneNeeds 25) (I : InternalRays.InternalApart)
    (S : FiveIndependent.SixHavePair) (R : Runs) : NoExtra := by
  intro V _ x fl nf u v mu mv
  refine ⟨fun a => ⟨a.ne, ?_⟩, fun ⟨n, t, ht, ut, vt⟩ => LooseFull.base_adj ht ut vt n⟩
  by_contra no
  obtain ⟨p, q, a, b, l, r⟩ := exists_ranked H A2 P Z fl nf ⟨a, no⟩ mu mv
  have T := tests Z S fl
  obtain ⟨zp, zq⟩ := r.type
  obtain ⟨p2, ip⟩ := le_two_mates fl nf r.twice.1
  obtain ⟨q2, iq⟩ := le_two_mates fl nf r.twice.2
  rw [zp] at p2 ip; rw [zq] at q2 iq
  interval_cases a <;> interval_cases b <;> try omega
  · exact R.r00 x p q r T
  · exact R.r01 x p q r T
  · exact R.r02 x p q r T
  · exact R.r11 x p q r T
  · exact R.r12 x p q r
  · exact r.extra.2 (I V x fl nf p q (ip rfl) (iq rfl) r.extra.1)

theorem matchingFree (N : NoExtra) : MatchingFree := by
  intro V _ x fl nf M ⟨two, d⟩ u hu v hv a
  obtain ⟨n, t, ht, ut, vt⟩ := (N V x fl nf u v (two u hu) (two v hv)).1 a
  exact n (d t ht u hu v hv ut vt)

end NoSharedExtra
