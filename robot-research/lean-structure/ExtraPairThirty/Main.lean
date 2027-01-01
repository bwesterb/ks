import ExtraPairThirty.Statement
import SixUntouched.Main

/-! # Section 1 of 066k and the theorem

`sides_of`: section 1; `twelveThirty`: the statement `NineOffAny.TwelveThirty`; `private_end`: the theorem of the text, uncovered rays allowed. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB OnAxis avoid)
open EightOffFrame (off side)
open QuadrantSwitches (untouched allBases mem_untouched)

namespace ExtraPairThirty

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

theorem rays_sum (x : V → E) : ∑ v, mul (orthGraph x) v = 3 * numB x := by
  simp only [NineOff.mul_eq, Finset.card_filter]
  rw [Finset.sum_comm, numB, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, (mem_bases.1 ht).2]

/-- **An ordinary ray without an ordinary mate has at least two extra neighbours** (089): otherwise remove it and its four private mates. -/
theorem reserve (Z : NineOff.PrescribedZero) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) {u : V} (m : mul (orthGraph x) u = 2)
    (s : sharedMates (orthGraph x) u = 0) : 2 ≤ extraDeg (orthGraph x) u := by
  have h := hc.ks
  by_contra n
  have one : extraDeg (orthGraph x) u = 1 := by
    rcases SixUntouched.extra_of hc u with q | ⟨-, q⟩ <;> omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 one
  have ew : ∀ z, Extra (orthGraph x) u z ↔ z = w := fun z => by
    have : z ∈ (Finset.univ.filter fun y => Extra (orthGraph x) u y) ↔ z ∈ ({w} : Finset V) := by rw [hw]
    simpa using this
  have a := (ew w).2 rfl
  have nz := EightOffFrame.part_one h (fun z => ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t) a.1.1 (by
      obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc w
      exact ⟨t, t1, fun ut => a.2 ⟨t, t1, ut, t2⟩, t2⟩) (fun z ⟨t, t1, t2, t3⟩ n ad => n ((ew z).1 ⟨ad, fun ⟨t', q1, q2, q3⟩ => by
        have : z ∈ (Finset.univ.filter fun w => (orthGraph x).Adj u w ∧ Together (orthGraph x) u w ∧ 2 ≤ mul (orthGraph x) w) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ad, ⟨t', q1, q2, q3⟩, ?_⟩
          rw [NineOff.mul_eq]
          exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨t1, t3⟩, t', Finset.mem_filter.2 ⟨q1, q3⟩, by rintro rfl; exact t2 q2⟩
        rw [Finset.card_eq_zero.1 s] at this; simp at this⟩)) (fun {t} ht ut z zt => ⟨t, ht, ut, zt⟩)
  have r := (SixUntouched.part_rays (EightOffFrame.rays h) (fun z => ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t)).1
  -- the count of rays and bases
  have pc := EightOffFrame.part_card h (fun z => ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t) (Q := fun t => u ∉ t) fun t ht => ⟨fun ut z zt => ⟨t, ht, ut, zt⟩, fun q ut => by
    obtain ⟨s, -, s2, s3⟩ := q u ut; exact s2 s3⟩
  have c1 := NineOff.count_one (x := x) u
  have pc : (bases (orthGraph fun z : {z // ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t} => x z)).card = ((bases (orthGraph x)).filter fun t => u ∉ t).card := by rw [pc]; congr
  have few : Fintype.card {z // ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t} ≤ 25 := by
    have deg := NineOff.degree_ge h u
    rw [Fintype.card_subtype]
    -- `u` and its mates are outside
    have sub : insert u ((orthGraph x).neighborFinset u \ {w}) ⊆ (Finset.univ.filter fun z => ¬∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t) := by
      intro z hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨t, t1, t2, t3⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact t2 t3
      · obtain ⟨z1, z2⟩ := Finset.mem_sdiff.1 hz
        rw [SimpleGraph.mem_neighborFinset] at z1
        have tg : Together (orthGraph x) u z := by by_contra q; exact z2 (Finset.mem_singleton.2 ((ew z).1 ⟨z1, q⟩))
        obtain ⟨t', q1, q2, q3⟩ := tg
        have : z ∈ (Finset.univ.filter fun w => (orthGraph x).Adj u w ∧ Together (orthGraph x) u w ∧ 2 ≤ mul (orthGraph x) w) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, z1, ⟨t', q1, q2, q3⟩, ?_⟩
          rw [NineOff.mul_eq]
          exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ⟨t1, t3⟩, t', Finset.mem_filter.2 ⟨q1, q3⟩, by rintro rfl; exact t2 q2⟩
        rw [Finset.card_eq_zero.1 s] at this; simp at this
    have c2 := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_sdiff_of_subset (by simpa using a.1), Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at c2
    have c3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) fun z => ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t
    rw [Finset.card_univ] at c3
    omega
  obtain ⟨c, k1, k2, k3⟩ := Z _ r few (by unfold numB at *; omega) ⟨w, by
    obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc w
    exact ⟨t, t1, fun ut => a.2 ⟨t, t1, ut, t2⟩, t2⟩⟩
  obtain ⟨t, t1, t2⟩ := nz c k1 k3
  obtain ⟨q, q1, q2⟩ := k2 t t1
  exact t2 q q1 q2

/-- A base off the axes of a frame has rays in at most one of the coordinate planes. -/
theorem one_plane (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) {t : Finset V} (ht : t ∈ avoid x e) {z w : V} (zt : z ∈ t) (wt : w ∈ t) {i j : Fin 3}
    (zi : ⟪e i, x z⟫_ℝ = 0) (wj : ⟪e j, x w⟫_ℝ = 0) : i = j := by
  obtain ⟨t1, t2⟩ := EightOffFrame.mem_avoid.1 ht
  by_contra n
  obtain ⟨k, ki, kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear zi wj; revert i j; decide
  have cov : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear zi wj; revert i j k; decide
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  have inn : ∀ u w : E, ⟪u, w⟫_ℝ = ∑ i, ⟪e i, u⟫_ℝ * ⟪e i, w⟫_ℝ := by
    intro u w
    rw [fr.inner u w, Fin.sum_univ_three, real_inner_comm u, real_inner_comm u, real_inner_comm u, real_inner_comm w, real_inner_comm w, real_inner_comm w]
  by_cases zw : z = w
  · subst zw
    exact t2 z zt ⟨k, fun l hl => by rcases cov l with rfl | rfl | rfl; exacts [zi, wj, absurd rfl hl]⟩
  · have o := ((mem_bases.1 t1).1 z zt w wt zw).2
    rw [inn, Finset.sum_eq_single k (fun l _ hl => by rcases cov l with rfl | rfl | rfl; exacts [by rw [zi, zero_mul], by rw [wj, mul_zero], absurd rfl hl]) (by simp)] at o
    rcases mul_eq_zero.1 o with o | o
    · exact t2 z zt ⟨j, fun l hl => by rcases cov l with rfl | rfl | rfl; exacts [zi, absurd rfl hl, o]⟩
    · exact t2 w wt ⟨i, fun l hl => by rcases cov l with rfl | rfl | rfl; exacts [absurd rfl hl, wj, o]⟩

/-- **Section 1**: the side counts of an extra pair of two rays in two bases. -/
theorem sides_of (C : Cited) (hc : RayCritical x) (h30 : Fintype.card V = 30) (hT : numB x = 12) (a : Extra (orthGraph x) u v) (mu : mul (orthGraph x) u = 2)
    (mv : mul (orthGraph x) v = 2) : ∃ s₁ s₂ s₃, Sides x u v s₁ s₂ s₃ ∧ 1 ≤ s₁ ∧ s₁ ≤ 2 ∧ 1 ≤ s₂ ∧ s₂ ≤ 2 ∧ s₃ ≤ 2 ∧ s₁ + s₂ + s₃ ≤ 4 := by
  have h := hc.ks
  have a' := NineOff.Extra.symm a
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  have A := EightOffFrame.axes_extra a
  have le2 : ∀ z, mul (orthGraph x) z = 1 ∨ mul (orthGraph x) z = 2 := fun z => by
    have p := NineOff.one_le hc z
    have q := C.ten x h h30.le z
    have r := NineOff.count_one (x := x) z
    omega
  have c8 : (off x {u, v}).card = 8 := by
    have ce := NineOff.count_extra a
    rw [← EightOffFrame.off_pair] at ce; omega
  have six : (Finset.univ.filter fun z => mul (orthGraph x) z = 2).card = 6 := by
    have s := rays_sum x
    have e : ∀ z, mul (orthGraph x) z = 1 + if mul (orthGraph x) z = 2 then 1 else 0 := fun z => by rcases le2 z with q | q <;> simp [q]
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at s
    omega
  have up := fun {b} hb => (EightOffFrame.untouched_add (x := x) A (a := b) hb).1
  have hu := up (b := u) (by simp); have hv := up (b := v) (by simp)
  have pu := C.plane x h h30.le (x u) (h.ne_zero u); have pv := C.plane x h h30.le (x v) (h.ne_zero v)
  -- at least one side at each of the two rays (089)
  have low : ∀ {u v : V}, Extra (orthGraph x) u v → mul (orthGraph x) u = 2 → 1 ≤ (side x {u, v} u).card := by
    intro u v a mu
    by_contra n
    obtain ⟨Y, _, y, o, y1, y2, y3, y4⟩ := EightOffFrame.forced hc a (Finset.card_eq_zero.1 (by omega))
    obtain ⟨c, k1, k2, k3⟩ := C.zero y y1 (by omega) (by omega) o
    obtain ⟨t, t1, t2⟩ := y2 c k1 k3
    obtain ⟨q, q1, q2⟩ := k2 t t1
    exact t2 q q1 q2
  have lu := low a mu; have lv := low a' mv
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
  have six3 := C.plane x h h30.le (e 2) p0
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
  refine ⟨_, _, _, ⟨hc, h30, hT, le2, six, a, ⟨mu, mv⟩, c8, rfl, rfl, ⟨e 2, p0, ou, ov, no, rfl, d1, d2, d3⟩, fun z z2 z0 => reserve C.zero hc h30.le hT z2 z0⟩, lu, ?_, lv, ?_, ?_, ?_⟩ <;> omega

theorem Sides.symm {s₁ s₂ s₃ : ℕ} (S : Sides x u v s₁ s₂ s₃) : Sides x v u s₂ s₁ s₃ := by
  have sw : ({v, u} : Finset V) = {u, v} := Finset.pair_comm v u
  obtain ⟨p, p0, pu, pv, no, c, d1, d2, d3⟩ := S.third
  have sp : sideAt x v u p = sideAt x u v p := by unfold sideAt; rw [sw]
  exact ⟨S.crit, S.order, S.twelve, S.times, S.six, NineOff.Extra.symm S.extra, S.two.symm, by rw [sw]; exact S.eight, by rw [sw]; exact S.second, by rw [sw]; exact S.first,
    ⟨p, p0, pv, pu, no, by rw [sp]; exact c, by rw [sw]; exact d1.symm, by rw [sw, sp]; exact d3, by rw [sw, sp]; exact d2⟩, S.reserve⟩

/-- **066k at thirty rays**, in the form in which other libraries assume it. -/
theorem twelveThirty (C : Cited) (R : Runs) : NineOffAny.TwelveThirty := by
  intro V _ x hc h30 hT u v a
  by_contra n
  have le2 : ∀ z, mul (orthGraph x) z = 1 ∨ mul (orthGraph x) z = 2 := fun z => by
    have p := NineOff.one_le hc z
    have q := C.ten x hc.ks h30.le z
    have r := NineOff.count_one (x := x) z
    omega
  push Not at n
  obtain ⟨s₁, s₂, s₃, S, a1, a2, b1, b2, c, t⟩ := sides_of C hc h30 hT a ((le2 u).resolve_left n.1) ((le2 v).resolve_left n.2)
  interval_cases s₁ <;> interval_cases s₂ <;> interval_cases s₃ <;> first
    | omega
    | exact R.r110 x _ _ S
    | exact R.r111 x _ _ S
    | exact R.r112 x _ _ S
    | exact R.r120 x _ _ S
    | exact R.r120 x _ _ S.symm
    | exact R.r121 x _ _ S
    | exact R.r121 x _ _ S.symm
    | exact R.r220 x _ _ S

/-- Ray-critical families of at most thirty rays. -/
theorem critical_end (C : Cited) (R : Runs) (L : Through29) (hc : RayCritical x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (a : Extra (orthGraph x) u v) :
    mul (orthGraph x) u = 1 ∨ mul (orthGraph x) v = 1 := by
  rcases Nat.lt_or_ge (Fintype.card V) 30 with q | q
  · have := NineOff.extra_nine L.cited L.ordinary L.runs hc h30 (Or.inl (by omega)) a
    have := NineOff.one_le hc u; have := NineOff.one_le hc v
    omega
  · exact twelveThirty C R x hc (by omega) hT u v a

theorem part_lift (h : IsKS x) (P : V → Prop) [F : Fintype {z // P z}] {s : Finset {z // P z}} (hs : s ∈ bases (orthGraph fun z : {z // P z} => x z)) :
    SixUntouched.lift s ∈ bases (orthGraph x) := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [(SixUntouched.part_rays (EightOffFrame.rays h) P).2] at hs
  exact SixUntouched.lift_bases.1 hs

/-- A part with as many bases as the family contains all rays of all bases, with the same multiplicities. -/
theorem part_full (h : IsKS x) (P : V → Prop) [F : Fintype {z // P z}] (e : numB x ≤ numB fun z : {z // P z} => x z) :
    (∀ t ∈ bases (orthGraph x), ∀ z ∈ t, P z) ∧ (numB fun z : {z // P z} => x z) = numB x ∧
      ∀ z (k : P z), mul (orthGraph x) z ≤ mul (orthGraph fun z : {z // P z} => x z) ⟨z, k⟩ := by
  have im : (bases (orthGraph fun z : {z // P z} => x z)).map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding = bases (orthGraph x) := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by rw [Finset.card_map]; exact e)
    obtain ⟨s, s1, rfl⟩ := Finset.mem_map.1 ht
    exact part_lift h P s1
  have all : ∀ t ∈ bases (orthGraph x), ∀ z ∈ t, P z := by
    intro t ht z zt
    rw [← im] at ht
    obtain ⟨s, s1, rfl⟩ := Finset.mem_map.1 ht
    exact (SixUntouched.mem_lift.1 zt).choose
  refine ⟨all, by rw [numB, numB, ← im, Finset.card_map], fun z k => ?_⟩
  have me : mul (orthGraph fun z : {z // P z} => x z) ⟨z, k⟩ = ((bases (orthGraph fun z : {z // P z} => x z)).filter fun t => ⟨z, k⟩ ∈ t).card := by
    rw [NineOff.mul_eq]; congr
  rw [NineOff.mul_eq, me]
  refine Finset.card_le_card_of_injOn (fun t => t.subtype P) (fun t ht => ?_) fun t ht t' ht' e => ?_
  · obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨EightOffFrame.part_mem h P t1 (all t t1), Finset.mem_subtype.2 t2⟩
  · have m := all t (Finset.mem_filter.1 ht).1; have m' := all t' (Finset.mem_filter.1 ht').1
    rw [← Finset.subtype_map_of_mem m, ← Finset.subtype_map_of_mem m']
    exact congrArg _ e

/-- **The theorem of 066k**: at most thirty rays, exactly twelve bases, no colouring: two rays that are each in two bases or more are at a right angle only inside a base.  Rays
in no base are allowed. -/
theorem private_end (C : Cited) (R : Runs) (L : Through29) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (a : (orthGraph x).Adj u v)
    (mu : 2 ≤ mul (orthGraph x) u) (mv : 2 ≤ mul (orthGraph x) v) : Together (orthGraph x) u v := by
  by_contra no
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  have c : Fintype.card {z // z ∈ S} ≤ 30 := (Fintype.card_subtype_le _).trans h30
  have b12 : numB x ≤ numB fun z : {z // z ∈ S} => x z := by rw [hT]; exact L.cited.twelve _ hS.ks c
  obtain ⟨all, cb, ml⟩ := part_full h (fun z => z ∈ S) b12
  have inS : ∀ z, 2 ≤ mul (orthGraph x) z → z ∈ S := by
    intro z hz
    rw [NineOff.mul_eq] at hz
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < ((bases (orthGraph x)).filter fun t => z ∈ t).card)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    exact all t t1 z t2
  have ex : Extra (orthGraph fun z : {z // z ∈ S} => x z) ⟨u, inS u mu⟩ ⟨v, inS v mv⟩ :=
    ⟨⟨fun e => a.1 (congrArg Subtype.val e), a.2⟩, fun ⟨s, s1, s2, s3⟩ => no ⟨_, part_lift h (fun z => z ∈ S) s1, SixUntouched.mem_lift.2 ⟨inS u mu, s2⟩,
      SixUntouched.mem_lift.2 ⟨inS v mv, s3⟩⟩⟩
  have := critical_end C R L hS c (cb.trans hT) ex
  have := ml u (inS u mu); have := ml v (inS v mv)
  omega

/-- **The first consequence** ("every matching can be selected"): a set of rays in two bases each, no two of them in a common base, has no right angle. -/
theorem matching_free (C : Cited) (R : Runs) (L : Through29) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (M : Finset V)
    (two : ∀ v ∈ M, 2 ≤ mul (orthGraph x) v) (apart : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬Together (orthGraph x) u v) : ∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v :=
  fun u hu v hv a => apart u hu v hv a.1 (private_end C R L h h30 hT a (two u hu) (two v hv))

/-- **"If these form a perfect matching, the family is colourable"**: so twelve bases are not covered by rays in two bases each that are pairwise in no common base. -/
theorem no_perfect_matching (C : Cited) (R : Runs) (L : Through29) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (hT : numB x = 12) (M : Finset V)
    (two : ∀ v ∈ M, 2 ≤ mul (orthGraph x) v) (apart : ∀ u ∈ M, ∀ v ∈ M, u ≠ v → ¬Together (orthGraph x) u v) : ∃ t ∈ bases (orthGraph x), ∀ v ∈ t, v ∉ M := by
  have f := matching_free C R L h h30 hT M two apart
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (M : Set V) (fun a ha b hb n o => f a ha b hb ⟨n, o⟩)
  refine ⟨{u, v, w}, triangle ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> simpa using by assumption

end ExtraPairThirty
