import EightOffFrame.Statement
import SixUntouched.Main

/-! # Sections 1 and 2 of 057zj -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare free load cost)
open CommonMate (Extra Act extraDeg)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open NineOff (numB avoid OnAxis)
open QuadrantSwitches (untouched allBases mem_untouched)

namespace EightOffFrame

variable {V : Type} [Fintype V] {x : V → E}

theorem rays (h : IsKS x) : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩

/-- **056e** for the bases that avoid a frame. -/
theorem seven_avoid (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {e : Fin 3 → E} (he : Orthonormal ℝ e) : 7 ≤ (avoid x e).card := by
  refine (SevenApart30.seven_remain (TwoHighStars.fourteen (by norm_num) C.interiors) C.seven ⟨h.ne_zero, h.not_parallel⟩ (SixResidual.ks_system h).1
    (SixResidual.ks_system h).2 h30 he).trans (Finset.card_le_card fun t ht => ?_)
  obtain ⟨t1, t2⟩ : t ∈ SixResidual.allBases x ∧ ∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v := by
    unfold SixResidual.residual at ht; simpa only [Finset.mem_filter] using ht
  refine Finset.mem_filter.2 ⟨t1, fun v hv ⟨i, hi⟩ => t2 v hv i ?_⟩
  have fr : TriangleRules.IsFrame (e 0) (e 1) (e 2) := ⟨he.1 0, he.1 1, he.1 2, he.2 (by decide), he.2 (by decide), he.2 (by decide)⟩
  refine ⟨⟪x v, e i⟫_ℝ, ext_inner_right ℝ fun z => ?_⟩
  have h0 := fun j hj => (real_inner_comm (e j) (x v)).trans (hi j hj)
  rw [fr.inner (x v) z, real_inner_smul_left]
  fin_cases i
  · rw [h0 1 (by decide), h0 2 (by decide)]; simp [real_inner_comm]
  · rw [h0 0 (by decide), h0 2 (by decide)]; simp [real_inner_comm]
  · rw [h0 0 (by decide), h0 1 (by decide)]; simp [real_inner_comm]

/-- **027c**. -/
theorem nine (h : IsKS x) (v : V) : mul (orthGraph x) v + 9 ≤ numB x := by
  have : Nonempty V := ⟨v⟩
  exact SixResidual.ray_bound (SixResidual.ks_system h).1 ⟨h.ne_zero, h.not_parallel⟩ (SixResidual.ks_system h).2 v

/-! ### Sides -/

/-- `F` is a present frame or an extra pair: two of its members are at a right angle, and a ray at a right angle to two members is a member. -/
structure Axes (x : V → E) (F : Finset V) : Prop where
  two : ∀ a ∈ F, ∃ b ∈ F, b ≠ a
  adj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (orthGraph x).Adj a b
  closed : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z, (orthGraph x).Adj a z → (orthGraph x).Adj b z → z ∈ F

theorem axes_base (h : IsKS x) {t : Finset V} (ht : t ∈ bases (orthGraph x)) : Axes x t := by
  have adj := (mem_bases.1 ht).1
  refine ⟨fun a _ => ?_, adj, fun a ha b hb n z h1 h2 => close (NineOff.sq h) ht ha hb n h1.symm h2.symm⟩
  obtain ⟨d, hd, d1, -⟩ := third ht a a
  exact ⟨d, hd, d1⟩

theorem axes_extra {u w : V} (a : Extra (orthGraph x) u w) : Axes x {u, w} := by
  have n := a.1.1
  have no : ∀ z, (orthGraph x).Adj u z → (orthGraph x).Adj w z → False := fun z h1 h2 => a.2 ⟨_, triangle a.1 h1 h2, by simp, by simp⟩
  refine ⟨fun c hc => ?_, fun c hc d hd k => ?_, fun c hc d hd k z h1 h2 => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    exacts [⟨w, by simp, n.symm⟩, ⟨u, by simp, n⟩]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    exacts [absurd rfl k, a.1, a.1.symm, absurd rfl k]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    exacts [absurd rfl k, (no z h1 h2).elim, (no z h2 h1).elim, absurd rfl k]

/-- A base through an axis is touched at every axis. -/
theorem touched {F : Finset V} (A : Axes x F) {a b : V} (ha : a ∈ F) (hb : b ∈ F) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (bt : b ∈ t) :
    ∃ h ∈ t, (orthGraph x).Adj a h := by
  by_cases e : a = b
  · subst e
    obtain ⟨d, hd, d1, -⟩ := third ht a a
    exact ⟨d, hd, (mem_bases.1 ht).1 a bt d hd d1.symm⟩
  · exact ⟨b, bt, A.adj a ha b hb e⟩

theorem untouched_add {F : Finset V} (A : Axes x F) {a : V} (ha : a ∈ F) :
    (untouched x (allBases x) (x a)).card + (side x F a).card ≤ (off x F).card ∧
      ∀ z, (∀ b ∈ F, Act (orthGraph x) b z) → mul (orthGraph x) z = QuadrantSwitches.mult x (allBases x) (x a) z + ((side x F a).filter fun t => z ∈ t).card := by
  have notin : ∀ {t}, t ∈ untouched x (allBases x) (x a) → t ∈ off x F ∧ t ∉ side x F a := by
    intro t ht
    obtain ⟨t1, t2⟩ := mem_untouched.1 ht
    refine ⟨Finset.mem_filter.2 ⟨t1, fun b hb bt => ?_⟩, fun hs => ?_⟩
    · obtain ⟨h, h1, h2⟩ := touched A ha hb t1 bt
      exact t2 h h1 h2.2
    · obtain ⟨h, h1, h2⟩ := (Finset.mem_filter.1 hs).2
      exact t2 h h1 h2.2
  constructor
  · rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun t h1 h2 => (notin h1).2 h2)]
    refine Finset.card_le_card fun t ht => ?_
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [(notin ht).1, (Finset.mem_filter.1 ht).1]
  · intro z hz
    rw [NineOff.mul_eq, QuadrantSwitches.mult, ← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨t1, t2⟩
        have o : t ∈ off x F := Finset.mem_filter.2 ⟨t1, fun b hb bt => by
          by_cases e : z = b
          · exact (hz b hb).1 e
          · exact (hz b hb).2 ((mem_bases.1 t1).1 b bt z t2 (Ne.symm e))⟩
        by_cases k : ∃ h ∈ t, (orthGraph x).Adj a h
        · exact Or.inr ⟨Finset.mem_filter.2 ⟨o, k⟩, t2⟩
        · refine Or.inl ⟨mem_untouched.2 ⟨t1, fun h hh e => k ⟨h, hh, ?_, e⟩⟩, t2⟩
          rintro rfl; exact (Finset.mem_filter.1 o).2 a ha hh
      · rintro (⟨t1, t2⟩ | ⟨t1, t2⟩)
        exacts [⟨(mem_untouched.1 t1).1, t2⟩, ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 t1).1).1, t2⟩]
    · rw [Finset.disjoint_left]
      intro t h1 h2
      exact (notin (Finset.mem_filter.1 h1).1).2 (Finset.mem_filter.1 h2).1

/-- **The equality case of 056y** (section 2 of the text): if `r(a) + r(z) = T - 6` and `t(a) = r(z) + 3`, then `z` has a base with the common perpendicular. -/
theorem mate_of_tight (L : SixUntouched.LoadBound) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {a z : V} (k : Act (orthGraph x) a z)
    (s : mul (orthGraph x) a + mul (orthGraph x) z + 6 = numB x) (t : (untouched x (allBases x) (x a)).card ≤ mul (orthGraph x) z + 3) :
    ∃ y, (orthGraph x).Adj a y ∧ (orthGraph x).Adj z y ∧ Together (orthGraph x) z y := by
  have hx := rays h
  have hv := (QuadrantSwitches.ks_cannotBeZero h a).2
  have f := CommonMate.first_inequality hx hv k
  have ff : free (orthGraph x) a = untouched x (allBases x) (x a) := SixUntouched.free_eq hx
  rw [ff] at f
  by_contra no
  push Not at no
  have z0 : CommonMate.share (orthGraph x) z a = 0 := by
    unfold CommonMate.share
    rw [if_neg]
    rintro ⟨y, ⟨y1, y2⟩, y3⟩
    exact no y y3 y1 y2
  have b1 : 1 ≤ CommonMate.share (orthGraph x) a z := by unfold CommonMate.both at f; omega
  have ex : ∃ y, CommonMate.Mate (orthGraph x) a y ∧ (orthGraph x).Adj z y := by
    by_contra n; unfold CommonMate.share at b1; rw [if_neg n] at b1; omega
  obtain ⟨y, ⟨ay, ⟨B, hB, aB, yB⟩⟩, zy⟩ := ex
  obtain ⟨w, hw, wa, wy⟩ := third hB a y
  have adj := (mem_bases.1 hB).1
  have hB' : {a, y, w} ∈ bases (orthGraph x) := triangle ay (adj a aB w hw wa.symm) (adj y yB w hw wy.symm)
  have b2 : CommonMate.share (orthGraph x) a z ≤ 1 := by unfold CommonMate.share; split_ifs <;> omega
  have e : CommonMate.Tight (orthGraph x) a z := by
    unfold CommonMate.Tight; rw [ff]; unfold CommonMate.both at f ⊢; omega
  have l := (CommonMate.equality_loads hx hv k hB' zy e).1
  have c : cost (orthGraph x) y z = mul (orthGraph x) z := if_neg fun ⟨t, t1, t2, t3⟩ => no y ay zy ⟨t, t1, t3, t2⟩
  have ly := L x h h30 y
  have p1 : ∀ v ∈ B, 1 ≤ mul (orthGraph x) v := fun v hv => by
    rw [NineOff.mul_eq]; exact Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨hB, hv⟩⟩
  have := p1 a aB; have := p1 y yB; have := p1 w hw
  rw [c] at l
  unfold numB at s
  omega

/-- **Section 2 of the text**, for a present frame or an extra pair that exactly seven bases avoid. -/
theorem sides_of (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {F : Finset V} (A : Axes x F) (s : (off x F).card = 7) : Sides x F := by
  have six := fun a => C.plane x h h30 (x a) (h.ne_zero a)
  refine ⟨s, fun a ha => ?_, fun a ha z hz => ?_, fun a ha z hz e1 e2 => ?_⟩
  · have := (untouched_add A ha).1; have := six a; omega
  · obtain ⟨h1, h2⟩ := untouched_add A ha
    have h2 := h2 z hz
    have h3 := QuadrantSwitches.multiplicity (rays h) (QuadrantSwitches.ks_cannotBeZero h a).2 z
    omega
  · have h1 := (untouched_add A ha).1
    obtain ⟨y, y1, y2, B, b1, b2, b3⟩ := mate_of_tight C.load h h30 (hz a ha) e1 (by omega)
    refine ⟨B, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨b1, fun b hb bt => ?_⟩, y, b3, y1⟩, b2⟩
    exact (hz b hb).2 ((mem_bases.1 b1).1 b bt z b2 (hz b hb).1.symm)

/-- At most one side at the absent third axis. -/
theorem side_absent (C : Cited) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {u w : V} (s : (off x {u, w}).card = 7) {p : E} (hp : p ≠ 0)
    (pu : ⟪p, x u⟫_ℝ = 0) (pw : ⟪p, x w⟫_ℝ = 0) : ((off x {u, w}).filter fun t => ∃ h ∈ t, ⟪p, x h⟫_ℝ = 0).card ≤ 1 := by
  have six := C.plane x h h30 p hp
  have sub : untouched x (allBases x) p ∪ ((off x {u, w}).filter fun t => ∃ h ∈ t, ⟪p, x h⟫_ℝ = 0) ⊆ off x {u, w} := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨t1, t2⟩ := mem_untouched.1 ht
      refine Finset.mem_filter.2 ⟨t1, fun b hb bt => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      exacts [t2 _ bt pu, t2 _ bt pw]
    · exact (Finset.mem_filter.1 ht).1
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint] at this
  · omega
  · rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨k, k1, k2⟩ := (Finset.mem_filter.1 h2).2
    exact (mem_untouched.1 h1).2 k k1 k2

/-! ### A missing side forces a one -/

/-- A base of rays with the property `P` is a base of the part. -/
theorem part_mem (h : IsKS x) (P : V → Prop) [F : Fintype {v // P v}] {t : Finset V} (ht : t ∈ bases (orthGraph x)) (k : ∀ v ∈ t, P v) :
    t.subtype P ∈ bases (orthGraph fun v : {v // P v} => x v) := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [(SixUntouched.part_rays (rays h) P).2, SixUntouched.lift_bases]
  have : SixUntouched.lift (t.subtype P) = t := by unfold SixUntouched.lift; exact Finset.subtype_map_of_mem k
  rw [this]; exact ht

theorem part_card (h : IsKS x) (P : V → Prop) [F : Fintype {v // P v}] {Q : Finset V → Prop} (k : ∀ t ∈ bases (orthGraph x), Q t ↔ ∀ v ∈ t, P v) :
    (bases (orthGraph fun v : {v // P v} => x v)).card = ((bases (orthGraph x)).filter Q).card := by
  obtain rfl : F = Subtype.fintype P := Subsingleton.elim _ _
  rw [← Finset.card_map (Finset.mapEmbedding (Function.Embedding.subtype P)).toEmbedding]
  congr 1
  ext t
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨s, s1, rfl⟩
    rw [(SixUntouched.part_rays (rays h) P).2] at s1
    have b := SixUntouched.lift_bases.1 s1
    exact ⟨b, (k _ b).2 (SixUntouched.forall_lift.2 fun v _ => v.2)⟩
  · rintro ⟨t1, t2⟩
    exact ⟨t.subtype P, part_mem h P t1 ((k t t1).1 t2), Finset.subtype_map_of_mem ((k t t1).1 t2)⟩

/-- If all bases without `u` consist of rays with the property `P`, and `u` is at a right angle to no ray of the part but `w`, then `w` has the colour 1 in every colouring of
the part: otherwise `u` could be added. -/
theorem part_one (h : IsKS x) (P : V → Prop) [F : Fintype {v // P v}] {u w : V} (uw : u ≠ w) (pw : P w) (k : ∀ v, P v → v ≠ w → ¬(orthGraph x).Adj u v)
    (keep : ∀ {t}, t ∈ bases (orthGraph x) → u ∉ t → ∀ v ∈ t, P v) :
    SixUntouched.NoZero (orthGraph fun v : {v // P v} => x v) ⟨w, pw⟩ := by
  intro c c1 c2
  by_contra no
  push Not at no
  have hv := (SixUntouched.noZero_iff (rays h)).2 (QuadrantSwitches.ks_cannotBeZero h w).2
  have fu : ∀ q : {v // P v}, q ∈ c → ¬(orthGraph x).Adj u q.1 := fun q hq ad => k q.1 q.2 (fun e => c2 ((Subtype.ext e : q = ⟨w, pw⟩) ▸ hq)) ad
  obtain ⟨t, t1, t2⟩ := hv (insert u (Subtype.val '' c)) (by
    rintro p (rfl | ⟨p, hp, rfl⟩) q (rfl | ⟨q, hq, rfl⟩)
    · exact fun e => e.1 rfl
    · exact fu q hq
    · exact fun e => fu p hp e.symm
    · exact fun e => c1 p hp q hq ⟨fun e' => e.1 (congrArg Subtype.val e'), e.2⟩) (by
    rintro (e | ⟨q, hq, e⟩)
    · exact uw e.symm
    · exact c2 ((Subtype.ext e : q = ⟨w, pw⟩) ▸ hq))
  have ut : u ∉ t := fun ut => t2 u ut (Or.inl rfl)
  obtain ⟨q, q1, q2⟩ := no _ (part_mem h P t1 (keep t1 ut))
  exact t2 q.1 (Finset.mem_subtype.1 q1) (Or.inr ⟨q, q2, rfl⟩)

set_option maxHeartbeats 1000000 in
/-- **"Remove `x` and its mates.  Every colouring of the remaining rays must give `y` one."**  `u, w` an extra pair without a side at `u`. -/
theorem forced (hc : RayCritical x) {u w : V} (a : Extra (orthGraph x) u w) (s : side x {u, w} u = ∅) :
    ∃ (Y : Type) (_ : Fintype Y) (y : Y → E) (o : Y), BowTies.IsRays y ∧ SixUntouched.NoZero (orthGraph y) o ∧
      Fintype.card Y + 1 + 2 * mul (orthGraph x) u = Fintype.card V ∧ numB y + mul (orthGraph x) u = numB x := by
  have h := hc.ks
  have hx := rays h
  let P : V → Prop := fun v => ¬∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  have keep : ∀ {t}, t ∈ bases (orthGraph x) → u ∉ t → ∀ v ∈ t, P v := by
    rintro t ht ut v vt ⟨t', k1, k2, k3⟩
    have uv : u ≠ v := by rintro rfl; exact ut vt
    have ad := (mem_bases.1 k1).1 u k2 v k3 uv
    by_cases wt : w ∈ t
    · have vw : v ≠ w := by rintro rfl; exact a.2 ⟨t', k1, k2, k3⟩
      exact a.2 ⟨_, triangle a.1 ad ((mem_bases.1 ht).1 w wt v vt vw.symm), by simp, by simp⟩
    · have : t ∈ side x {u, w} u := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, fun b hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption⟩, v, vt, ad⟩
      rw [s] at this; simp at this
  have pw : P w := a.2
  obtain ⟨r1, r2⟩ := SixUntouched.part_rays hx P
  refine ⟨{v // P v}, inferInstance, fun v => x v, ⟨w, pw⟩, r1, ?_, ?_, ?_⟩
  · -- a colouring with `w` at zero would extend
    refine part_one h P a.1.1 pw (fun v k vw ad => ?_) keep
    obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc v
    have ut : u ∉ t := fun ut => k ⟨t, t1, ut, t2⟩
    have wt : w ∉ t := fun wt => a.2 ⟨_, triangle a.1 ad ((mem_bases.1 t1).1 w wt v t2 (Ne.symm vw)), by simp, by simp⟩
    have : t ∈ side x {u, w} u := Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨t1, fun b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption⟩, v, t2, ad⟩
    rw [s] at this; simp at this
  · -- the number of rays
    have e : (Finset.univ.filter fun v => ¬P v) = insert u ((bases (orthGraph x)).filter (fun t => u ∈ t) |>.biUnion fun t => t.erase u) := by
      ext v
      simp only [P, not_not, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨t, t1, t2, t3⟩
        by_cases e : v = u
        exacts [Or.inl e, Or.inr ⟨t, ⟨t1, t2⟩, e, t3⟩]
      · rintro (rfl | ⟨t, ⟨t1, t2⟩, e, t3⟩)
        · obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc v
          exact ⟨t, t1, t2, t2⟩
        · exact ⟨t, t1, t2, t3⟩
    have c : ((bases (orthGraph x)).filter (fun t => u ∈ t) |>.biUnion fun t => t.erase u).card = mul (orthGraph x) u * 2 := by
      rw [NineOff.mul_eq, Finset.card_biUnion, Finset.sum_const_nat (m := 2)]
      · intro t ht
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        rw [Finset.card_erase_of_mem t2, (mem_bases.1 t1).2]
      · intro t ht s hs n
        rw [Function.onFun, Finset.disjoint_left]
        intro v h1 h2
        obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h1
        obtain ⟨-, u3⟩ := Finset.mem_erase.1 h2
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
        exact n (base_eq (NineOff.sq h) t1 s1 u1 u2 t2 u3 s2)
    have tot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) P
    rw [e, Finset.card_insert_of_notMem (by simp), c, Finset.card_univ] at tot
    have k : Fintype.card {v // P v} = (Finset.univ.filter P).card := by rw [Fintype.card_subtype]
    have k' : Fintype.card {v // P v} + 1 + 2 * mul (orthGraph x) u = Fintype.card V := by rw [k]; generalize (Finset.filter P Finset.univ).card = n at tot; omega
    convert k'
  · have b := NineOff.count_one (x := x) u
    rw [← b, numB]
    congr 1
    have pc := part_card h P (Q := fun t => u ∉ t) fun t ht => ⟨keep ht, fun k hu => by
      obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc u
      exact k u hu ⟨t, t1, t2, t2⟩⟩
    convert pc

/-- **Both labels occur on sides** (section 2, "missing third axis"), at ten or fewer bases off `u` and at most 23 rays left, or at most 22 rays left. -/
theorem side_exists (C : Cited) (hc : RayCritical x) {u w : V} (a : Extra (orthGraph x) u w)
    (k : Fintype.card V ≤ 2 * mul (orthGraph x) u + 23 ∨ numB x = mul (orthGraph x) u + 10 ∧ Fintype.card V ≤ 2 * mul (orthGraph x) u + 24) :
    1 ≤ (side x {u, w} u).card := by
  by_contra n
  obtain ⟨Y, _, y, o, y1, y2, y3, y4⟩ := forced hc a (Finset.card_eq_zero.1 (by omega))
  have h23 := C.one Y y o y1 (SixUntouched.alwaysOne_of y2)
  rcases k with k | ⟨k1, k2⟩
  · omega
  · have y1' : Cutting.IsRays y := ⟨y1.ne_zero, y1.not_parallel⟩
    have mm : ∀ t, t ∈ Cutting.bases y ↔ t ∈ bases (orthGraph y) := fun t => by
      rw [Cutting.mem_bases, bases, SimpleGraph.mem_cliqueFinset_iff]; rfl
    have := ForcedCosts.ten_bases_one C.ten y1' (u := o) (by rw [show Cutting.bases y = bases (orthGraph y) from Finset.ext mm]; unfold numB at y4 k1; omega) (fun c hc => by
      by_contra no
      obtain ⟨t, t1, t2⟩ := y2 c (fun p hp q hq => hc.indep p hp q hq) no
      obtain ⟨q, q1, q2⟩ := hc.meets t ((mm t).2 t1)
      exact t2 q q1 q2)
    omega

end EightOffFrame
