import LargePairs.Statement
import SixUntouched.Main
import PentagonCut.Angles

/-! # Section 2 of 057zk -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare free load cost)
open CommonMate (Extra Act Mate share extraDeg both)
open TwoHighStars (Interiors sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open EightOffFrame (off side)
open QuadrantSwitches (untouched allBases mem_untouched)

namespace LargePairs

variable {V : Type} [Fintype V] {x : V → E} {u v : V}

theorem act_symm (k : Act (orthGraph x) u v) : Act (orthGraph x) v u := ⟨k.1.symm, fun a => k.2 a.symm⟩

theorem mem_off {t : Finset V} : t ∈ off x {u, v} ↔ t ∈ bases (orthGraph x) ∧ u ∉ t ∧ v ∉ t := by
  rw [EightOffFrame.off_pair, Finset.mem_filter]

theorem off_symm (u v : V) : off x {u, v} = off x {v, u} := by rw [Finset.pair_comm]

theorem not_both (k : Act (orthGraph x) u v) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (ut : u ∈ t) : v ∉ t := fun vt =>
  k.2 ((mem_bases.1 ht).1 u ut v vt k.1.symm)

/-- The common perpendicular of two rays is unique. -/
theorem common (h : IsKS x) (n : u ≠ v) {y z : V} (a : (orthGraph x).Adj u y) (b : (orthGraph x).Adj v y) (c : (orthGraph x).Adj u z) (d : (orthGraph x).Adj v z) : y = z := by
  by_contra k
  exact NineOff.sq h u y v z n k a b.symm d c.symm

theorem count_off (k : Act (orthGraph x) u v) : (off x {u, v}).card + (mul (orthGraph x) u + mul (orthGraph x) v) = numB x := by
  have h := NineOff.count_set (x := x) (A := {u, v}) (δ := 0) (by
    refine Finset.sum_eq_zero fun t ht => ?_
    have : (({u, v} : Finset V).filter fun z => z ∈ t).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 b1
      rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
      exacts [rfl, absurd b2 (not_both k ht a2), absurd a2 (not_both k ht b2), rfl]
    omega)
  rw [Finset.sum_pair k.1.symm, add_zero] at h
  exact h

section six
variable (E6 : SixUntouched.EveryPlane) (h : IsKS x) (h30 : Fintype.card V ≤ 30) (k : Act (orthGraph x) u v) (s : mul (orthGraph x) u + mul (orthGraph x) v + 6 = numB x)
include E6 h h30 k s

theorem untouched_eq {p : E} (hp : p ≠ 0) (pu : ⟪p, x u⟫_ℝ = 0) (pv : ⟪p, x v⟫_ℝ = 0) : untouched x (allBases x) p = off x {u, v} := by
  have six := E6 x h h30 p hp
  have c := count_off k
  refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) (by omega)
  obtain ⟨t1, t2⟩ := mem_untouched.1 ht
  exact mem_off.2 ⟨t1, fun ut => t2 u ut pu, fun vt => t2 v vt pv⟩

theorem plane {p : E} (hp : p ≠ 0) (pu : ⟪p, x u⟫_ℝ = 0) (pv : ⟪p, x v⟫_ℝ = 0) : ∀ t ∈ off x {u, v}, ∀ z ∈ t, ⟪p, x z⟫_ℝ ≠ 0 := by
  intro t ht
  rw [← untouched_eq E6 h h30 k s hp pu pv] at ht
  exact (mem_untouched.1 ht).2

/-- A base with a ray at a right angle to the common perpendicular contains a centre. -/
theorem centre_in {y z : V} (a : (orthGraph x).Adj u y) (b : (orthGraph x).Adj v y) (c : (orthGraph x).Adj y z) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (zt : z ∈ t) :
    u ∈ t ∨ v ∈ t := by
  by_contra n
  push Not at n
  exact plane E6 h h30 k s (h.ne_zero y) a.symm.2 b.symm.2 t (mem_off.2 ⟨ht, n.1, n.2⟩) z zt c.2

theorem third_mate (hc : RayCritical x) {y : V} (a : (orthGraph x).Adj u y) (b : (orthGraph x).Adj v y) : Mate (orthGraph x) u y ∨ Mate (orthGraph x) v y := by
  obtain ⟨t, ht, yt⟩ := SixUntouched.covered_of hc y
  obtain ⟨d, hd, d1, -⟩ := third ht y y
  rcases centre_in E6 h h30 k s a b ((mem_bases.1 ht).1 y yt d hd d1.symm) ht hd with i | i
  exacts [Or.inl ⟨a, t, ht, i, yt⟩, Or.inr ⟨b, t, ht, i, yt⟩]

/-- The third ray `a` of the base `{u, y, a}` is in no other base. -/
theorem only_base {y a : V} (b : (orthGraph x).Adj v y) (B : {u, y, a} ∈ bases (orthGraph x)) : a ≠ v ∧ ¬(orthGraph x).Adj v a ∧ ∀ t ∈ bases (orthGraph x), a ∈ t → t = {u, y, a} := by
  obtain ⟨uy, ua, ya⟩ := CommonMate.triad B
  have av : a ≠ v := by rintro rfl; exact k.2 ua
  have nv : ¬(orthGraph x).Adj v a := fun va => ya.1 (common h k.1.symm uy b ua va)
  refine ⟨av, nv, fun t ht at' => ?_⟩
  rcases centre_in E6 h h30 k s uy b ya ht at' with i | i
  · exact base_eq (NineOff.sq h) ht B ua.1 i at' (by simp) (by simp)
  · exact absurd ((mem_bases.1 ht).1 v i a at' av.symm) nv

theorem alone {y a : V} (b : (orthGraph x).Adj v y) (B : {u, y, a} ∈ bases (orthGraph x)) : mul (orthGraph x) a = 1 := by
  rw [NineOff.mul_eq, Finset.card_eq_one]
  refine ⟨{u, y, a}, Finset.ext fun t => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun q => (only_base E6 h h30 k s b B).2.2 t q.1 q.2, by rintro rfl; exact ⟨B, by simp⟩⟩

/-- **"`c(w) ≤ 2`"**: for a ray `w` at no right angle to `v` that touches every base of `u`, and is in a base with the common perpendicular of `w` and `v` only if this base
contains `u`. -/
theorem contact_le (L : SixUntouched.LoadBound) {w : V} (a : Act (orthGraph x) w v) (tu : ∀ t ∈ bases (orthGraph x), u ∈ t → ∃ z ∈ t, (orthGraph x).Adj w z)
    (hb : ∀ y b, (orthGraph x).Adj v y → {w, y, b} ∈ bases (orthGraph x) → mul (orthGraph x) u + 1 ≤ mul (orthGraph x) w + mul (orthGraph x) b) :
    (side x {u, v} w).card ≤ 2 := by
  have hx := EightOffFrame.rays h
  have f := CommonMate.first_inequality hx (QuadrantSwitches.ks_cannotBeZero h w).2 a
  have D : Finset (Finset V) := (bases (orthGraph x)).filter fun t => v ∈ t ∧ ∃ z ∈ t, (orthGraph x).Adj w z
  -- the four disjoint kinds of bases
  have cnt : (free (orthGraph x) w).card + mul (orthGraph x) u + (side x {u, v} w).card +
      ((bases (orthGraph x)).filter fun t => v ∈ t ∧ ∃ z ∈ t, (orthGraph x).Adj w z).card ≤ numB x := by
    have e1 : free (orthGraph x) w = (bases (orthGraph x)).filter fun t => ¬∃ z ∈ t, (orthGraph x).Adj w z := by
      unfold free; refine Finset.filter_congr fun t _ => by push Not; rfl
    have e2 : side x {u, v} w = (bases (orthGraph x)).filter fun t => (u ∉ t ∧ v ∉ t) ∧ ∃ z ∈ t, (orthGraph x).Adj w z := by
      unfold EightOffFrame.side; rw [EightOffFrame.off_pair, Finset.filter_filter]
    rw [e1, e2, NineOff.mul_eq, numB, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun t ht => ?_
    by_cases ut : u ∈ t
    · have vt := not_both k ht ut
      have := tu t ht ut
      simp [ut, vt, this]
    · by_cases vt : v ∈ t <;> by_cases z : ∃ z ∈ t, (orthGraph x).Adj w z <;> simp [ut, vt, z]
  have sh : share (orthGraph x) v w ≤ ((bases (orthGraph x)).filter fun t => v ∈ t ∧ ∃ z ∈ t, (orthGraph x).Adj w z).card := by
    unfold share
    split_ifs with q
    · obtain ⟨y, ⟨-, t, t1, t2, t3⟩, y2⟩ := q
      exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨t1, t2, y, t3, y2⟩⟩
    · exact Nat.zero_le _
  have sw : share (orthGraph x) w v ≤ 1 := by unfold share; split_ifs <;> omega
  unfold both at f
  by_contra n
  have s1 : share (orthGraph x) w v = 1 := by omega
  have ex : ∃ y, Mate (orthGraph x) w y ∧ (orthGraph x).Adj v y := by
    by_contra q; unfold share at s1; rw [if_neg q] at s1; omega
  obtain ⟨y, ⟨wy, ⟨B, hB, wB, yB⟩⟩, vy⟩ := ex
  obtain ⟨b, hb1, bw, byy⟩ := third hB w y
  have adj := (mem_bases.1 hB).1
  have hB' : {w, y, b} ∈ bases (orthGraph x) := triangle wy (adj w wB b hb1 bw.symm) (adj y yB b hb1 byy.symm)
  have e : CommonMate.Tight (orthGraph x) w v := by unfold CommonMate.Tight both; omega
  have l := (CommonMate.equality_loads hx (QuadrantSwitches.ks_cannotBeZero h w).2 a hB' vy e).1
  have m := hb y b vy hB'
  have ly := L x h h30 y
  have p1 : ∀ z ∈ B, 1 ≤ mul (orthGraph x) z := fun z hz => by
    rw [NineOff.mul_eq]; exact Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨hB, hz⟩⟩
  have i1 := p1 w wB; have i2 := p1 b hb1; have i3 := p1 y yB
  have my : mul (orthGraph x) v + 1 ≤ cost (orthGraph x) y v + mul (orthGraph x) y := by
    unfold cost
    split_ifs with q
    · obtain ⟨t, t1, t2, t3⟩ := q
      have : 2 ≤ mul (orthGraph x) y := by
        rw [NineOff.mul_eq]
        refine Finset.one_lt_card.2 ⟨B, Finset.mem_filter.2 ⟨hB, yB⟩, t, Finset.mem_filter.2 ⟨t1, t2⟩, ?_⟩
        rintro rfl
        exact a.2 (adj w wB v t3 a.1.symm)
      omega
    · omega
  unfold numB at s
  omega

theorem touch_self {t : Finset V} (ht : t ∈ bases (orthGraph x)) (ut : u ∈ t) : ∃ z ∈ t, (orthGraph x).Adj u z := by
  obtain ⟨d, hd, d1, -⟩ := third ht u u
  exact ⟨d, hd, (mem_bases.1 ht).1 u ut d hd d1.symm⟩

theorem contacts (L : SixUntouched.LoadBound) : (side x {u, v} u).card ≤ 2 := by
  refine contact_le E6 h h30 k s L k (fun t ht ut => touch_self E6 h h30 k s ht ut) fun y b _ B => ?_
  have : 1 ≤ mul (orthGraph x) b := by rw [NineOff.mul_eq]; exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨B, by simp⟩⟩
  omega

theorem contacts' (L : SixUntouched.LoadBound) {y a : V} (b : (orthGraph x).Adj v y) (B : {u, y, a} ∈ bases (orthGraph x)) : (side x {u, v} a).card ≤ 2 := by
  obtain ⟨av, nv, only⟩ := only_base E6 h h30 k s b B
  obtain ⟨uy, ua, ya⟩ := CommonMate.triad B
  refine contact_le E6 h h30 k s L ⟨av.symm, fun q => nv q.symm⟩ (fun t ht ut => ⟨u, ut, ua.symm⟩) fun y' b' vy' B' => ?_
  have e := only _ B' (by simp)
  have : u ∈ ({a, y', b'} : Finset V) := by rw [e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with i | i | i
  · exact absurd i ua.1
  · subst i; exact absurd vy' fun q => k.2 q.symm
  · subst i; have := alone E6 h h30 k s b B; omega

/-- **Each ray is in at most two of the six bases.** -/
theorem twice (L : SixUntouched.LoadBound) (hc : RayCritical x) (z : V) : ((off x {u, v}).filter fun t => z ∈ t).card ≤ 2 := by
  have hx := EightOffFrame.rays h
  have o := SixUntouched.cross_orth (x u) (x v)
  have p0 : BowTies.cross (x u) (x v) ≠ 0 := ProjectedSigns.cross_ne (h.ne_zero u) (h.not_parallel u v k.1.symm)
  generalize BowTies.cross (x u) (x v) = p at o p0
  have pu : ⟪p, x u⟫_ℝ = 0 := by rw [real_inner_comm]; exact o.1
  have pv : ⟪p, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact o.2
  have e := untouched_eq E6 h h30 k s p0 pu pv
  have b := CommonMate.pole_bound hx (QuadrantSwitches.allBases_bases x) p0 (QuadrantSwitches.ks_blocks h p) z
  have c6 := count_off k
  rw [QuadrantSwitches.mult, e] at b
  split_ifs at b with q
  · obtain ⟨g, -, g1, -, -, g2⟩ := q
    have g1 : ⟪p, x g⟫_ℝ = 0 := g1
    have sub : ∀ w, (side x {u, v} w).card ≤ 2 → (orthGraph x).Adj w z → ((off x {u, v}).filter fun t => z ∈ t).card ≤ 2 := fun w hw a =>
      (Finset.card_le_card fun t ht => by
        obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨t1, z, t2, a⟩).trans hw
    have gz : g = z ∨ (orthGraph x).Adj g z := by
      by_cases n : g = z
      exacts [Or.inl n, Or.inr ⟨n, g2⟩]
    have gz : (orthGraph x).Adj g z := gz.resolve_left (by rintro rfl; exact h.ne_zero g (inner_self_eq_zero.1 g2))
    obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc g
    have sw : side x {u, v} v = side x {v, u} v := by unfold EightOffFrame.side; rw [off_symm]
    by_cases gu : g = u
    · subst gu; exact sub g (contacts E6 h h30 k s L) gz
    by_cases gv : g = v
    · subst gv; exact sub g (by rw [sw]; exact contacts E6 h h30 (act_symm k) (by omega) L) gz
    -- the third ray of the base of `g` and a centre is the common perpendicular
    have key : ∀ {c d : V}, c ∈ t → ⟪p, x c⟫_ℝ = 0 → ⟪p, x d⟫_ℝ = 0 → c ≠ d → ¬(orthGraph x).Adj c d → g ≠ c → ∃ y, (orthGraph x).Adj d y ∧ {c, y, g} ∈ bases (orthGraph x) := by
      intro c d ct pc pd cd ncd gc
      obtain ⟨y, hy, yc, yg⟩ := third t1 c g
      have adj := (mem_bases.1 t1).1
      have a1 := adj c ct g t2 gc.symm; have a2 := adj c ct y hy yc.symm; have a3 := adj g t2 y hy yg.symm
      have i := PentagonCut.normal_unique (h.ne_zero c) (h.ne_zero g) p0 a1.2 a2.2 a3.2 (by rw [real_inner_comm]; exact pc) (by rw [real_inner_comm]; exact g1)
        (a := x d) (by rw [real_inner_comm]; exact pd)
      refine ⟨y, ⟨?_, i⟩, triangle a2 a1 a3.symm⟩
      rintro rfl; exact ncd a2
    by_cases ut : u ∈ t
    · obtain ⟨y, y1, y2⟩ := key ut pu pv k.1.symm k.2 gu
      exact sub g (contacts' E6 h h30 k s L y1 y2) gz
    · by_cases vt : v ∈ t
      · obtain ⟨y, y1, y2⟩ := key vt pv pu k.1 (act_symm k).2 gv
        have := contacts' E6 h h30 (act_symm k) (by omega) L y1 y2
        unfold EightOffFrame.side at this; rw [off_symm] at this
        exact sub g this gz
      · exact absurd g1 (plane E6 h h30 k s p0 pu pv t (mem_off.2 ⟨t1, ut, vt⟩) g t2)
  · omega

end six

/-! ### Counting the rays outside one star -/

/-- The rays in a base without `u`. -/
def Out (x : V → E) (u z : V) : Prop := ∃ t ∈ bases (orthGraph x), u ∉ t ∧ z ∈ t

set_option maxHeartbeats 1000000 in
/-- `u` and its private mates are the rays outside. -/
theorem card_out (hc : RayCritical x) (u : V) [F : Fintype {z // Out x u z}] :
    Fintype.card {z // Out x u z} + 1 + 2 * mul (orthGraph x) u = Fintype.card V + sharedMates (orthGraph x) u := by
  have h := hc.ks
  let M := ((bases (orthGraph x)).filter fun t => u ∈ t).biUnion fun t => t.erase u
  have c : M.card = mul (orthGraph x) u * 2 := by
    rw [NineOff.mul_eq, Finset.card_biUnion, Finset.sum_const_nat (m := 2)]
    · intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      rw [Finset.card_erase_of_mem t2, (mem_bases.1 t1).2]
    · intro t ht s hs n
      rw [Function.onFun, Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨u1, u2⟩ := Finset.mem_erase.1 h1
      obtain ⟨-, u3⟩ := Finset.mem_erase.1 h2
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact n (base_eq (NineOff.sq h) t1 s1 u1 u2 t2 u3 s2)
  have memM : ∀ z, z ∈ M ↔ z ≠ u ∧ ∃ t ∈ bases (orthGraph x), u ∈ t ∧ z ∈ t := by
    intro z
    simp only [M, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨t, ⟨t1, t2⟩, t3, t4⟩; exact ⟨t3, t, t1, t2, t4⟩
    · rintro ⟨t3, t, t1, t2, t4⟩; exact ⟨t, ⟨t1, t2⟩, t3, t4⟩
  -- a mate is in two bases exactly if it is in a base without `u`
  have two : ∀ z ∈ M, 2 ≤ mul (orthGraph x) z ↔ Out x u z := by
    intro z hz
    obtain ⟨n, t, t1, t2, t3⟩ := (memM z).1 hz
    rw [NineOff.mul_eq]
    constructor
    · intro k
      obtain ⟨s, hs, sn⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le k) t
      obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
      exact ⟨s, s1, fun us => sn (base_eq (NineOff.sq h) s1 t1 n s2 us t3 t2), s2⟩
    · rintro ⟨s, s1, s2, s3⟩
      exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨s1, s3⟩, t, Finset.mem_filter.2 ⟨t1, t3⟩, by rintro rfl; exact s2 t2⟩
  have e1 : sharedMates (orthGraph x) u = (M.filter (Out x u)).card := by
    unfold sharedMates
    congr 1; ext z
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨-, a, ⟨t, t1, t2, t3⟩, m⟩
      have hz : z ∈ M := (memM z).2 ⟨a.1.symm, t, t1, t2, t3⟩
      exact ⟨hz, (two z hz).1 m⟩
    · rintro ⟨hz, o⟩
      obtain ⟨n, t, t1, t2, t3⟩ := (memM z).1 hz
      exact ⟨Finset.mem_univ _, (mem_bases.1 t1).1 u t2 z t3 n.symm, ⟨t, t1, t2, t3⟩, (two z hz).2 o⟩
  have e2 : (Finset.univ.filter fun z => ¬Out x u z) = insert u (M.filter fun z => ¬Out x u z) := by
    ext z
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨-, o⟩
      by_cases n : z = u
      · exact Or.inl n
      · obtain ⟨t, t1, t2⟩ := SixUntouched.covered_of hc z
        have ut : u ∈ t := by by_contra q; exact o ⟨t, t1, q, t2⟩
        exact Or.inr ⟨(memM z).2 ⟨n, t, t1, ut, t2⟩, o⟩
    · rintro (rfl | ⟨-, o⟩)
      · exact ⟨Finset.mem_univ _, fun ⟨t, _, t2, t3⟩ => t2 t3⟩
      · exact ⟨Finset.mem_univ _, o⟩
  have um : u ∉ M.filter fun z => ¬Out x u z := fun q => ((memM u).1 (Finset.mem_filter.1 q).1).1 rfl
  have f1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (Out x u)
  have f2 := Finset.card_filter_add_card_filter_not (s := M) (Out x u)
  rw [e2, Finset.card_insert_of_notMem um, Finset.card_univ] at f1
  have f3 : Fintype.card {z // Out x u z} = (Finset.univ.filter (Out x u)).card := by rw [Fintype.card_subtype]
  have f4 : (M.filter fun z => ¬Out x u z).card = (Finset.filter (fun a => ¬Out x u a) M).card := rfl
  rw [e1, f3]
  omega

/-- **If at most one neighbour of `u` is left without the bases of `u`, then it is always 1**, so at least 23 rays are left (037b). -/
theorem left_ge (C1 : ForcedOne.OneNeeds 23) (hc : RayCritical x) {u w : V} (uw : u ≠ w) (ow : Out x u w) (one : ∀ z, Out x u z → (orthGraph x).Adj u z → z = w) :
    23 + 2 * mul (orthGraph x) u + 1 ≤ Fintype.card V + sharedMates (orthGraph x) u := by
  have h := hc.ks
  have nz := EightOffFrame.part_one h (Out x u) uw ow (fun z oz n a => n (one z oz a)) fun {t} ht ut z zt => ⟨t, ht, ut, zt⟩
  have := C1 _ _ _ (SixUntouched.part_rays (EightOffFrame.rays h) (Out x u)).1 (SixUntouched.alwaysOne_of nz)
  have := card_out hc u
  omega

/-- **056bm for the nine bases without `u`.** -/
theorem nine_left (H : NineTransfer.ExternalNine) (hc : RayCritical x) {u : V} (e : mul (orthGraph x) u + 9 = numB x) :
    23 + 2 * mul (orthGraph x) u ≤ Fintype.card V + sharedMates (orthGraph x) u := by
  have h := hc.ks
  have r := (SixUntouched.part_rays (EightOffFrame.rays h) (Out x u)).1
  have pc := EightOffFrame.part_card h (Out x u) (Q := fun t => u ∉ t) fun t ht => ⟨fun ut z zt => ⟨t, ht, ut, zt⟩, fun q ut => by
    obtain ⟨s, -, s2, s3⟩ := q u ut; exact s2 s3⟩
  have c1 := NineOff.count_one (x := x) u
  have pc : (bases (orthGraph fun z : {z // Out x u z} => x z)).card = ((bases (orthGraph x)).filter fun t => u ∉ t).card := by rw [pc]; congr
  have := H (fun z : {z // Out x u z} => x z) (x u) ⟨r.ne_zero, r.not_parallel⟩ (by rw [pc]; omega) (fun ⟨z, t, t1, t2, t3⟩ =>
      ⟨_, EightOffFrame.part_mem h (Out x u) t1 fun z zt => ⟨t, t1, t2, zt⟩, Finset.mem_subtype.2 t3⟩) (h.ne_zero u) (fun c c1 c2 => by
    by_contra no
    push Not at no
    obtain ⟨-, hv⟩ := QuadrantSwitches.ks_cannotBeZero h u
    obtain ⟨a, b, d, ab, ad, bd, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable (insert u (Subtype.val '' c)) (by
      rintro p (rfl | ⟨p, hp, rfl⟩) q (rfl | ⟨q, hq, rfl⟩) n
      · exact absurd rfl n
      · exact c1 q hq
      · rw [real_inner_comm]; exact c1 p hp
      · exact fun e => c2 p hp q hq ⟨fun e' => n (congrArg Subtype.val e'), e⟩)
    have ht : {a, b, d} ∈ bases (orthGraph x) := triangle ⟨ab, o1⟩ ⟨ad, o2⟩ ⟨bd, o3⟩
    have ut : u ∉ ({a, b, d} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      exacts [n1 (Or.inl rfl), n2 (Or.inl rfl), n3 (Or.inl rfl)]
    obtain ⟨q, q1, q2⟩ := no _ (EightOffFrame.part_mem h (Out x u) ht fun z zt => ⟨_, ht, ut, zt⟩)
    have q1 := Finset.mem_subtype.1 q1
    simp only [Finset.mem_insert, Finset.mem_singleton] at q1
    rcases q1 with e | e | e
    exacts [n1 (Or.inr ⟨q, q2, e⟩), n2 (Or.inr ⟨q, q2, e⟩), n3 (Or.inr ⟨q, q2, e⟩)])
  have := card_out hc u
  omega

end LargePairs
