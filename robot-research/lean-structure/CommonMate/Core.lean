import CommonMate.Statement
import TwoThreefold.Graph
import QuadrantSwitches.Main

/-! Contacts of a ray `v` in terms of the graph: `t(v)`, and the number `d(z)` of untouched bases through `z`. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies TwoThreefold
open QuadrantSwitches (CannotBeZero allBases untouched mult Horizontal SameGroup Mates meeting osymm)

namespace CommonMate

variable {V : Type} [Fintype V] {x : V → E} {v y z w u : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

section graph
variable {H : SimpleGraph V}

lemma together_symm (h : Together H v y) : Together H y v := by obtain ⟨t, a, b, c⟩ := h; exact ⟨t, a, c, b⟩
lemma Mate.symm (h : Mate H v y) : Mate H y v := ⟨h.1.symm, together_symm h.2⟩
lemma Extra.symm (h : Extra H v y) : Extra H y v := ⟨h.1.symm, fun c => h.2 (together_symm c)⟩
lemma together_mul (h : Together H v y) : 1 ≤ mul H y := by
  obtain ⟨t, a, _, c⟩ := h
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨a, c⟩⟩

/-- **Private mate**: the meaning of `cost = 0`. -/
lemma cost_zero : cost H y u = 0 ↔ (Together H y u ∧ mul H u = 1) ∨ mul H u = 0 := by
  unfold cost
  split_ifs with h
  · have := together_mul h
    exact ⟨fun e => Or.inl ⟨h, by omega⟩, by rintro (⟨-, e⟩ | e) <;> omega⟩
  · exact ⟨Or.inr, by rintro (⟨e, -⟩ | e); exacts [absurd e h, e]⟩

/-- The meaning of `cost = 1`: a mate in two bases or a private extra neighbour. -/
lemma cost_one : cost H y u = 1 ↔ (Together H y u ∧ mul H u = 2) ∨ (¬Together H y u ∧ mul H u = 1) := by
  unfold cost
  split_ifs with h
  · have := together_mul h
    exact ⟨fun e => Or.inl ⟨h, by omega⟩, by rintro (⟨-, e⟩ | ⟨e, -⟩); exacts [by omega, absurd h e]⟩
  · exact ⟨fun e => Or.inr ⟨h, e⟩, by rintro (⟨e, -⟩ | ⟨-, e⟩); exacts [absurd e h, e]⟩

lemma both_symm : both H v z = both H z v := add_comm _ _

lemma mem_pair {a b : V} {t : Finset V} (ht : t ∈ bases H) (ha : a ∈ t) (hb : b ∈ t) (n : a ≠ b) : ∃ c, t = {a, b, c} ∧ H.Adj a b ∧
    H.Adj a c ∧ H.Adj b c := by
  obtain ⟨c, hc, h1, h2⟩ := third ht a b
  have A := (mem_bases.1 ht).1
  refine ⟨c, (Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_).symm, A a ha b hb n, A a ha c hc h1.symm, A b hb c hc h2.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · rw [(mem_bases.1 ht).2, Finset.card_eq_three.2 ⟨a, b, c, n, h1.symm, h2.symm, rfl⟩]

/-- **`t(v) = T - r(v) - k(v)`.** -/
lemma t_eq (sq : NoSquare H) (v : V) : (free H v).card + total H v = (bases H).card := by
  rw [total, ← touched_card sq, free_add_touched]

end graph

lemma sq (hx : IsRays x) : NoSquare G := fun _ _ _ _ ac bd h1 h2 h3 h4 => BowTies.no_ring_of_four hx ac bd h1.2 h2.2 h3.2 h4.2

lemma adj_iff (hx : IsRays x) : (G).Adj v u ↔ Orth x v u := ⟨fun h => h.2, fun h => ⟨QuadrantSwitches.orth_ne hx h, h⟩⟩

lemma free_eq (hx : IsRays x) (v : V) : free G v = untouched x (allBases x) (x v) := by
  ext t
  rw [mem_free, QuadrantSwitches.mem_untouched]
  exact and_congr_right' (forall₂_congr fun u _ => not_congr (adj_iff hx))

lemma act_active (hx : IsRays x) (h : Act G v z) : QuadrantSwitches.Active x (x v) z :=
  ⟨fun o => h.2 ((adj_iff hx).2 o), fun r e => hx.not_parallel v z h.1.symm r e⟩

lemma act_iff (hx : IsRays x) : Act G v z ↔ z ≠ v ∧ ¬Orth x v z := and_congr_right' (not_congr (adj_iff hx))

lemma act_symm (h : Act G v z) : Act G z v := ⟨h.1.symm, fun a => h.2 a.symm⟩

lemma mult_free (hx : IsRays x) : mult x (allBases x) (x v) u = {t ∈ free G v | u ∈ t}.card := by rw [mult, free_eq hx]

/-- The common perpendicular is unique. -/
lemma normal_unique (hx : IsRays x) (h : z ≠ v) {y' : V} (h1 : (G).Adj v y) (h2 : (G).Adj z y) (h3 : (G).Adj v y') (h4 : (G).Adj z y') : y' = y := by
  by_contra n
  exact sq hx v y z y' h.symm (Ne.symm n) h1 h2.symm h4 h3.symm

/-- **`d(z)` is what `z` adds to `k(y)`**, for the common perpendicular `y` of `v` and `z`. -/
lemma mult_cost (hx : IsRays x) (h : Act G v z) (h1 : (G).Adj v y) (h2 : (G).Adj z y) :
    mult x (allBases x) (x v) z = cost G y z := by
  rw [mult_free hx, cost_eq (sq hx) h2.symm]
  congr 1; ext t
  simp only [Finset.mem_filter, mem_free]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c, fun d => b y d h1⟩
  · rintro ⟨a, c, d⟩
    refine ⟨⟨a, fun q hq o => d ?_⟩, c⟩
    have : z ≠ q := by rintro rfl; exact h.2 o
    rw [← normal_unique hx h.1 h1 h2 o ((mem_bases.1 a).1 z c q hq this)]; exact hq

/-- Without a common perpendicular `d(z) = r(z)`. -/
lemma mult_none (hx : IsRays x) (h : Act G v z) (hn : ∀ y, (G).Adj v y → ¬(G).Adj z y) : mult x (allBases x) (x v) z = mul G z := by
  rw [mult_free hx, mul, SixResidual.times]
  congr 1; ext t
  simp only [Finset.mem_filter, mem_free]
  refine ⟨fun a => ⟨a.1.1, a.2⟩, fun a => ⟨⟨a.1, fun q hq o => hn q o ?_⟩, a.2⟩⟩
  exact (mem_bases.1 a.1).1 z a.2 q hq (by rintro rfl; exact h.2 o)

lemma share_eq (hx : IsRays x) (h : Act G v z) (h1 : (G).Adj v y) (h2 : (G).Adj z y) : share G v z = if Together G v y then 1 else 0 := by
  unfold share
  refine if_congr ⟨?_, fun t => ⟨y, ⟨h1, t⟩, h2⟩⟩ rfl rfl
  rintro ⟨y', m, o⟩
  exact normal_unique hx h.1 h1 h2 m.1 o ▸ m.2

lemma share_none (hn : ∀ y, (G).Adj v y → ¬(G).Adj z y) : share G v z = 0 := if_neg fun ⟨y, m, o⟩ => hn y m.1 o

lemma share_le (a b : V) : share G a b ≤ 1 := by unfold share; split_ifs <;> simp

/-- **`d(z) = r(z) - [z, y are mates]`.** -/
lemma mult_share (hx : IsRays x) (h : Act G v z) : mult x (allBases x) (x v) z + share G z v = mul G z := by
  by_cases hn : ∃ y, (G).Adj v y ∧ (G).Adj z y
  · obtain ⟨y, h1, h2⟩ := hn
    rw [mult_cost hx h h1 h2, share_eq hx (act_symm h) h2 h1, cost]
    by_cases t : Together G z y
    · have := together_mul (together_symm t)
      rw [if_pos (together_symm t), if_pos t]; omega
    · rw [if_neg (fun c => t (together_symm c)), if_neg t]; rfl
  · push Not at hn
    rw [mult_none hx h hn, share_none (fun y a b => hn y b a)]; rfl

/-! ### The bound for `d(z)` -/

/-- **From any direction `p`**: `d(z) + 4 ≤ t`, or `d(z) + 3 = t` and `z` has a horizontal neighbour with a horizontal partner. -/
theorem pole_bound {T : Finset (Finset V)} {p : E} (hx : IsRays x) (hT : QuadrantSwitches.Bases x T) (hp : p ≠ 0)
    (hB : QuadrantSwitches.Blocks x T p) (z : V) :
    mult x T p z + 4 ≤ (untouched x T p).card + if ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h z then 1 else 0 := by
  split_ifs with c
  · have := QuadrantSwitches.mult_le hx hT hp hB z; omega
  by_contra hlt
  have := QuadrantSwitches.mult_le hx hT hp hB z
  obtain ⟨h, h', -, -, -, a, b, c1, c2, -⟩ := QuadrantSwitches.top_structure hx hT hp hB (u := z) (by omega)
  exact c ⟨h, h', a, b, c1, c2⟩

/-- **The first inequality of (1)**: `t(v) ≥ r(z) + 4 - a`. -/
theorem first (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) : mul G z + 4 ≤ (free G v).card + both G v z := by
  have b := pole_bound hx (QuadrantSwitches.allBases_bases x) (hx.ne_zero v) hv.blocks z
  rw [← free_eq hx] at b
  have e := mult_share hx h
  have : (if ∃ h h', Horizontal x (x v) h ∧ Horizontal x (x v) h' ∧ Orth x h h' ∧ Orth x h z then 1 else 0) ≤ share G v z := by
    split_ifs with c
    · obtain ⟨y, y', a, b, c, d⟩ := c
      have h1 : (G).Adj v y := (adj_iff hx).2 a
      rw [share, if_pos ⟨y, ⟨h1, _, triangle h1 ((adj_iff hx).2 b) ((adj_iff hx).2 c), by simp, by simp⟩, ((adj_iff hx).2 d).symm⟩]
    · exact Nat.zero_le _
  unfold both; omega

/-! ### Equality -/

/-- Another neighbour of `y` is active, if it is not in the base of `v` and `y`. -/
lemma other_act (hx : IsRays x) (h1 : (G).Adj v y) (hu : (G).Adj y u) (n : u ≠ v) (hn : ∀ w, (G).Adj v w → (G).Adj y w → u ≠ w) : Act G v u :=
  ⟨n, fun a => hn u a hu rfl⟩

/-- **Equality, `y` an extra neighbour of `v`**: the other neighbours of `y` add nothing to `k(y)`. -/
theorem tight_extra (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) (h1 : Extra G v y) (h2 : (G).Adj z y) (e : Tight G v z)
    (n1 : u ≠ v) (n2 : u ≠ z) (hu : (G).Adj y u) : cost G y u = 0 := by
  have hT := QuadrantSwitches.allBases_bases x
  have hp := hx.ne_zero v
  have m := QuadrantSwitches.unpaired_bound hx hv (h := y) h1.1.2 fun h' a b => h1.2
    ⟨_, triangle h1.1 ((adj_iff hx).2 a) ((adj_iff hx).2 b), by simp, by simp⟩
  have s := QuadrantSwitches.sum_neighbours hx hT hp (h := y) h1.1.2
  rw [← free_eq hx] at m
  have d := mult_share hx h
  have a0 : share G v z = 0 := by rw [share_eq hx h h1.1 h2, if_neg h1.2]
  have a := other_act hx h1.1 hu n1 fun w a b => by
    rintro rfl; exact h1.2 ⟨_, triangle h1.1 a b, by simp, by simp⟩
  rw [← mult_cost hx a h1.1 hu.symm]
  have le : mult x (allBases x) (x v) z + mult x (allBases x) (x v) u ≤ meeting x (allBases x) (x v) y := by
    rw [← s, ← Finset.sum_pair n2.symm]
    refine Finset.sum_le_sum_of_subset fun q hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [Finset.mem_filter]
    rcases hq with rfl | rfl
    exacts [⟨Finset.mem_univ _, h2.symm.2⟩, ⟨Finset.mem_univ _, hu.2⟩]
  unfold Tight both at e
  omega

/-- **Equality, `y` a mate of `v`**, `B = {v, y, w}` their base. -/
theorem tight_mate (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) (hB : {v, y, w} ∈ bases G) (vy : (G).Adj v y) (vw : (G).Adj v w)
    (yw : (G).Adj y w) (h2 : (G).Adj z y) (e : Tight G v z) :
    (∀ s ∈ free G v, ∃ u ∈ s, (G).Adj y u ∨ (G).Adj w u) ∧
    (∃ u, (G).Adj y u ∧ u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ cost G y u = 1 ∧ ∀ u', (G).Adj y u' → u' ≠ v → u' ≠ w → u' ≠ z → u' ≠ u → cost G y u' = 0) ∧
    ∃ u₁ u₂, u₁ ≠ u₂ ∧ (G).Adj w u₁ ∧ (G).Adj w u₂ ∧ u₁ ≠ v ∧ u₁ ≠ y ∧ u₂ ≠ v ∧ u₂ ≠ y ∧ cost G w u₁ = 1 ∧ cost G w u₂ = 1 ∧
      ∀ u', (G).Adj w u' → u' ≠ v → u' ≠ y → u' ≠ u₁ → u' ≠ u₂ → cost G w u' = 0 := by
  have hT := QuadrantSwitches.allBases_bases x
  have hp := hx.ne_zero v
  have d := mult_share hx h
  have a1 : share G v z = 1 := by rw [share_eq hx h vy h2, if_pos ⟨_, hB, by simp, by simp⟩]
  have top : mult x (allBases x) (x v) z + 3 = (untouched x (allBases x) (x v)).card := by
    rw [← free_eq hx]; unfold Tight both at e; omega
  obtain ⟨h0, h', y', z₁, z₂, hh, hh', o, o1, o2, o3, o4, n1, n2, d1, d2, d3, only, all⟩ :=
    QuadrantSwitches.top_structure hx hT hp hv.blocks top
  have za := act_active hx h
  obtain rfl := QuadrantSwitches.foot_unique hx hp za (vy.2 : Horizontal x (x v) y) hh h2.symm.2 o1
  obtain rfl := QuadrantSwitches.mate_unique hx hp hh (vw.2 : Horizontal x (x v) w) hh' yw.2 o
  -- the neighbours of `y` and of `w` outside the base are members of the group
  have third : ∀ u, (G).Adj v u → (G).Adj y u → u = w := fun u a b => by
    by_contra n; exact sq hx v u y w vy.ne n a b.symm yw vw.symm
  have third' : ∀ u, (G).Adj v u → (G).Adj w u → u = y := fun u a b => by
    by_contra n; exact sq hx v u w y vw.ne n a b.symm yw.symm vy.symm
  have gy : ∀ u, (G).Adj y u → u ≠ v → u ≠ w → Act G v u ∧ SameGroup x (x v) z u ∧ mult x (allBases x) (x v) u = cost G y u := by
    intro u a b c
    have A : Act G v u := ⟨b, fun q => c (third u q a)⟩
    exact ⟨A, ⟨za, act_active hx A, Or.inr ⟨y, y, Mates.refl hh, o1, a.2⟩⟩, mult_cost hx A vy a.symm⟩
  have gw : ∀ u, (G).Adj w u → u ≠ v → u ≠ y → Act G v u ∧ SameGroup x (x v) z u ∧ mult x (allBases x) (x v) u = cost G w u := by
    intro u a b c
    have A : Act G v u := ⟨b, fun q => c (third' u q a)⟩
    exact ⟨A, ⟨za, act_active hx A, Or.inr ⟨y, w, ⟨hh, hh', Or.inr o⟩, o1, a.2⟩⟩, mult_cost hx A vw a.symm⟩
  -- a ray at right angles to both `y` and `w` is `v`
  have cross : ∀ u, (G).Adj y u → (G).Adj w u → u = v := fun u a b => by
    by_contra n; exact sq hx y u w v yw.ne n a b.symm vw.symm vy
  have ac : ∀ u, mult x (allBases x) (x v) u = 1 → u ≠ v ∧ u ≠ w ∧ u ≠ y := fun u hu => by
    have A := QuadrantSwitches.mult_active hx hT (by omega : mult x (allBases x) (x v) u ≠ 0)
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact A.2 1 (one_smul ℝ _).symm
    · exact A.1 hh'
    · exact A.1 hh
  have A1 : (G).Adj y y' := (adj_iff hx).2 o2
  have A2 : (G).Adj w z₁ := (adj_iff hx).2 o3
  have A3 : (G).Adj w z₂ := (adj_iff hx).2 o4
  obtain ⟨p1, p2, p3⟩ := ac _ d1
  obtain ⟨q1, q2, q3⟩ := ac _ d2
  obtain ⟨r1, r2, r3⟩ := ac _ d3
  refine ⟨fun s hs => ?_, ⟨y', A1, p1, p2, n1.symm, ?_, fun u a b c d' f => ?_⟩, z₁, z₂, n2, A2, A3, q1, q3, r1, r3, ?_, ?_, fun u a b c d' f => ?_⟩
  · obtain ⟨u, hu, g⟩ := all s (free_eq hx v ▸ hs)
    have m0 : mult x (allBases x) (x v) u ≠ 0 := Finset.card_ne_zero.2 ⟨s, Finset.mem_filter.2 ⟨free_eq hx v ▸ hs, hu⟩⟩
    refine ⟨u, hu, ?_⟩
    rcases only u g m0 with rfl | rfl | rfl | rfl
    exacts [Or.inl h2.symm, Or.inl A1, Or.inr A2, Or.inr A3]
  · rw [← (gy _ A1 p1 p2).2.2, d1]
  · obtain ⟨-, g, m⟩ := gy u a b c
    rw [← m]; by_contra m0
    rcases only u g m0 with rfl | rfl | rfl | rfl
    exacts [d' rfl, f rfl, q1 (cross _ a A2), r1 (cross _ a A3)]
  · rw [← (gw _ A2 q1 q3).2.2, d2]
  · rw [← (gw _ A3 r1 r3).2.2, d3]
  · obtain ⟨-, g, m⟩ := gw u a b c
    rw [← m]; by_contra m0
    rcases only u g m0 with rfl | rfl | rfl | rfl
    exacts [b (cross _ h2.symm a), b (cross _ A1 a), d' rfl, f rfl]

end CommonMate
