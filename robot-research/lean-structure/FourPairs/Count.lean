import FourPairs.Statement
import TwoSidedRepairs.Main

/-!
# Section 1: at least four pairs through `Y` are exactly four, among exactly five, and the fourteen outer slots are different rays
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting NineRequired TwoSidedRepairs

set_option linter.unusedSectionVars false

namespace FourPairs

variable {V : Type} {x : V → E} {v Y : V} {F : Finset (Finset V)}

/-- All right angles are kept. -/
def Rt (x : V → E) (a b : V) : Prop := ⟪x a, x b⟫_ℝ = 0

theorem rt_retained : Retained x (Rt x) := ⟨fun a b h => by unfold Rt at *; rw [real_inner_comm]; exact h, fun _ _ h => h⟩

theorem forbids_of (hf : Forces x F v) : Forbids (Rt x) F v := fun c h1 h2 => hf c h2 h1

/-- The active rays of a base. -/
noncomputable def act (x : V → E) (v : V) (t : Finset V) : Finset V := t.filter fun a => ⟪x v, x a⟫_ℝ ≠ 0

theorem mem_act {t : Finset V} {a : V} : a ∈ act x v t ↔ a ∈ t ∧ ⟪x v, x a⟫_ℝ ≠ 0 := Finset.mem_filter

theorem comm0 {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

theorem base_orth {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 := (ht.isClique ha hb h).2

/-- A ray at a right angle to two rays of a base lies in it. -/
theorem mem_of_two (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {a b y : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) (h1 : ⟪x y, x a⟫_ℝ = 0)
    (h2 : ⟪x y, x b⟫_ℝ = 0) : y ∈ t := by
  by_contra hy
  exact h (separate hx ht hy ha hb h1 h2)

/-- Two bases with two common rays are equal. -/
theorem base_eq (hx : IsRays x) {s t : Finset V} (hs : IsBase x s) (ht : IsBase x t) {a b : V} (h : a ≠ b) (h1 : a ∈ s) (h2 : b ∈ s) (h3 : a ∈ t)
    (h4 : b ∈ t) : s = t := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [hs.card_eq, ht.card_eq])
  by_cases ya : y = a
  · exact ya ▸ h3
  by_cases yb : y = b
  · exact yb ▸ h4
  exact mem_of_two hx ht h3 h4 h (base_orth hs hy h1 ya) (base_orth hs hy h2 yb)

/-- The setting: nine bases that miss `v` and forbid `v` at one; `Y` is a ray at a right angle to `v`. -/
structure Nine (x : V → E) (v : V) (F : Finset (Finset V)) (Y : V) : Prop where
  rays : IsRays x
  base : ∀ t ∈ F, IsBase x t ∧ v ∉ t
  forces : Forces x F v
  nine : F.card = 9
  hor : ⟪x v, x Y⟫_ℝ = 0

theorem mem_through {t : Finset V} : t ∈ through F Y ↔ t ∈ F ∧ Y ∈ t := Finset.mem_filter

theorem mem_pairs {t : Finset V} : t ∈ ActivePairs.pairs x v F ↔ t ∈ F ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0 := Finset.mem_filter

/-- The active ends of the pairs through `Y`. -/
noncomputable def inner' (x : V → E) (v : V) (F : Finset (Finset V)) (Y : V) : Finset V := (through F Y).biUnion (act x v)

/-- The other active rays of the other bases. -/
noncomputable def outer (x : V → E) (v : V) (F : Finset (Finset V)) (Y : V) : Finset V := (F \ through F Y).biUnion (act x v) \ inner' x v F Y

namespace Nine

variable (N : Nine x v F Y)
include N

theorem through_pairs : through F Y ⊆ ActivePairs.pairs x v F := fun t ht => by
  obtain ⟨h1, h2⟩ := mem_through.1 ht
  exact mem_pairs.2 ⟨h1, Y, h2, N.hor⟩

theorem card_act {t : Finset V} (ht : t ∈ F) : (act x v t).card = if t ∈ ActivePairs.pairs x v F then 2 else 3 := by
  obtain ⟨h1, h2⟩ := N.base t ht
  split_ifs with h
  · obtain ⟨-, a, ha, h0⟩ := mem_pairs.1 h
    have : act x v t = t.erase a := by
      ext b
      rw [mem_act, Finset.mem_erase]
      constructor
      · rintro ⟨hb, k⟩; exact ⟨fun e => k (e ▸ h0), hb⟩
      · rintro ⟨n, hb⟩; exact ⟨hb, fun k => n (separate N.rays h1 h2 hb ha k h0)⟩
    rw [this, Finset.card_erase_of_mem ha, h1.card_eq]
  · have : act x v t = t := Finset.filter_true_of_mem fun a ha k => h (mem_pairs.2 ⟨ht, a, ha, k⟩)
    rw [this, h1.card_eq]

/-- An inner ray: active, in a base through `Y`. -/
theorem mem_inner {g : V} : g ∈ inner' x v F Y ↔ ∃ t ∈ through F Y, g ∈ t ∧ ⟪x v, x g⟫_ℝ ≠ 0 := by
  simp only [inner', Finset.mem_biUnion, mem_act]

theorem inner_orth {g : V} (hg : g ∈ inner' x v F Y) : ⟪x g, x Y⟫_ℝ = 0 ∧ g ≠ Y := by
  obtain ⟨t, ht, h1, h2⟩ := N.mem_inner.1 hg
  have n : g ≠ Y := fun e => h2 (e ▸ N.hor)
  exact ⟨base_orth (N.base t (mem_through.1 ht).1).1 h1 (mem_through.1 ht).2 n, n⟩

theorem mem_outer {o : V} : o ∈ outer x v F Y ↔ (∃ B ∈ F, Y ∉ B ∧ o ∈ B ∧ ⟪x v, x o⟫_ℝ ≠ 0) ∧ o ∉ inner' x v F Y := by
  simp only [outer, Finset.mem_sdiff, Finset.mem_biUnion, mem_act, mem_through]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨B, ⟨h1, h2⟩, h3⟩; exact ⟨B, h1, fun h => h2 ⟨h1, h⟩, h3⟩
  · rintro ⟨B, h1, h2, h3⟩; exact ⟨B, ⟨h1, fun h => h2 h.2⟩, h3⟩

/-- **An outer ray is at a right angle to at most one inner ray.** -/
theorem uniq {o g g' : V} (ho : o ∈ outer x v F Y) (hg : g ∈ inner' x v F Y) (hg' : g' ∈ inner' x v F Y) (h : ⟪x g, x o⟫_ℝ = 0) (h' : ⟪x g', x o⟫_ℝ = 0) :
    g = g' := by
  by_contra n
  obtain ⟨⟨B, -, -, -, a⟩, -⟩ := N.mem_outer.1 ho
  exact BowTies.no_ring_of_four (bowRays N.rays) (a := o) (b := g) (c := Y) (d := g') (fun e => a (e ▸ N.hor)) n (comm0 h) (N.inner_orth hg).1
    (comm0 (N.inner_orth hg').1) h'

/-- The base through `Y` of an inner ray is determined. -/
theorem base_uniq {s t : Finset V} {g : V} (hs : s ∈ through F Y) (ht : t ∈ through F Y) (h1 : g ∈ s) (h2 : g ∈ t) (n : g ≠ Y) : s = t :=
  base_eq N.rays (N.base s (mem_through.1 hs).1).1 (N.base t (mem_through.1 ht).1).1 n h1 (mem_through.1 hs).2 h2 (mem_through.1 ht).2

/-- Blockers of an inner ray are outer rays. -/
theorem blocker_outer {t : Finset V} (ht : t ∈ through F Y) {g y : V} (hg : g ∈ act x v t) (h : Blocker x v (Rt x) F t g y) :
    y ∈ outer x v F Y ∧ ⟪x g, x y⟫_ℝ = 0 := by
  obtain ⟨tF, Yt⟩ := mem_through.1 ht
  obtain ⟨gt, ga⟩ := mem_act.1 hg
  obtain ⟨h1, h2, B, hB, d, yB⟩ := h
  refine ⟨N.mem_outer.2 ⟨⟨B, hB, Finset.disjoint_left.1 d Yt, yB, h1⟩, fun hy => ?_⟩, h2⟩
  have k := (N.inner_orth hy).1
  exact Finset.disjoint_left.1 d (mem_of_two N.rays (N.base t tF).1 gt Yt (fun e => ga (e ▸ N.hor)) (comm0 h2) k) yB

/-- The blockers of an inner ray. -/
theorem sum_blockers : ∑ g ∈ inner' x v F Y, ((outer x v F Y).filter fun o => ⟪x g, x o⟫_ℝ = 0).card ≤ (outer x v F Y).card := by
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_card (Finset.biUnion_subset.2 fun g _ => Finset.filter_subset _ _)
  · intro g hg g' hg' n
    rw [Function.onFun, Finset.disjoint_left]
    intro o h h'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    exact n (N.uniq h1 hg hg' h2 (Finset.mem_filter.1 h').2)

theorem act_disj : (through F Y : Set (Finset V)).PairwiseDisjoint (act x v) := by
  intro s hs t ht n
  rw [Function.onFun, Finset.disjoint_left]
  intro g h h'
  obtain ⟨h1, h2⟩ := mem_act.1 h
  exact n (N.base_uniq hs ht h1 (mem_act.1 h').1 fun e => h2 (e ▸ N.hor))

/-- **At least four outer rays for each pair, two less for an exceptional one.** -/
theorem four_each : 4 * (through F Y).card ≤ (outer x v F Y).card + 2 * (exceptional x v F (Blocker x v (Rt x) F)).card := by
  have s := N.sum_blockers
  rw [inner', Finset.sum_biUnion N.act_disj] at s
  have k : ∀ t ∈ through F Y, 4 ≤ (∑ g ∈ act x v t, ((outer x v F Y).filter fun o => ⟪x g, x o⟫_ℝ = 0).card) +
      if t ∈ exceptional x v F (Blocker x v (Rt x) F) then 2 else 0 := by
    intro t ht
    have tF := (mem_through.1 ht).1
    have c2 : (act x v t).card = 2 := by rw [N.card_act tF, ite_eq_left (N.through_pairs ht)]
    have one : ∀ g ∈ act x v t, 1 ≤ ((outer x v F Y).filter fun o => ⟪x g, x o⟫_ℝ = 0).card := fun g hg => by
      obtain ⟨y, hy⟩ := exists_blocker N.rays N.base rt_retained (forbids_of N.forces) N.nine tF (mem_act.1 hg).1 (mem_act.1 hg).2
      exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 (N.blocker_outer ht hg hy)⟩
    split_ifs with h
    · have := Finset.card_nsmul_le_sum _ _ _ one
      rw [c2] at this; simp at this; omega
    · have two : ∀ g ∈ act x v t, 2 ≤ ((outer x v F Y).filter fun o => ⟪x g, x o⟫_ℝ = 0).card := fun g hg => by
        obtain ⟨y, hy, s1⟩ := both_sides (N.through_pairs ht) h (mem_act.1 hg).1 (mem_act.1 hg).2 (mem_through.1 ht).2 N.hor true
        obtain ⟨z, hz, s2⟩ := both_sides (N.through_pairs ht) h (mem_act.1 hg).1 (mem_act.1 hg).2 (mem_through.1 ht).2 N.hor false
        refine Finset.one_lt_card.2 ⟨y, Finset.mem_filter.2 (N.blocker_outer ht hg hy), z, Finset.mem_filter.2 (N.blocker_outer ht hg hz), fun e => ?_⟩
        subst e
        simp only [Side, ite_true, Bool.false_eq_true, ite_false] at s1 s2
        exact lt_asymm s1 s2
      have := Finset.card_nsmul_le_sum _ _ _ two
      rw [c2] at this; simp at this; omega
  have k2 := Finset.sum_le_sum k
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at k2
  have k3 : ((through F Y).filter fun t => t ∈ exceptional x v F (Blocker x v (Rt x) F)).card ≤ (exceptional x v F (Blocker x v (Rt x) F)).card :=
    Finset.card_le_card fun t ht => (Finset.mem_filter.1 ht).2
  omega

/-- **Inequality (1)**: contacts of a base through `Y` are determined by their outer end, the others by two of the other bases. -/
theorem kept_le_outer : (kept x v (Rt x) F).card ≤ (outer x v F Y).card + (F.card - (through F Y).card).choose 2 := by
  have sub : through F Y ⊆ F := Finset.filter_subset _ _
  have k : ∀ s ∈ kept x v (Rt x) F, s ∉ ActivePairs.contacts x v (F \ through F Y) → ∃ g ∈ inner' x v F Y, ∃ o ∈ outer x v F Y, s = s(g, o) ∧ ⟪x g, x o⟫_ℝ = 0 := by
    intro s hs hn
    obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨-, a, b, rfl, A, hA, B, hB, c⟩ := Finset.mem_filter.1 hs
    by_cases YA : Y ∈ A
    · have tA := mem_through.2 ⟨hA, YA⟩
      have := N.blocker_outer tA (mem_act.2 ⟨c.memA, c.actA⟩) ⟨c.actB, c.orth, B, hB, c.disj, c.memB⟩
      exact ⟨a, N.mem_inner.2 ⟨A, tA, c.memA, c.actA⟩, b, this.1, rfl, this.2⟩
    by_cases YB : Y ∈ B
    · have tB := mem_through.2 ⟨hB, YB⟩
      have := N.blocker_outer tB (mem_act.2 ⟨c.memB, c.actB⟩) ⟨c.actA, comm0 c.orth, A, hA, c.disj.symm, c.memA⟩
      exact ⟨b, N.mem_inner.2 ⟨B, tB, c.memB, c.actB⟩, a, this.1, Sym2.eq_swap, this.2⟩
    · exact absurd (ActivePairs.mem_contacts.2 ⟨A, Finset.mem_sdiff.2 ⟨hA, fun h => YA (mem_through.1 h).2⟩, B,
        Finset.mem_sdiff.2 ⟨hB, fun h => YB (mem_through.1 h).2⟩, c⟩) hn
  have c2 := ActivePairs.contacts_le (F := F \ through F Y) N.rays fun t ht => N.base t (Finset.mem_sdiff.1 ht).1
  rw [Finset.card_sdiff_of_subset sub] at c2
  have c1 : ((kept x v (Rt x) F).filter fun s => s ∉ ActivePairs.contacts x v (F \ through F Y)).card ≤ (outer x v F Y).card := by
    have : Nonempty V := ⟨v⟩
    choose! g hg o ho e or using k
    have mk : ∀ {s}, s ∈ (kept x v (Rt x) F).filter (fun s => s ∉ ActivePairs.contacts x v (F \ through F Y)) → s ∈ kept x v (Rt x) F ∧
      s ∉ ActivePairs.contacts x v (F \ through F Y) := fun h => Finset.mem_filter.1 h
    refine Finset.card_le_card_of_injOn o (fun s hs => ho s (mk hs).1 (mk hs).2) fun s hs s' hs' h => ?_
    have h1 := or s (mk hs).1 (mk hs).2
    have h2 := or s' (mk hs').1 (mk hs').2
    rw [e s (mk hs).1 (mk hs).2, e s' (mk hs').1 (mk hs').2, ← h, N.uniq (ho s (mk hs).1 (mk hs).2) (hg s (mk hs).1 (mk hs).2) (hg s' (mk hs').1 (mk hs').2) h1 (h ▸ h2)]
  have c3 := Finset.card_filter_add_card_filter_not (s := kept x v (Rt x) F) fun s => s ∈ ActivePairs.contacts x v (F \ through F Y)
  have c4 : ((kept x v (Rt x) F).filter fun s => s ∈ ActivePairs.contacts x v (F \ through F Y)).card ≤ (ActivePairs.contacts x v (F \ through F Y)).card :=
    Finset.card_le_card fun s hs => (Finset.mem_filter.1 hs).2
  omega

/-- The slots of the other bases. -/
theorem sum_act : ∑ t ∈ F \ through F Y, (act x v t).card + 2 * (through F Y).card + (ActivePairs.pairs x v F).card = 27 := by
  have sub : through F Y ⊆ F := Finset.filter_subset _ _
  have s1 : ∑ t ∈ F, (act x v t).card + (ActivePairs.pairs x v F).card = 27 := by
    have : ∀ t ∈ F, (act x v t).card + (if t ∈ ActivePairs.pairs x v F then 1 else 0) = 3 := fun t ht => by rw [N.card_act ht]; split_ifs <;> rfl
    have := Finset.sum_congr rfl this
    rw [Finset.sum_add_distrib, Finset.sum_const, N.nine, Finset.sum_ite_mem, Finset.inter_eq_right.2 pairs_sub, Finset.sum_const, smul_eq_mul, mul_one, smul_eq_mul] at this
    omega
  have s2 : ∑ t ∈ through F Y, (act x v t).card = 2 * (through F Y).card := by
    rw [Finset.sum_congr rfl fun t ht => by rw [N.card_act (sub ht), ite_eq_left (N.through_pairs ht)], Finset.sum_const, smul_eq_mul, mul_comm]
  have := Finset.sum_sdiff (f := fun t => (act x v t).card) sub
  omega

theorem outer_le : (outer x v F Y).card ≤ ∑ t ∈ F \ through F Y, (act x v t).card :=
  (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_biUnion_le

/-- **Another horizontal ray is needed**: some pair does not use `Y`.  (Here 027c suffices; the text cites 057c.) -/
theorem exists_other : ∃ t ∈ ActivePairs.pairs x v F, Y ∉ t := by
  by_contra hcon
  push Not at hcon
  -- a set of rays without right angle that meets all bases and does not contain `Y`
  obtain ⟨c, c1, c2, c3⟩ : ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ (Y ∉ c ∨ ActivePairs.pairs x v F = ∅) := by
    rcases (ActivePairs.pairs x v F).eq_empty_or_nonempty with h | ⟨t, ht⟩
    · -- no pairs at all: any colouring of the bases
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < F.card by rw [N.nine]; norm_num)
      obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(N.base t ht).1.card_eq]; norm_num)
      obtain ⟨c, c1, c2, c3⟩ := exists_choice (F := F.filter fun s => g ∉ s) N.rays (v := g)
        (fun s hs => ⟨(N.base s (Finset.mem_filter.1 hs).1).1, (Finset.mem_filter.1 hs).2⟩) (by
          have : F.filter (fun s => g ∉ s) ⊆ F.erase t := fun s hs => Finset.mem_erase.2 ⟨fun e => (Finset.mem_filter.1 hs).2 (e ▸ hg), (Finset.mem_filter.1 hs).1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem ht, N.nine] at this; exact this)
      refine ⟨c, c1, fun s hs => ?_, Or.inr h⟩
      by_cases gs : g ∈ s
      · exact ⟨g, gs, c2⟩
      · exact c3 s (Finset.mem_filter.2 ⟨hs, gs⟩)
    · have tF := (mem_pairs.1 ht).1
      obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < (act x v t).card by rw [N.card_act tF, ite_eq_left ht]; norm_num)
      obtain ⟨hg, ga⟩ := mem_act.1 hg
      obtain ⟨c, c1, c2, c3⟩ := exists_choice (F := F.filter fun s => g ∉ s) N.rays (v := g)
        (fun s hs => ⟨(N.base s (Finset.mem_filter.1 hs).1).1, (Finset.mem_filter.1 hs).2⟩) (by
          have : F.filter (fun s => g ∉ s) ⊆ F.erase t := fun s hs => Finset.mem_erase.2 ⟨fun e => (Finset.mem_filter.1 hs).2 (e ▸ hg), (Finset.mem_filter.1 hs).1⟩
          have := Finset.card_le_card this
          rw [Finset.card_erase_of_mem tF, N.nine] at this; exact this)
      refine ⟨c, c1, fun s hs => ?_, Or.inl fun hY => ?_⟩
      · by_cases gs : g ∈ s
        · exact ⟨g, gs, c2⟩
        · exact c3 s (Finset.mem_filter.2 ⟨hs, gs⟩)
      · have n : g ≠ Y := fun e => ga (e ▸ N.hor)
        exact c1 g c2 Y hY n (base_orth (N.base t tF).1 hg (hcon t ht) n)
  obtain ⟨t, ht, m⟩ := N.forces (insert v {a | a ∈ c ∧ ⟪x v, x a⟫_ℝ ≠ 0}) (by
    rintro a (rfl | ⟨ha, ka⟩) b (rfl | ⟨hb, kb⟩) n
    · exact absurd rfl n
    · exact kb
    · exact fun h => ka (comm0 h)
    · exact c1 a ha b hb n) (Set.mem_insert _ _)
  obtain ⟨a, ha, hac⟩ := c2 t ht
  refine m a ha (Set.mem_insert_of_mem _ ⟨hac, fun h0 => ?_⟩)
  have tp := mem_pairs.2 ⟨ht, a, ha, h0⟩
  rcases c3 with c3 | c3
  · exact c3 (separate N.rays (N.base t ht).1 (N.base t ht).2 ha (hcon t tp) h0 N.hor ▸ hac)
  · rw [c3] at tp; exact absurd tp (Finset.notMem_empty _)

/-- **Sections 1 and 2.**  If at least four of the nine bases contain `Y`, then exactly four do, exactly one other base has a ray at a right angle to `v`, there are
fourteen outer rays, one in each slot, and at most one exceptional pair.  No bound for the number of pairs is used. -/
theorem numbers (h4 : 4 ≤ (through F Y).card) : (through F Y).card = 4 ∧ (ActivePairs.pairs x v F).card = 5 ∧ (outer x v F Y).card = 14 ∧
    (exceptional x v F (Blocker x v (Rt x) F)).card ≤ 1 := by
  have a1 := N.four_each
  have a2 := N.kept_le_outer
  have a3 := N.sum_act
  have a4 := N.outer_le
  have a5 := Finset.card_le_card N.through_pairs
  have a6 : (ActivePairs.pairs x v F).card ≤ 9 := N.nine ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have a7 := exceptional_le_two N.rays N.base rt_retained (forbids_of N.forces) N.nine
  have a8 := fun h : (exceptional x v F (Blocker x v (Rt x) F)).card = 2 =>
    (table_le_kept N.rays N.base rt_retained (forbids_of N.forces) N.nine subset_rfl (by omega)).2
  have a9 : (through F Y).card ≠ (ActivePairs.pairs x v F).card := fun h => by
    obtain ⟨t, ht, n⟩ := N.exists_other
    rw [← Finset.eq_of_subset_of_card_le N.through_pairs h.ge] at ht
    exact n (mem_through.1 ht).2
  rw [N.nine] at a2
  generalize (through F Y).card = p at *
  generalize (outer x v F Y).card = o at *
  generalize (exceptional x v F (Blocker x v (Rt x) F)).card = e at *
  generalize (kept x v (Rt x) F).card = m at *
  generalize (ActivePairs.pairs x v F).card = k at *
  generalize ∑ t ∈ F \ through F Y, (act x v t).card = s at *
  obtain rfl : p = 4 := by omega
  have e2 : e ≠ 2 := by
    rintro rfl
    have := a8 rfl
    interval_cases k <;> simp [sharp, Nat.choose] at this a2 <;> omega
  omega

end Nine

end FourPairs
