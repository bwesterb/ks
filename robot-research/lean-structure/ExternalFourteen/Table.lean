import ExternalFourteen.Statement
import ExternalFifteen.Main

/-!
# The table of 101zk, and the disjoint case of 101zo
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven ExternalFifteen
open Classical Finset
namespace ExternalFourteen

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-! ### The groups -/

theorem group_iff (S : Six x p) {g : Finset V} : g ∈ groups x p ↔ ∃ h, Horizontal x p h ∧ g = {h, mate x p h} := by
  rw [groups, mem_filter]
  constructor
  · rintro ⟨-, ⟨h, hl, rfl⟩ | ⟨h, k, P, rfl⟩⟩
    · obtain ⟨hh, no⟩ := mem_lonely.1 hl
      refine ⟨h, hh, ?_⟩
      have : mate x p h = h := by unfold mate; rw [dite_eq_right no]
      rw [this]; simp
    · exact ⟨h, P.1, by rw [mate_of_orth S P.1 P.2.1 P.2.2]⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    by_cases c : ∃ k, Horizontal x p k ∧ Orth x h k
    · obtain ⟨k, hk, o⟩ := c
      exact Or.inr ⟨h, k, ⟨hh, hk, o⟩, by rw [mate_of_orth S hh hk o]⟩
    · refine Or.inl ⟨h, mem_lonely.2 ⟨hh, c⟩, ?_⟩
      have : mate x p h = h := by unfold mate; rw [dite_eq_right c]
      rw [this]; simp

theorem group_of_mem (S : Six x p) {g : Finset V} (hg : g ∈ groups x p) {h : V} (hh : h ∈ g) :
    Horizontal x p h ∧ g = {h, mate x p h} := by
  obtain ⟨k, hk, rfl⟩ := (group_iff S).1 hg
  have m := mate_mates hk
  rw [mem_insert, mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact ⟨hk, rfl⟩
  · exact ⟨m.2.1, by rw [mate_mate S hk, pair_comm]⟩

theorem sum_groups (S : Six x p) {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ g ∈ groups x p, ∑ h ∈ g, f h = ∑ h ∈ hors x p, f h := by
  have e : hors x p = (groups x p).biUnion fun g => g := by
    ext h; rw [mem_hors, mem_biUnion]
    constructor
    · intro hh; exact ⟨_, (group_iff S).2 ⟨h, hh, rfl⟩, mem_insert_self _ _⟩
    · rintro ⟨g, hg, hh⟩; exact (group_of_mem S hg hh).1
  rw [e, sum_biUnion]
  intro g hg g' hg' n
  change Disjoint g g'
  rw [disjoint_left]; intro h h1 h2
  exact n ((group_of_mem S hg h1).2.trans (group_of_mem S hg' h2).2.symm)

/-! ### Shapes -/

/-- Extras, and one more if there is no anchor. -/
def sc (s : Shape) : ℕ := s.2.1 + s.2.2.2 + if s = (0, 0, 0, 0) then 1 else 0
/-- The options. -/
def so (s : Shape) : ℕ := s.1 + s.2.2.1
/-- The occurrences. -/
def sw (s : Shape) : ℕ := s.1 + s.2.1 + 2 * s.2.2.1 + 2 * s.2.2.2

/-- All the rows with one label. -/
theorem one_label (s : Shape) (h2 : sw s ≤ 2) (h : s.2.1 + s.2.2.2 = 0 → s = (2, 0, 0, 0)) : ∃ K : Kind, K.second = none ∧ K.first = s := by
  obtain ⟨a, b, c, d⟩ := s
  simp only [sw] at h2
  simp only at h
  have : a ≤ 2 := by omega
  have : b ≤ 2 := by omega
  have : c ≤ 1 := by omega
  have : d ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first
    | omega
    | exact absurd (h rfl) (by decide)
    | exact ⟨.u, rfl, rfl⟩
    | exact ⟨.extra, rfl, rfl⟩
    | exact ⟨.extraRepeat, rfl, rfl⟩
    | exact ⟨.extraMate, rfl, rfl⟩
    | exact ⟨.extraBoth, rfl, rfl⟩

/-- All the rows with two labels. -/
theorem two_labels (s t : Shape) (h2 : sw s + sw t ≤ 2) : ∃ K : Kind, K.second = some t ∧ K.first = s ∨ K.second = some s ∧ K.first = t := by
  obtain ⟨a, b, c, d⟩ := s
  obtain ⟨a', b', c', d'⟩ := t
  simp only [sw] at h2
  have : a ≤ 2 := by omega
  have : b ≤ 2 := by omega
  have : c ≤ 1 := by omega
  have : d ≤ 1 := by omega
  have : a' ≤ 2 := by omega
  have : b' ≤ 2 := by omega
  have : c' ≤ 1 := by omega
  have : d' ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> (try omega) <;>
  interval_cases a' <;> interval_cases b' <;> interval_cases c' <;> interval_cases d' <;> first
    | omega
    | exact ⟨.p, by decide⟩
    | exact ⟨.single, by decide⟩
    | exact ⟨.repeat_, by decide⟩
    | exact ⟨.same, by decide⟩
    | exact ⟨.cross, by decide⟩
    | exact ⟨.empty, by decide⟩
    | exact ⟨.singleExtra, by decide⟩
    | exact ⟨.repeatExtra, by decide⟩
    | exact ⟨.sameExtra, by decide⟩
    | exact ⟨.sameExtraBoth, by decide⟩
    | exact ⟨.crossBoth, by decide⟩

theorem cost_one (K : Kind) (h : K.second = none) : K.cost = sc K.first ∧ K.excess = 1 - so K.first := by
  revert h; cases K <;> decide

theorem cost_two (K : Kind) (s : Shape) (h : K.second = some s) :
    K.cost = sc K.first + sc s ∧ K.excess = 2 - so K.first - so s := by
  revert h; cases K <;> intro h <;> first
    | (cases h; decide)
    | cases h

/-- The sums over the labels of a group. -/
theorem row_sums (S : Six x p) {g : Finset V} {K : Kind} (R : Row x p g K) :
    K.cost = ∑ h ∈ g, sc (shape x p h) ∧ K.excess = ∑ h ∈ g, (1 - (so (shape x p h) : ℤ)) := by
  unfold Row at R
  split at R
  · next h =>
    obtain ⟨h', -, rfl, e⟩ := R
    rw [sum_singleton, sum_singleton, e]; exact cost_one K h
  · next s h =>
    obtain ⟨h', k, P, rfl, e, e'⟩ := R
    have n := orth_ne S.ks.isRays P.2.2
    rw [sum_pair n, sum_pair n, e, e']
    have := cost_two K s h
    exact ⟨this.1, by rw [this.2]; ring⟩

theorem shape_card (S : Six x p) (h : V) : (near x p h).card = (shape x p h).1 + (shape x p h).2.1 + (shape x p h).2.2.1 + (shape x p h).2.2.2 := by
  simp only [shape, card_filter, ← sum_add_distrib]
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun u hu => ?_
  have h1 := one_le_near hu
  have h2 := S.le_two u
  rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m <;> (have m : mult x (allBases x) p u = _ := m) <;>
    by_cases c : u ∈ extras x p <;> simp [m, c]

theorem shape_weight (S : Six x p) (h : V) : ∑ u with Orth x h u, M x p u = sw (shape x p h) := by
  rw [near_sum]
  simp only [sw, shape, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have h1 := one_le_near hu
  have h2 := S.le_two u
  rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m <;> rw [m] <;> (have m : mult x (allBases x) p u = _ := m) <;>
    by_cases c : u ∈ extras x p <;> simp [m, c]

theorem shape_extra (S : Six x p) (h : V) : ((near x p h).filter fun u => u ∈ extras x p).card = (shape x p h).2.1 + (shape x p h).2.2.2 := by
  simp only [shape, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have h1 := one_le_near hu
  have h2 := S.le_two u
  rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m <;> (have m : mult x (allBases x) p u = _ := m) <;>
    by_cases c : u ∈ extras x p <;> simp [m, c]

theorem shape_option (S : Six x p) (h : V) : ((near x p h).filter fun u => u ∉ extras x p).card = so (shape x p h) := by
  simp only [so, shape, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have h1 := one_le_near hu
  have h2 := S.le_two u
  rcases (by omega : M x p u = 1 ∨ M x p u = 2) with m | m <;> (have m : mult x (allBases x) p u = _ := m) <;>
    by_cases c : u ∈ extras x p <;> simp [m, c]

theorem shape_zero (S : Six x p) (h : V) : shape x p h = (0, 0, 0, 0) ↔ near x p h = ∅ := by
  rw [← card_eq_zero, shape_card S]
  generalize shape x p h = s
  obtain ⟨a, b, c, d⟩ := s
  simp only [Prod.mk.injEq]; omega

theorem shape_sc (S : Six x p) (h : V) :
    sc (shape x p h) = ((near x p h).filter fun u => u ∈ extras x p).card + if near x p h = ∅ then 1 else 0 := by
  rw [shape_extra S, sc]; simp only [shape_zero S]

theorem typeU_shape (S : Six x p) {h : V} : TypeU x p h ↔ shape x p h = (2, 0, 0, 0) := by
  constructor
  · rintro ⟨u, v, n, e, ⟨m, c⟩, m', c'⟩
    simp only [shape, e, filter_insert, filter_singleton, m, m', c, c']
    simp [n]
  · intro e
    have c := shape_card S h
    have o := shape_option S h
    have w := shape_weight S h
    rw [near_sum] at w
    rw [e] at c o w
    obtain ⟨u, v, n, e'⟩ := card_eq_two.1 (by simpa using c)
    have all := card_filter_eq_iff.1 (o.trans (by simpa [so] using c.symm))
    have uh : u ∈ near x p h := e' ▸ mem_insert_self u {v}
    have vh : v ∈ near x p h := e' ▸ mem_insert_of_mem (mem_singleton_self v)
    have m1 := one_le_near uh
    have m2 := one_le_near vh
    rw [e', sum_pair n] at w
    simp only [sw] at w
    exact ⟨u, v, n, e', ⟨by change M x p u = 1; omega, all _ uh⟩, by change M x p v = 1; omega, all _ vh⟩

/-- Each group is in one of the sixteen rows. -/
theorem exists_row (S : Six x p) (hc : OneCut.RayCritical x) {g : Finset V} (hg : g ∈ groups x p) : ∃ K, Row x p g K := by
  obtain ⟨-, ⟨h, hl, rfl⟩ | ⟨h, k, P, rfl⟩⟩ := mem_filter.1 hg
  · have hh := (mem_lonely.1 hl).1
    obtain ⟨K, e1, e2⟩ := one_label (shape x p h) (by rw [← shape_weight S]; exact S.le_around hh) fun e => by
      rw [← shape_extra S, card_eq_zero, filter_eq_empty_iff] at e
      exact (typeU_shape S).1 (lonely_normal S hc hl fun u hu => e hu)
    exact ⟨K, by unfold Row; rw [e1]; exact ⟨h, hl, rfl, e2.symm⟩⟩
  · have n : mate x p h ≠ h := by rw [mate_of_orth S P.1 P.2.1 P.2.2]; exact (orth_ne S.ks.isRays P.2.2).symm
    have e := S.two P.1 n (M x p) fun u hu => anc_act S hu
    have le := S.around_le P.1
    rw [mate_of_orth S P.1 P.2.1 P.2.2, shape_weight S, shape_weight S] at e
    obtain ⟨K, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := two_labels (shape x p h) (shape x p k) (by omega)
    · exact ⟨K, by unfold Row; rw [e1]; exact ⟨h, k, P, rfl, e2.symm, rfl⟩⟩
    · exact ⟨K, by unfold Row; rw [e1]; exact ⟨k, h, P.symm, pair_comm _ _, e2.symm, rfl⟩⟩

/-! ### The count of `c` -/

/-- A single anchor that is alone at its label counts twice. -/
theorem alone_at (S : Six x p) (X : Axes p a b) {h u : V} (hh : Horizontal x p h) (e : near x p h = {u}) (m : M x p u = 1) :
    u ∈ lone x p a b := by
  have hx := S.ks.isRays
  have uh : u ∈ near x p h := e ▸ mem_singleton_self u
  refine mem_filter.2 ⟨mem_univ _, m, ?_⟩
  rintro ⟨w, n, g, mw, qw⟩
  have wa : Anchor x p w := by change M x p w ≠ 0; omega
  have ua := anc_act S (mem_near.1 uh).1
  obtain ⟨-, -, rfl | ⟨h1, h2, mm, o1, o2⟩⟩ := g
  · exact n rfl
  obtain rfl := foot_unique hx S.pole ua hh mm.1 (mem_near.1 uh).2 o1
  rcases mm.2.2 with rfl | o3
  · have : w ∈ near x p h := mem_near.2 ⟨wa, o2⟩
    rw [e, mem_singleton] at this; exact n this
  · have q1 := (geo_right hx S.pole X hh (Or.inr ua) o1).1
    have q2 := (geo_right hx S.pole X mm.2.1 (Or.inr (anc_act S wa)) o2).1
    have q3 := (geo_right hx S.pole X hh (Or.inl mm.2.1) o3).1
    revert q1 q2 q3 qw
    generalize quadrant p a b (x u) = z1
    generalize quadrant p a b (x w) = z2
    generalize quadrant p a b (x h) = z3
    generalize quadrant p a b (x h2) = z4
    revert z1 z2 z3 z4; decide

/-- What one horizontal ray gets: two, unless it has no anchor. -/
theorem got_eq (S : Six x p) (X : Axes p a b) {h : V} (hh : Horizontal x p h) :
    ∑ u with Orth x h u, gg x p a b u + 2 * (if near x p h = ∅ then 1 else 0) = 2 := by
  rw [near_gg]
  rcases near_shape S hh with e | ⟨u, e⟩ | ⟨u, v, n, e, m, m'⟩
  · rw [e]; simp
  · rw [e, sum_singleton, ite_eq_right (singleton_ne_empty u)]
    have uh := one_le_near (e ▸ mem_singleton_self u : u ∈ near x p h)
    have h3 := S.le_two u
    rcases (by omega : M x p u = 1 ∨ M x p u = 2) with c | c
    · unfold gg; rw [ite_eq_left (alone_at S X hh e c), c]
    · rw [two_not_lone c]
  · have mu := mem_near.1 (e ▸ mem_insert_self u {v} : u ∈ near x p h)
    have mv := mem_near.1 (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)
    rw [e, sum_pair n, ite_eq_right (insert_ne_empty u {v})]
    unfold gg
    rw [ite_eq_right (S.not_lone X hh mu.2 mv.2 n (anc_act S mu.1) (anc_act S mv.1) m'),
      ite_eq_right (S.not_lone X hh mv.2 mu.2 n.symm (anc_act S mv.1) (anc_act S mu.1) m), m, m']

/-- Each extra anchor is at one label. -/
theorem extras_sum (S : Six x p) : ∑ h ∈ hors x p, ((near x p h).filter fun u => u ∈ extras x p).card = (extras x p).card := by
  rw [← card_biUnion]
  · congr 1; ext u
    simp only [mem_biUnion, mem_hors, mem_filter]
    constructor
    · rintro ⟨_, _, _, h⟩; exact h
    · intro h
      obtain ⟨-, ha, k, hk, o, -⟩ := mem_filter.1 h
      exact ⟨k, hk, mem_near.2 ⟨ha, o⟩, h⟩
  · intro h hh k hk n
    change Disjoint _ _
    rw [disjoint_left]; intro u h1 h2
    have h1 := mem_near.1 (mem_filter.1 h1).1
    have h2 := mem_near.1 (mem_filter.1 h2).1
    exact n (foot_unique S.ks.isRays S.pole (anc_act S h1.1) (mem_hors.1 hh) (mem_hors.1 hk) h1.2 h2.2)

/-- **`N = T + 11 + d/2 + Σ c`**, exactly. -/
theorem cost_count (S : Six x p) (hc : OneCut.RayCritical x) (X : Axes p a b) :
    2 * Fintype.card V + 6 = 4 * (allBases x).card + (lone x p a b).card + 2 * ∑ h ∈ hors x p, sc (shape x p h) := by
  have led := ledger_eq S hc a b
  have c := S.card_sds
  have e1 : ∑ h ∈ hors x p, ∑ u with Orth x h u, gg x p a b u + 2 * ∑ h ∈ hors x p, (if near x p h = ∅ then 1 else 0) =
      2 * (hors x p).card := by
    rw [mul_sum, ← sum_add_distrib, mul_comm 2, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun h hh => got_eq S X (mem_hors.1 hh)
  have e2 : ∑ h ∈ hors x p, sc (shape x p h) = (extras x p).card + ∑ h ∈ hors x p, (if near x p h = ∅ then 1 else 0) := by
    rw [← extras_sum S, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => shape_sc S h
  omega

/-! ### The count of `D` -/

/-- The anchors among the options, label by label. -/
theorem options_sum (S : Six x p) : ∑ h ∈ hors x p, so (shape x p h) = (ancs x p ∩ opts x p).card := by
  have e : ancs x p ∩ opts x p = (hors x p).biUnion fun h => (near x p h).filter fun u => u ∉ extras x p := by
    ext u
    simp only [mem_biUnion, mem_hors, mem_filter, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      have ha := (mem_filter.1 h1).2
      obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 h2
      obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
      have o := base_orth (bas x t t1) kt ut (by rintro rfl; exact ua.1 k1)
      exact ⟨k, k1, mem_near.2 ⟨ha, o⟩, (opt_iff S k1 o ha).1 h2⟩
    · rintro ⟨h, hh, hu, c⟩
      have := mem_near.1 hu
      exact ⟨mem_filter.2 ⟨mem_univ _, this.1⟩, (opt_iff S hh this.2 this.1).2 c⟩
  rw [e, card_biUnion]
  · exact sum_congr rfl fun h _ => (shape_option S h).symm
  · intro h hh k hk n
    change Disjoint _ _
    rw [disjoint_left]; intro u h1 h2
    have h1 := mem_near.1 (mem_filter.1 h1).1
    have h2 := mem_near.1 (mem_filter.1 h2).1
    exact n (foot_unique S.ks.isRays S.pole (anc_act S h1.1) (mem_hors.1 hh) (mem_hors.1 hk) h1.2 h2.2)

theorem ancs_card (S : Six x p) : (ancs x p).card + (doubles x p).card = 18 := by
  rw [← S.total, ancs, doubles, card_filter, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h := S.le_two u
  rcases (by omega : M x p u = 0 ∨ M x p u = 1 ∨ M x p u = 2) with m | m | m <;> rw [m] <;>
    (have m : mult x (allBases x) p u = _ := m) <;> simp [Anchor, m]

/-- **`N = 2T + 6 - p + Σ D`.** -/
theorem order_count (S : Six x p) (hc : OneCut.RayCritical x) :
    (Fintype.card V : ℤ) + (doubles x p).card = 2 * (allBases x).card + 6 + ∑ h ∈ hors x p, (1 - (so (shape x p h) : ℤ)) := by
  have e1 := options_sum S
  have e2 := ancs_card S
  have e3 : (ancs x p \ opts x p).card + (ancs x p ∩ opts x p).card = (ancs x p).card := card_sdiff_add_card_inter _ _
  have e4 := rays_eq S hc
  have e5 := S.card_sds
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have e1 : (∑ h ∈ hors x p, (so (shape x p h) : ℤ)) = (ancs x p ∩ opts x p).card := by rw [← e1]; push_cast; rfl
  rw [e1]; omega

/-! ### The sides -/

/-- The bases at the horizontal rays are the sides. -/
theorem sides_sum (S : Six x p) : ∑ h ∈ hors x p, rr x h = (sds x p).card := by
  have e : sds x p = (hors x p).biUnion fun h => (allBases x).filter fun t => h ∈ t := by
    ext t; simp only [sds, mem_filter, mem_biUnion, mem_hors]; tauto
  rw [e, card_biUnion]; · rfl
  intro h hh k hk n
  change Disjoint _ _
  rw [disjoint_left]; intro t h1 h2
  obtain ⟨t1, h1⟩ := mem_filter.1 h1
  exact n (S.one_hor t1 h1 (mem_filter.1 h2).2 (mem_hors.1 hh) (mem_hors.1 hk))

theorem one_le_rr (S : Six x p) (hc : OneCut.RayCritical x) (h : V) : 1 ≤ rr x h := by
  obtain ⟨t, ht, a⟩ := not_bare hc S.pole h
  exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, a⟩⟩

/-- A label of type U is in two bases. -/
theorem two_le_rr (S : Six x p) (hc : OneCut.RayCritical x) {h : V} (hl : h ∈ lonely x p) (U : TypeU x p h) : 2 ≤ rr x h := by
  obtain ⟨u, v, n, e, o1, o2⟩ := U
  by_contra hlt
  have hx := S.ks.isRays
  obtain ⟨h0, hno⟩ := mem_lonely.1 hl
  have tog : ∀ w, Orth x h w → ∃ t ∈ allBases x, h ∈ t ∧ w ∈ t := by
    intro w o
    obtain ⟨r, hr, wr⟩ := not_bare hc S.pole w
    rcases S.side_or h0 o ((S.act_or w).resolve_left fun hw => hno ⟨w, hw, o⟩) hr wr with c | c
    · exact ⟨r, hr, c, wr⟩
    · by_contra c'
      have hw : w ∈ near x p h := mem_near.2 ⟨c, o⟩
      have hex : w ∈ extras x p := mem_filter.2 ⟨mem_univ _, c, h, h0, o, c'⟩
      rw [e, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact o1.2 hex
      · exact o2.2 hex
  have mu := mem_near.1 (e ▸ mem_insert_self u {v} : u ∈ near x p h)
  have mv := mem_near.1 (e ▸ mem_insert_of_mem (mem_singleton_self v) : v ∈ near x p h)
  obtain ⟨t, ht, tht, ut⟩ := tog u mu.2
  have only : ∀ r ∈ allBases x, h ∈ r → r = t := fun r hr hhr =>
    card_le_one.1 (by change rr x h ≤ 1; omega) r (mem_filter.2 ⟨hr, hhr⟩) t (mem_filter.2 ⟨ht, tht⟩)
  have all : ∀ w, Orth x h w → w ∈ t := fun w o => by
    obtain ⟨r, hr, a, b⟩ := tog w o; rwa [only r hr a] at b
  have hu := orth_ne hx mu.2
  have hv := orth_ne hx mv.2
  have et : ({h, u, v} : Finset V) = t := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [tht, ut, all _ mv.2]
    · rw [(bas x t ht).2, card_insert_of_notMem (by simp [hu, hv]), card_pair n]
  have : h ∈ thin x p := mem_filter.2 ⟨mem_univ _, h0, u, v, et ▸ ht, mu.1, mv.1, hu, hv, fun w o _ => by
    have := all w o
    rw [← et] at this; simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left (orth_ne hx o).symm⟩
  rw [noThin V x p hc S.pole S.absent] at this
  exact notMem_empty _ this

/-- **No ray is in five of fourteen bases**, from 091m and 057zh. -/
theorem at_most_four (P : EveryPlane) (F : NineOff.ForcedZero) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (h14 : (allBases x).card = 14) (h : V) :
    rr x h ≤ 4 := by
  by_contra hlt
  have hr : rr x h = ((allBases x).filter fun t => h ∈ t).card := rfl
  rw [hr] at hlt
  have hx := hK.isRays
  have h6 := P x hK h30 (x h) (hK.ne_zero h)
  have eb : TwoThreefold.bases (orthGraph x) = allBases x := (allBases_eq x).symm
  have em : TwoThreefold.mul (orthGraph x) h = ((allBases x).filter fun t => h ∈ t).card := by
    change ((TwoThreefold.bases (orthGraph x)).filter fun t => h ∈ t).card = _; rw [eb]
  obtain ⟨f1, -⟩ := F x hK h30 h (by unfold NineOff.numB; rw [eb, em]; omega)
  have d2 := two_mul_le hx h
  have hk : ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k).card ≤ 4 := by
    have s1 : Disjoint ((allBases x).filter fun t => h ∈ t) ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k) := by
      rw [disjoint_left]; intro t h1 h2; exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    have s2 : Disjoint (((allBases x).filter fun t => h ∈ t) ∪ ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k))
        (untouched x (allBases x) (x h)) := by
      rw [disjoint_left]; intro t h1 h2
      obtain ⟨t1, t2⟩ := mem_untouched.1 h2
      rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨-, ht⟩ := mem_filter.1 h1
        obtain ⟨k, hk, n⟩ := exists_mem_ne (by rw [(bas x t t1).2]; norm_num : 1 < t.card) h
        exact t2 k hk (base_orth (bas x t t1) ht hk n.symm)
      · obtain ⟨-, -, k, hk, o⟩ := mem_filter.1 h1
        exact t2 k hk o.2
    have := card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (fun t ht => (mem_untouched.1 ht).1) :
      (((allBases x).filter fun t => h ∈ t) ∪ ((allBases x).filter fun t => h ∉ t ∧ ∃ k ∈ t, (orthGraph x).Adj h k)) ∪
        untouched x (allBases x) (x h) ⊆ allBases x)
    rw [card_union_of_disjoint s2, card_union_of_disjoint s1, h14] at this
    omega
  have f1 := f1 (by rw [eb]; exact hk)
  have d3 : (orthGraph x).degree h + 21 ≤ Fintype.card V := by convert f1
  omega

/-- At least three labels, from 057zk. -/
theorem three_labels (Z : AnyTwo) (S : Six x p) (h30 : Fintype.card V ≤ 30) (h14 : (allBases x).card = 14) : 3 ≤ (hors x p).card := by
  by_contra hlt
  have cs := sides_sum S
  have c6 := S.card_sds
  have c18 : 2 ≤ Fintype.card V := by have := S.rays; omega
  obtain ⟨D, sD, -, cD⟩ := exists_subsuperset_card_eq (subset_univ (hors x p)) (by omega : (hors x p).card ≤ 2) (by rw [card_univ]; omega)
  obtain ⟨u, v, n, rfl⟩ := card_eq_two.1 cD
  have := sum_le_sum_of_subset (f := rr x) sD
  rw [sum_pair n] at this
  have := Z V x S.ks h30 u v n
  unfold rr at *
  omega

/-! ### Section 1 as a whole -/

theorem row_nonempty {g : Finset V} (hg : g ∈ groups x p) : g.Nonempty := by
  obtain ⟨-, ⟨h, -, rfl⟩ | ⟨h, k, -, rfl⟩⟩ := mem_filter.1 hg
  · exact singleton_nonempty h
  · exact insert_nonempty _ _

theorem row_u {g : Finset V} (R : Row x p g .u) : ∃ h ∈ lonely x p, g = {h} ∧ shape x p h = (2, 0, 0, 0) := R

theorem tabled (P : EveryPlane) (Z : AnyTwo) (F : NineOff.ForcedZero) (Q : ExtraPairs)
    (S : Six x p) (hc : OneCut.RayCritical x) (h30 : Fintype.card V ≤ 30) (h14 : (allBases x).card = 14) :
    27 ≤ Fintype.card V ∧ ∃ kind, Tabled x p kind := by
  have ex : ∀ g, ∃ K, g ∈ groups x p → Row x p g K := fun g => by
    by_cases hg : g ∈ groups x p
    · obtain ⟨K, h⟩ := exists_row S hc hg; exact ⟨K, fun _ => h⟩
    · exact ⟨.u, fun h => absurd h hg⟩
  choose kind hk using ex
  have ord : (Fintype.card V : ℤ) + (doubles x p).card = 34 + ∑ g ∈ groups x p, (kind g).excess := by
    rw [order_count S hc, h14, ← sum_groups S, sum_congr rfl fun g hg => (row_sums S (hk g hg)).2]; norm_num
  have eight : ∑ h ∈ hors x p, rr x h = 8 := by have := S.card_sds; rw [sides_sum S]; omega
  have two : ∀ g ∈ groups x p, kind g = .u → ∀ h ∈ g, 2 ≤ rr x h := by
    intro g hg e h hh
    have R := hk g hg; rw [e] at R
    obtain ⟨k, hl, rfl, sh⟩ := row_u R
    rw [mem_singleton] at hh; subst hh
    exact two_le_rr S hc hl ((typeU_shape S).2 sh)
  have hp1 : doubles x p ≠ ∅ → ∃ u, 2 ≤ mult x (allBases x) p u := fun h => by
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 h; exact ⟨u, (mem_filter.1 hu).2.ge⟩
  have hp0 : doubles x p = ∅ → ∀ u, mult x (allBases x) p u ≤ 1 := fun h u => by
    have h2 : mult x (allBases x) p u ≤ 2 := S.le_two u
    have : ¬mult x (allBases x) p u = 2 := fun e => by
      have : u ∈ doubles x p := mem_filter.2 ⟨mem_univ _, e⟩
      rw [h] at this; exact notMem_empty _ this
    omega
  have none30 : doubles x p = ∅ → Fintype.card V = 30 := fun h => by
    have h1 := allDifferent V x p S (hp0 h)
    rw [noThin V x p hc S.pole S.absent, card_empty, h14] at h1; omega
  refine ⟨?_, kind, ?_⟩
  · by_cases h : doubles x p = ∅
    · rw [none30 h]; norm_num
    · have := repeated V x p S (hp1 h); omega
  exact
    { row := fun g hg => hk g hg
      order := ord
      costs := fun h => by
        obtain ⟨u₀, hu₀⟩ := hp1 h
        have a0 : Active x p u₀ := anc_act S (show M x p u₀ ≠ 0 by have : 2 ≤ M x p u₀ := hu₀; omega)
        obtain ⟨a, b, X⟩ := exists_axes S.pole
        have h4 := four_lone S.ks S.pole S.absent S.six X (u₀ := u₀) (hu₀.trans (le_weight (SameGroup.refl a0)))
        have := cost_count S hc X
        rw [← sum_groups S, ← sum_congr rfl fun g hg => (row_sums S (hk g hg)).1] at this
        omega
      none := fun h => by
        have N30 := none30 h
        rw [h, card_empty, N30] at ord
        let u := (groups x p).filter fun g => kind g = .u
        have h1 : -(u.card : ℤ) ≤ ∑ g ∈ groups x p, (kind g).excess := by
          rw [card_filter]; push_cast; rw [← sum_neg_distrib]
          refine sum_le_sum fun g _ => ?_
          cases kind g <;> decide
        have h2 : (groups x p).card + u.card ≤ 8 := by
          rw [← eight, ← sum_groups S, card_filter, card_eq_sum_ones, ← sum_add_distrib]
          refine sum_le_sum fun g hg => ?_
          obtain ⟨k, hkg⟩ := row_nonempty hg
          refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hkg)
          split_ifs with c
          · exact two g hg c k hkg
          · exact one_le_rr S hc k
        have h3 : u.card ≤ (groups x p).card := card_filter_le _ _
        have g4 : (groups x p).card = 4 := by push_cast at ord; omega
        have all := card_filter_eq_iff.1 (by push_cast at ord; omega : u.card = (groups x p).card)
        refine ⟨N30, g4, fun g hg => ⟨all g hg, fun h hh => ?_⟩⟩
        by_contra c
        have lt : ∑ g ∈ groups x p, 2 < ∑ g ∈ groups x p, ∑ h ∈ g, rr x h := by
          refine sum_lt_sum (fun g hg => ?_) ⟨g, hg, ?_⟩
          · obtain ⟨k, hkg⟩ := row_nonempty hg
            exact (two g hg (all g hg) k hkg).trans (single_le_sum (fun _ _ => Nat.zero_le _) hkg)
          · have := two g hg (all g hg) h hh
            exact lt_of_lt_of_le (by omega) (single_le_sum (f := rr x) (fun _ _ => Nat.zero_le _) hh)
        rw [sum_groups S, eight, sum_const, g4] at lt
        norm_num at lt
      labels := three_labels Z S h30 h14
      eight := eight
      one_side := one_le_rr S hc
      two_sides := two
      pairs_le := by
        have : ∑ g ∈ (groups x p).filter fun g => kind g = .p, 2 ≤ ∑ g ∈ groups x p, ∑ h ∈ g, rr x h := by
          refine le_trans (sum_le_sum fun g hg => ?_) (sum_le_sum_of_subset (filter_subset _ _))
          obtain ⟨hg, e⟩ := mem_filter.1 hg
          have R := hk g hg; rw [e] at R
          obtain ⟨h, k, P, rfl, -⟩ : ∃ h k, Pair x p h k ∧ g = {h, k} ∧ _ := R
          rw [sum_pair (orth_ne S.ks.isRays P.2.2)]
          have := one_le_rr S hc h
          have := one_le_rr S hc k
          omega
        rw [sum_groups S, eight, sum_const, smul_eq_mul] at this
        omega
      repeats := S.doubles_le
      four := at_most_four P F S.ks h30 h14
      extra_pairs := Q V x hc h30 h14 }

end ExternalFourteen
