import TwoStars.Statement
import BowTies.General

/-!
# Counting the extra pairs of two disjoint stars

Pure counting (`Parts`, `degrees`), the rules for right angles between two stars (`star_star_le`,
`leaf_rule`, `not_six`), and all numbers together (`Counts`, `counts`).
-/

open scoped InnerProductSpace

namespace TwoStars

open Classical TriangleRules
open NoFourfold

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {v w : V}

/-! ### Rules for `e` -/

lemma e_disj {G : SimpleGraph V} (P : Finset V) {Q R : Finset V} (h : Disjoint Q R) :
    e G T P (Q ∪ R) = e G T P Q + e G T P R := by
  unfold e; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_union h

lemma e_disj_left {G : SimpleGraph V} {P Q : Finset V} (R : Finset V) (h : Disjoint P Q) :
    e G T (P ∪ Q) R = e G T P R + e G T Q R := by
  rw [e_comm, e_disj R h, e_comm R P, e_comm R Q]

lemma e_sum {G : SimpleGraph V} (P Q : Finset V) : e G T P Q = ∑ u ∈ P, e G T {u} Q := by
  unfold e; simp

lemma e_sum_right {G : SimpleGraph V} (P : Finset V) {O : Finset (Finset V)}
    (hO : ∀ s ∈ O, ∀ t ∈ O, s ≠ t → Disjoint s t) :
    e G T P (O.biUnion id) = ∑ o ∈ O, e G T P o := by
  unfold e; rw [Finset.sum_comm (s := O)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_biUnion fun s hs t ht h => hO s hs t ht h

lemma noSquare (hx : BowTies.IsRays x) : NoSquare (orthGraph x) := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  exact BowTies.no_ring_of_four hx h.1 h.2 ab.2 bc.2 cd.2 da.2

/-! ### The parts -/

section Parts
variable (h : IsTwoStars x T v w)
include h

lemma IsTwoStars.swap : IsTwoStars x T w v :=
  ⟨h.rays, h.base, h.eleven, h.cover, h.three₂, h.three₁, fun t ht hw hv => h.apart t ht hv hw⟩

omit h in
lemma loose_comm : loose T v w = loose T w v := by
  unfold loose; exact Finset.filter_congr fun t _ => and_comm

lemma cov₁ : Covered T v := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by rw [h.three₁]; norm_num : 0 < (through T v).card)
  exact ⟨t, mem_through.1 ht⟩

lemma ne : v ≠ w := by
  rintro rfl
  obtain ⟨t, ht, hv⟩ := cov₁ h
  exact h.apart t ht hv hv

/-- All rays other than the centres lie in one base only. -/
lemma shared_only {u : V} (hu : Shared T u) : u = v ∨ u = w := by
  by_contra hno
  push Not at hno
  have sum := sum_through h.base
  rw [h.eleven] at sum
  have vU := mem_union_iff.2 (cov₁ h)
  have wU := Finset.mem_erase.2 ⟨(ne h).symm, mem_union_iff.2 (cov₁ h.swap)⟩
  have uU : u ∈ ((T.biUnion id).erase v).erase w :=
    Finset.mem_erase.2 ⟨hno.2, Finset.mem_erase.2 ⟨hno.1, mem_union_iff.2 (by
      obtain ⟨s, hs, -, -, -, us, -⟩ := hu; exact ⟨s, hs, us⟩)⟩⟩
  have s1 := Finset.add_sum_erase _ (fun w => (through T w).card) vU
  have s2 := Finset.add_sum_erase _ (fun w => (through T w).card) wU
  have s3 := Finset.add_sum_erase _ (fun w => (through T w).card) uU
  have c1 := Finset.card_erase_of_mem vU
  have c2 := Finset.card_erase_of_mem wU
  have c3 := Finset.card_erase_of_mem uU
  have l : (((T.biUnion id).erase v).erase w |>.erase u).card
      ≤ ∑ y ∈ (((T.biUnion id).erase v).erase w).erase u, (through T y).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun y hy => through_pos ?_
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
  have := shared_iff.1 hu
  have := h.cover; have := h.three₁; have := h.three₂
  beta_reduce at s1 s2 s3
  omega

/-- Two different bases with a common ray have it in a centre. -/
lemma common {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≠ t) {u : V} (us : u ∈ s)
    (ut : u ∈ t) : u = v ∨ u = w := shared_only h ⟨s, hs, t, ht, hst, us, ut⟩

lemma loose_disj : ∀ s ∈ loose T v w, ∀ t ∈ loose T v w, s ≠ t → Disjoint s t := by
  intro s hs t ht hst
  obtain ⟨hs, vs, ws⟩ := Finset.mem_filter.1 hs
  obtain ⟨ht, -, -⟩ := Finset.mem_filter.1 ht
  refine Finset.disjoint_left.2 fun u us ut => ?_
  rcases common h hs ht hst us ut with rfl | rfl
  exacts [vs us, ws us]

lemma card_loose : (loose T v w).card = 5 := by
  have e : T = (through T v ∪ through T w) ∪ loose T v w := by
    ext t; simp only [through, loose, Finset.mem_union, Finset.mem_filter]; tauto
  have d1 : Disjoint (through T v) (through T w) := Finset.disjoint_left.2 fun t h1 h2 =>
    h.apart t (mem_through.1 h1).1 (mem_through.1 h1).2 (mem_through.1 h2).2
  have d2 : Disjoint (through T v ∪ through T w) (loose T v w) := by
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 h2
    rcases Finset.mem_union.1 h1 with h1 | h1
    exacts [h3 (mem_through.1 h1).2, h4 (mem_through.1 h1).2]
  have := congrArg Finset.card e
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, h.eleven, h.three₁,
    h.three₂] at this
  omega

/-- `leaves v`, `leaves w` and the loose rays are disjoint, and with the centres they are everything. -/
lemma parts : T.biUnion id = ({v} ∪ leaves T v) ∪ (({w} ∪ leaves T w) ∪ looseRays T v w) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_singleton, looseRays, loose,
    Finset.mem_biUnion, Finset.mem_filter, id]
  constructor
  · rintro ⟨t, ht, ut⟩
    by_cases h1 : v ∈ t
    · by_cases e : u = v
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr (mem_leaves.2 ⟨e, t, ht, h1, ut⟩))
    · by_cases h2 : w ∈ t
      · by_cases e : u = w
        · exact Or.inr (Or.inl (Or.inl e))
        · exact Or.inr (Or.inl (Or.inr (mem_leaves.2 ⟨e, t, ht, h2, ut⟩)))
      · exact Or.inr (Or.inr ⟨t, ⟨ht, h1, h2⟩, ut⟩)
  · rintro ((rfl | hu) | ((rfl | hu) | ⟨t, ⟨ht, -, -⟩, ut⟩))
    · exact cov₁ h
    · obtain ⟨-, t, ht, -, ut⟩ := mem_leaves.1 hu; exact ⟨t, ht, ut⟩
    · exact cov₁ h.swap
    · obtain ⟨-, t, ht, -, ut⟩ := mem_leaves.1 hu; exact ⟨t, ht, ut⟩
    · exact ⟨t, ht, ut⟩

omit h in
lemma dv (z : V) : Disjoint ({z} : Finset V) (leaves T z) :=
  Finset.disjoint_singleton_left.2 fun h => (mem_leaves.1 h).1 rfl

lemma star_loose {z : V} (hz : z = v ∨ z = w) :
    Disjoint ({z} ∪ leaves T z) (looseRays T v w) := by
  have key : ∀ {a}, a ∈ ({z} ∪ leaves T z : Finset V) → ∀ s ∈ loose T v w, a ∉ s := by
    intro a ha s hs as
    obtain ⟨hs, vs, ws⟩ := Finset.mem_filter.1 hs
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [Finset.mem_singleton.1 ha] at as
      rcases hz with rfl | rfl
      exacts [vs as, ws as]
    · obtain ⟨-, t, ht, zt, at'⟩ := mem_leaves.1 ha
      have hst : s ≠ t := by rintro rfl; rcases hz with rfl | rfl; exacts [vs zt, ws zt]
      rcases common h hs ht hst as at' with rfl | rfl
      exacts [vs as, ws as]
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  obtain ⟨s, hs, as⟩ := Finset.mem_biUnion.1 hb
  exact key ha s hs as

lemma star_star_disj : Disjoint ({v} ∪ leaves T v) ({w} ∪ leaves T w) := by
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  have key : ∀ {z}, Covered T z → a ∈ ({z} ∪ leaves T z : Finset V) → ∃ t ∈ T, z ∈ t ∧ a ∈ t := by
    intro z hz ha
    rcases Finset.mem_union.1 ha with ha | ha
    · obtain ⟨t, ht, hz⟩ := hz
      exact ⟨t, ht, hz, by rwa [Finset.mem_singleton.1 ha]⟩
    · exact (mem_leaves.1 ha).2
  obtain ⟨s, hs, vs, as⟩ := key (cov₁ h) ha
  obtain ⟨t, ht, wt, at'⟩ := key (cov₁ h.swap) hb
  have hst : s ≠ t := by rintro rfl; exact h.apart s hs vs wt
  rcases common h hs ht hst as at' with rfl | rfl
  · exact h.apart t ht at' wt
  · exact h.apart s hs vs as

/-- A sum over all covered rays. -/
lemma sum_parts {M : Type*} [AddCommMonoid M] (g : V → M) : ∑ u ∈ T.biUnion id, g u =
    (g v + ∑ u ∈ leaves T v, g u) + ((g w + ∑ u ∈ leaves T w, g u) + ∑ u ∈ looseRays T v w, g u) := by
  have d : Disjoint ({v} ∪ leaves T v) (({w} ∪ leaves T w) ∪ looseRays T v w) :=
    Finset.disjoint_union_right.2 ⟨star_star_disj h, star_loose h (Or.inl rfl)⟩
  rw [parts h, Finset.sum_union d, Finset.sum_union (star_loose h (Or.inr rfl)),
    Finset.sum_union (dv v), Finset.sum_union (dv w), Finset.sum_singleton, Finset.sum_singleton]

lemma e_parts (P : Finset V) : e (orthGraph x) T P (T.biUnion id) =
    (e (orthGraph x) T P {v} + e (orthGraph x) T P (leaves T v)) +
      ((e (orthGraph x) T P {w} + e (orthGraph x) T P (leaves T w)) +
        e (orthGraph x) T P (looseRays T v w)) := by
  have k : ∀ Q, e (orthGraph x) T P Q = ∑ u ∈ Q, e (orthGraph x) T {u} P := fun Q => by
    rw [e_comm, e_sum]
  rw [k, sum_parts h, ← k, ← k, ← k, e_comm P {v}, e_comm P {w}]

lemma card_leaves' : (leaves T v).card ≤ 6 := by
  have := card_leaves h.base v w (ne h).symm
  rw [h.three₁] at this
  rw [Finset.erase_eq_of_notMem] at this
  · omega
  · intro hw
    obtain ⟨-, t, ht, vt, wt⟩ := mem_leaves.1 hw
    exact h.apart t ht vt wt

lemma card_looseRays : (looseRays T v w).card ≤ 15 := by
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.sum_congr rfl (g := fun _ => 3) fun (o : Finset V) (ho : o ∈ loose T v w) =>
    show (id o).card = 3 from (h.base o (Finset.mem_filter.1 ho).1).card_eq, Finset.sum_const, card_loose h]
  norm_num

/-! ### Right angles between the parts -/

/-- One loose base: at most one right angle with the centre, three with the leaves, not both. -/
lemma loose_rule {o : Finset V} (ho : o ∈ loose T v w) :
    e (orthGraph x) T (leaves T v) o + 3 * e (orthGraph x) T {v} o ≤ 3 := by
  obtain ⟨ho, vo, -⟩ := Finset.mem_filter.1 ho
  refine (star_base (noSquare h.rays) h.base (cov₁ h) ho vo).trans ?_
  split_ifs <;> norm_num

lemma touched_eq : e (orthGraph x) T {v} (looseRays T v w) = touched x T v w v := by
  unfold looseRays touched
  rw [e_sum_right _ (loose_disj h), Finset.card_filter]
  refine Finset.sum_congr rfl fun o ho => ?_
  have h1 := loose_rule h ho
  split_ifs with hu
  · obtain ⟨u, hu, hvu⟩ := hu
    have : 1 ≤ e (orthGraph x) T {v} o := by
      unfold e; rw [Finset.sum_singleton, ← Finset.card_filter]
      exact Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hvu⟩⟩
    omega
  · refine e_zero fun a ha b hb hab => hu ⟨b, hb, ?_⟩
    rwa [Finset.mem_singleton.1 ha] at hab

lemma leafLoose_le : leafLoose x T v w v + 3 * touched x T v w v ≤ 15 := by
  rw [← touched_eq h]
  unfold leafLoose looseRays
  rw [e_sum_right _ (loose_disj h), e_sum_right _ (loose_disj h), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun o ho => loose_rule h ho).trans ?_
  rw [Finset.sum_const, card_loose h]; norm_num

lemma touched_le : touched x T v w v ≤ 5 := (Finset.card_filter_le _ _).trans (card_loose h).le

/-- Twice the number of joined pairs of loose bases. -/
lemma joined_eq : e (orthGraph x) T (looseRays T v w) (looseRays T v w) = 2 * (joined x T v w).card := by
  have one : ∀ s ∈ loose T v w, ∀ t ∈ loose T v w, e (orthGraph x) T s t =
      if s ≠ t ∧ ∃ a ∈ s, ∃ b ∈ t, Extra (orthGraph x) T a b then 1 else 0 := by
    intro s hs t ht
    have hs' := (Finset.mem_filter.1 hs).1
    have ht' := (Finset.mem_filter.1 ht).1
    have h1 := e_base_le (noSquare h.rays) h.base hs' ht'
    split_ifs with hc
    · obtain ⟨hst, a, ha, b, hb, hab⟩ := hc
      rw [ite_eq_left (loose_disj h s hs t ht hst)] at h1
      have : e (orthGraph x) T {a} {b} ≤ e (orthGraph x) T s t :=
        (e_mono_left (Finset.singleton_subset_iff.2 ha)).trans
          (e_mono_right (Finset.singleton_subset_iff.2 hb))
      have h2 : e (orthGraph x) T {a} {b} = 1 := by
        unfold e; rw [Finset.sum_singleton, Finset.sum_singleton, ite_eq_left hab]
      omega
    · refine e_zero fun a ha b hb hab => hc ⟨?_, a, ha, b, hb, hab⟩
      rintro rfl
      exact hab.2 s hs' ha hb
  -- the graph on the loose bases
  let K : SimpleGraph {o // o ∈ loose T v w} :=
    { Adj := fun s t => s ≠ t ∧ ∃ a ∈ s.1, ∃ b ∈ t.1, Extra (orthGraph x) T a b
      symm := ⟨fun s t ⟨h1, a, ha, b, hb, hab⟩ => ⟨h1.symm, b, hb, a, ha, hab.symm⟩⟩
      loopless := ⟨fun s hs => hs.1 rfl⟩ }
  have hK := K.sum_degrees_eq_twice_card_edges
  have hj : (joined x T v w).card = K.edgeFinset.card := by
    symm
    refine Finset.card_bij (fun q _ => q.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_
    · intro q hq
      induction q using Sym2.ind with
      | _ s t =>
        have hq : K.Adj s t := by simpa using hq
        have hne : s.1 ≠ t.1 := fun e => hq.1 (Subtype.ext e)
        have e1 : (s(s, t)).toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ = {s.1, t.1} := by
          ext o; simp [Sym2.mem_toFinset, eq_comm]
        rw [e1]
        refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hne⟩,
          s, by simp, t, by simp, hne, hq.2⟩
        intro o ho
        rcases Finset.mem_insert.1 ho with rfl | ho
        · exact s.2
        · rw [Finset.mem_singleton.1 ho]; exact t.2
    · intro q _ q' _ hqq
      have := Finset.map_injective _ hqq
      ext o; rw [← Sym2.mem_toFinset, this, Sym2.mem_toFinset]
    · intro q hq
      obtain ⟨hq, s, hs, t, ht, hst, hab⟩ := Finset.mem_filter.1 hq
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 hq
      refine ⟨s(⟨s, hsub hs⟩, ⟨t, hsub ht⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact ⟨fun e => hst (congrArg Subtype.val e), hab⟩
      · refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro o ho
          simp only [Finset.mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coeFn_mk] at ho
          obtain ⟨o', rfl | rfl, rfl⟩ := ho <;> assumption
        · rw [Finset.card_map, hc, Sym2.card_toFinset_of_not_isDiag]
          exact fun e => hst (congrArg Subtype.val (Sym2.mk_isDiag_iff.1 e))
  rw [hj, ← hK]
  have e1 : e (orthGraph x) T (looseRays T v w) (looseRays T v w) =
      ∑ s ∈ loose T v w, ∑ t ∈ loose T v w, e (orthGraph x) T s t := by
    unfold looseRays
    rw [e_sum_right _ (loose_disj h), Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e_comm, e_sum_right _ (loose_disj h)]
    exact Finset.sum_congr rfl fun t _ => e_comm _ _
  rw [e1, ← Finset.sum_coe_sort (loose T v w)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.sum_coe_sort (loose T v w),
    Finset.sum_congr rfl fun t _ => one s.1 s.2 t.1 t.2, ← Finset.card_filter]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, K, ne_eq,
    Subtype.ext_iff]

lemma joined_le : (joined x T v w).card ≤ 10 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_powersetCard, card_loose h]; decide

end Parts

end TwoStars
