import TwoStars.Count
import NoFourfold.Circle

/-!
# Right angles between two disjoint stars, and all numbers together

`not_six`: the six leaves of `v` and the six leaves of `w` are not matched by right angles.  This is
the orbit argument of the text; the proof used is that of `BowTies.General.arms_lt` (a product over
all leaves), which needs no coordinates and holds for any number of bases.
-/

open scoped InnerProductSpace

namespace TwoStars

open Classical TriangleRules
open NoFourfold

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {v w : V}

section
variable (h : IsTwoStars x T v w)
include h

/-- A base of `v` and a base of `w` have at most one right angle between them. -/
lemma pair_rule {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) (vs : v ∈ s) (wt : w ∈ t) {a b a' b' : V}
    (as : a ∈ s) (bt : b ∈ t) (as' : a' ∈ s) (bt' : b' ∈ t) (h1 : Extra (orthGraph x) T a b)
    (h2 : Extra (orthGraph x) T a' b') : a = a' ∧ b = b' := by
  refine unique (noSquare h.rays) h.base hs ht ?_ as bt as' bt' h1 h2
  refine Finset.disjoint_left.2 fun u us ut => ?_
  have hst : s ≠ t := by rintro rfl; exact h.apart s hs vs wt
  rcases common h hs ht hst us ut with rfl | rfl
  · exact h.apart t ht ut wt
  · exact h.apart s hs vs us

/-- A right angle between rays of the two stars is an extra pair. -/
lemma extra_of {a b : V} (ha : a = v ∨ a ∈ leaves T v) (hb : b = w ∨ b ∈ leaves T w)
    (hab : ⟪x a, x b⟫_ℝ = 0) : Extra (orthGraph x) T a b := by
  have ha' : a ∈ ({v} ∪ leaves T v : Finset V) := by simpa using ha
  have hb' : b ∈ ({w} ∪ leaves T w : Finset V) := by simpa using hb
  have hne : a ≠ b := Finset.disjoint_iff_ne.1 (star_star_disj h) a ha' b hb'
  have key : ∀ {z c}, Covered T z → (c = z ∨ c ∈ leaves T z) → ∃ t ∈ T, z ∈ t ∧ c ∈ t := by
    rintro z c hz (rfl | hc)
    · obtain ⟨t, ht, hz⟩ := hz; exact ⟨t, ht, hz, hz⟩
    · exact (mem_leaves.1 hc).2
  refine ⟨⟨hne, hab⟩, fun t ht at' bt => ?_⟩
  obtain ⟨s, hs, vs, as⟩ := key (cov₁ h) ha
  obtain ⟨r, hr, wr, br⟩ := key (cov₁ h.swap) hb
  -- `t` contains a ray of each star, so it contains both centres or `a`, `b` are centres
  have e1 : s = t ∨ a = v := by
    by_cases e : s = t
    · exact Or.inl e
    · rcases common h hs ht e as at' with rfl | rfl
      · exact Or.inr rfl
      · exact absurd as (h.apart s hs vs)
  have e2 : r = t ∨ b = w := by
    by_cases e : r = t
    · exact Or.inl e
    · rcases common h hr ht e br bt with rfl | rfl
      · exact absurd wr (h.apart r hr br)
      · exact Or.inr rfl
  have vt : v ∈ t := by rcases e1 with rfl | rfl <;> assumption
  have wt : w ∈ t := by rcases e2 with rfl | rfl <;> assumption
  exact h.apart t ht vt wt

/-- A ray outside the star of `v` is at a right angle to at most one leaf. -/
lemma one_leaf {b : V} (hb : b ≠ v) : e (orthGraph x) T {b} (leaves T v) ≤ 1 := by
  unfold e; rw [Finset.sum_singleton, ← Finset.card_filter]
  refine Finset.card_le_one.2 fun a ha a' ha' => ?_
  obtain ⟨ha, e1⟩ := Finset.mem_filter.1 ha
  obtain ⟨ha', e2⟩ := Finset.mem_filter.1 ha'
  obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
  obtain ⟨av', s', hs', vs', as'⟩ := mem_leaves.1 ha'
  rcases noSquare h.rays v a b a' ((h.base s hs).isClique vs as av.symm) e1.1.symm e2.1
    ((h.base s' hs').isClique as' vs' av') with h3 | h3
  · exact absurd h3.symm hb
  · exact h3

omit h in
lemma pos_iff {a : V} {Q : Finset V} : 1 ≤ e (orthGraph x) T {a} Q ↔ ∃ b ∈ Q, Extra (orthGraph x) T a b := by
  unfold e; rw [Finset.sum_singleton, ← Finset.card_filter]
  exact ⟨fun h => by
    obtain ⟨b, hb⟩ := Finset.card_pos.1 h
    exact ⟨b, (Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2⟩,
    fun ⟨b, hb, hab⟩ => Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, hab⟩⟩⟩

/-- Centres at a right angle: nothing else between the stars. -/
lemma centres_rule (ho : Extra (orthGraph x) T v w) : e (orthGraph x) T {v} (leaves T w) = 0 ∧
    e (orthGraph x) T {w} (leaves T v) = 0 ∧ leafPairs x T v w = 0 := by
  refine ⟨e_zero fun a ha b hb hab => ?_, e_zero fun a ha b hb hab => ?_,
    e_zero fun a ha b hb hab => ?_⟩
  · rw [Finset.mem_singleton.1 ha] at hab
    obtain ⟨bw, t, ht, wt, bt⟩ := mem_leaves.1 hb
    obtain ⟨s, hs, vs⟩ := cov₁ h
    exact bw (pair_rule h hs ht vs wt vs wt vs bt ho hab).2.symm
  · rw [Finset.mem_singleton.1 ha] at hab
    obtain ⟨bv, s, hs, vs, bs⟩ := mem_leaves.1 hb
    obtain ⟨t, ht, wt⟩ := cov₁ h.swap
    exact bv (pair_rule h hs ht vs wt vs wt bs wt ho hab.symm).1.symm
  · obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
    obtain ⟨-, t, ht, wt, bt⟩ := mem_leaves.1 hb
    exact av (pair_rule h hs ht vs wt vs wt as bt ho hab).1.symm

/-- Not both centres meet a leaf of the other star. -/
lemma not_both : e (orthGraph x) T {v} (leaves T w) + e (orthGraph x) T {w} (leaves T v) ≤ 1 := by
  have h1 := one_leaf h.swap (b := v) (ne h)
  have h2 := one_leaf h (b := w) (ne h).symm
  by_contra hc
  obtain ⟨b, hb, hvb⟩ := pos_iff.1 (by omega : 1 ≤ e (orthGraph x) T {v} (leaves T w))
  obtain ⟨a, ha, hwa⟩ := pos_iff.1 (by omega : 1 ≤ e (orthGraph x) T {w} (leaves T v))
  obtain ⟨bw, t, ht, wt, bt⟩ := mem_leaves.1 hb
  obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
  exact av (pair_rule h hs ht vs wt vs bt as wt hvb hwa.symm).1.symm

/-- If `v` meets a leaf of `w`, the two leaves of that base are not available for the leaf pairs. -/
lemma leaf_rule : leafPairs x T v w + 2 * e (orthGraph x) T {v} (leaves T w) ≤ 6 := by
  have h1 := one_leaf h.swap (b := v) (ne h)
  have e1 : leafPairs x T v w = ∑ b ∈ leaves T w, e (orthGraph x) T {b} (leaves T v) := by
    unfold leafPairs; rw [e_comm, e_sum]
  have bv : ∀ b ∈ leaves T w, b ≠ v := by
    rintro b hb rfl
    obtain ⟨-, t, ht, wt, bt⟩ := mem_leaves.1 hb
    exact h.apart t ht bt wt
  have six := card_leaves' h.swap
  rcases Nat.eq_zero_or_pos (e (orthGraph x) T {v} (leaves T w)) with h0 | h0
  · rw [h0, e1]
    refine (Nat.add_le_add_right (Finset.sum_le_card_nsmul _ _ 1 fun b hb =>
      one_leaf h (bv b hb)) _).trans ?_
    simpa using six
  · obtain ⟨u, hu, hvu⟩ := pos_iff.1 h0
    obtain ⟨uw, t, ht, wt, ut⟩ := mem_leaves.1 hu
    obtain ⟨r, wr, ur, et⟩ := TakeOver.third (h.base t ht) wt ut uw.symm
    have rt : r ∈ t := et.symm.subset (by simp)
    have hr : r ∈ leaves T w := mem_leaves.2 ⟨wr.ne', t, ht, wt, rt⟩
    have z : ∀ b ∈ leaves T w, b ∈ t → e (orthGraph x) T {b} (leaves T v) = 0 := by
      intro b _ bt
      refine e_zero fun c hc a ha hca => ?_
      rw [Finset.mem_singleton.1 hc] at hca
      obtain ⟨av, s, hs, vs, as⟩ := mem_leaves.1 ha
      exact av (pair_rule h hs ht vs wt vs ut as bt hvu hca.symm).1.symm
    have : leafPairs x T v w ≤ ((leaves T w).erase u |>.erase r).card := by
      have m1 := Finset.add_sum_erase _ (fun b => e (orthGraph x) T {b} (leaves T v)) hu
      have m2 := Finset.add_sum_erase _ (fun b => e (orthGraph x) T {b} (leaves T v))
        (Finset.mem_erase.2 ⟨ur.ne', hr⟩)
      beta_reduce at m1 m2
      rw [z u hu ut] at m1; rw [z r hr rt] at m2
      rw [e1, ← m1, ← m2, zero_add, zero_add]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun b hb => one_leaf h (bv b ?_)).trans (by simp)
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨ur.ne', hr⟩), Finset.card_erase_of_mem hu] at this
    have : 2 ≤ (leaves T w).card := Finset.one_lt_card.2 ⟨u, hu, r, hr, ur.ne⟩
    omega

/-- The star of `v` as a fan. -/
lemma fan : ∃ a : {t // t ∈ through T v} × Bool → V, BowTies.General.Fan ℝ x v a ∧
    (∀ u ∈ leaves T v, ∃ s, a s = u) ∧ ∀ s, a s ∈ leaves T v := by
  have H : ∀ t : {t // t ∈ through T v}, ∃ q : V × V, t.1 = {v, q.1, q.2} ∧ (orthGraph x).Adj v q.1 ∧
      (orthGraph x).Adj v q.2 ∧ (orthGraph x).Adj q.1 q.2 := by
    rintro ⟨t, ht⟩
    obtain ⟨ht, vt⟩ := mem_through.1 ht
    obtain ⟨q, r, h1, h2, h3, e⟩ := TakeOver.others (h.base t ht) vt
    exact ⟨(q, r), e, h1, h2, h3⟩
  choose q hq h1 h2 h3 using H
  have mem : ∀ s : {t // t ∈ through T v} × Bool, (if s.2 then (q s.1).2 else (q s.1).1) ∈ s.1.1 := by
    rintro ⟨t, b⟩; rw [hq t]; cases b <;> simp
  have nev : ∀ s : {t // t ∈ through T v} × Bool, (if s.2 then (q s.1).2 else (q s.1).1) ≠ v := by
    rintro ⟨t, b⟩; cases b
    · exact (h1 t).ne'
    · exact (h2 t).ne'
  refine ⟨fun s => if s.2 then (q s.1).2 else (q s.1).1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨t, b⟩; cases b
    · exact (h1 t).2
    · exact (h2 t).2
  · rintro ⟨t, b⟩; cases b
    · exact (h3 t).2
    · exact (h3 t).symm.2
  · rintro ⟨t, b⟩ ⟨t', b'⟩ hh
    have m1 := mem (t, b)
    have m2 := mem (t', b')
    have hh' : (if b then (q t).2 else (q t).1) = if b' then (q t').2 else (q t').1 := hh
    dsimp only at m1 m2
    rw [← hh'] at m2
    have et : t = t' := Subtype.ext (two_common (noSquare h.rays) h.base (mem_through.1 t.2).1
      (mem_through.1 t'.2).1 (nev (t, b)) m1 (mem_through.1 t.2).2 m2 (mem_through.1 t'.2).2)
    subst et
    have hn := (h3 t).ne
    cases b <;> cases b'
    · rfl
    · exact absurd (by simpa using hh') hn
    · exact absurd (by simpa using hh') hn.symm
    · rfl
  · intro u hu
    obtain ⟨uv, t, ht, vt, ut⟩ := mem_leaves.1 hu
    have hh := hq ⟨t, mem_through.2 ⟨ht, vt⟩⟩
    dsimp only at hh
    rw [hh] at ut
    simp only [Finset.mem_insert, Finset.mem_singleton, uv, false_or] at ut
    rcases ut with e | e
    · exact ⟨(⟨t, mem_through.2 ⟨ht, vt⟩⟩, false), e.symm⟩
    · exact ⟨(⟨t, mem_through.2 ⟨ht, vt⟩⟩, true), e.symm⟩
  · intro s
    exact mem_leaves.2 ⟨nev s, s.1.1, (mem_through.1 s.1.2).1, (mem_through.1 s.1.2).2, mem s⟩

/-- **At most five right angles between the leaves of the two stars.** -/
lemma not_six : leafPairs x T v w ≤ 5 := by
  obtain ⟨a, ha, sa, la⟩ := fan h
  obtain ⟨d, hd, sd, ld⟩ := fan h.swap
  have cι : Fintype.card {t // t ∈ through T v} = 3 := by rw [Fintype.card_coe, h.three₁]
  have cκ : Fintype.card {t // t ∈ through T w} = 3 := by rw [Fintype.card_coe, h.three₂]
  have : Nonempty {t // t ∈ through T v} := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty {t // t ∈ through T w} := Fintype.card_pos_iff.1 (by omega)
  have lt := BowTies.General.arms_lt (𝕜 := ℝ) (by simp) ⟨h.rays.ne_zero, h.rays.not_parallel⟩ ha hd ?_
  · rw [cι, cκ] at lt
    have : leafPairs x T v w ≤ (BowTies.General.perps ℝ x a d).card := by
      have e1 : leafPairs x T v w =
          ((leaves T v ×ˢ leaves T w).filter fun q => Extra (orthGraph x) T q.1 q.2).card := by
        rw [Finset.card_filter, Finset.sum_product]; rfl
      rw [e1]
      refine (Finset.card_le_card (t := (BowTies.General.perps ℝ x a d).image
        fun q => (a q.1, d q.2)) ?_).trans Finset.card_image_le
      rintro ⟨p, q⟩ hpq
      obtain ⟨hpq, hh⟩ := Finset.mem_filter.1 hpq
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 hpq
      obtain ⟨s, rfl⟩ := sa p hp
      obtain ⟨t, rfl⟩ := sd q hq
      exact Finset.mem_image.2 ⟨(s, t), Finset.mem_filter.2 ⟨Finset.mem_univ _, hh.1.2⟩, rfl⟩
    omega
  · have dj := Finset.disjoint_iff_ne.1 (star_star_disj h)
    have m1 : ∀ o, BowTies.General.rays v a o ∈ ({v} ∪ leaves T v : Finset V) := by
      rintro (_ | s)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self v)
      · exact Finset.mem_union_right _ (la s)
    have m2 : ∀ o, BowTies.General.rays w d o ∈ ({w} ∪ leaves T w : Finset V) := by
      rintro (_ | s)
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self w)
      · exact Finset.mem_union_right _ (ld s)
    exact fun o o' => dj _ (m1 o) _ (m2 o')

/-! ### All degrees -/

omit h in
lemma looseRays_comm : looseRays T w v = looseRays T v w := by unfold looseRays; rw [loose_comm]

omit h in
lemma leafPairs_comm : leafPairs x T w v = leafPairs x T v w := e_comm _ _

omit h in
lemma joined_comm : joined x T w v = joined x T v w := by unfold joined; rw [loose_comm]

omit h in
lemma touched_comm (c : V) : touched x T w v c = touched x T v w c := by unfold touched; rw [loose_comm]

omit h in
lemma leafLoose_comm (c : V) : leafLoose x T w v c = leafLoose x T v w c := by
  unfold leafLoose; rw [looseRays_comm]

lemma deg_centre : e (orthGraph x) T {v} (T.biUnion id) =
    e (orthGraph x) T {v} {w} + e (orthGraph x) T {v} (leaves T w) + touched x T v w v := by
  have z := fun {a b} => star_star (noSquare h.rays) h.base (v := v) (a := a) (b := b)
  rw [e_parts h, touched_eq h,
    e_zero (Q := {v}) fun a ha b hb => z (Or.inl (Finset.mem_singleton.1 ha))
      (Or.inl (Finset.mem_singleton.1 hb)) (cov₁ h),
    e_zero (Q := leaves T v) fun a ha b hb => z (Or.inl (Finset.mem_singleton.1 ha))
      (Or.inr hb) (cov₁ h)]
  omega

lemma deg_leaves : e (orthGraph x) T (leaves T v) (T.biUnion id) =
    e (orthGraph x) T {w} (leaves T v) + leafPairs x T v w + leafLoose x T v w v := by
  have z := fun {a b} => star_star (noSquare h.rays) h.base (v := v) (a := a) (b := b)
  rw [e_parts h,
    e_zero (Q := {v}) fun a ha b hb => z (Or.inr ha) (Or.inl (Finset.mem_singleton.1 hb)) (cov₁ h),
    e_zero (Q := leaves T v) fun a ha b hb => z (Or.inr ha) (Or.inr hb) (cov₁ h),
    e_comm (leaves T v) {w}]
  unfold leafPairs leafLoose
  omega

lemma deg_loose : e (orthGraph x) T (looseRays T v w) (T.biUnion id) =
    touched x T v w v + leafLoose x T v w v + touched x T v w w + leafLoose x T v w w +
      2 * (joined x T v w).card := by
  have t2 := touched_eq h.swap
  rw [looseRays_comm, touched_comm] at t2
  rw [e_parts h, joined_eq h, e_comm _ {v}, e_comm _ {w}, touched_eq h, t2, e_comm _ (leaves T v),
    e_comm _ (leaves T w)]
  unfold leafLoose
  omega

omit h in
/-- Twice the number of extra pairs is the sum of all degrees. -/
lemma two_numExtra [Fintype V] :
    2 * numExtra x T = e (orthGraph x) T (T.biUnion id) (T.biUnion id) := by
  unfold numExtra
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, e_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun a ha => ?_) fun a ha => ?_
  · have ha := (Finset.mem_sdiff.1 ha).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun b hb => ha ?_
    rw [SimpleGraph.mem_neighborFinset] at hb
    exact hb.2.1
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold e; rw [Finset.sum_singleton, ← Finset.card_filter]
    congr 1; ext b
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun hb => ⟨hb.2, ha, hb.1⟩, fun hb => ⟨hb.2.2, hb.1⟩⟩

end

end TwoStars
