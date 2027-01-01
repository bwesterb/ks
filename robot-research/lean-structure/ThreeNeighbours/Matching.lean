import ThreeNeighbours.Pair

/-!
# A matching in a flat system (090, section 2)

READ THIS.  `matching_k`, `matching_m`: the two inequalities (3); `matching_independent`: a matching is independent if no extra pair has two ordinary ends; `perfect`: if no edge leaves the matching, its extra
neighbours on the unhit bases are all of `H`, so they span the space; `two_on_a_base`, `three_not_apart`: the case of at most four unhit bases (with the hand lemma of 027e, `SevenApart.four_triples`, a theorem).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules Exchange
open SixResidual (times)

namespace ThreeNeighbours

variable {V : Type} {G : SimpleGraph V} {F : Finset (Finset V)} {M : Finset V}

/-- A matching hits twice as many bases as its size. -/
theorem Matching.hit_card (m : Matching F M) : (hit F M).card = 2 * M.card := by
  have e : hit F M = M.biUnion fun s => F.filter fun t => s ∈ t := by ext t; simp only [hit, Finset.mem_filter, Finset.mem_biUnion]; tauto
  rw [e, Finset.card_biUnion, show ∑ u ∈ M, (F.filter fun t => u ∈ t).card = ∑ u ∈ M, 2 from Finset.sum_congr rfl fun s hs => m.two s hs, Finset.sum_const, smul_eq_mul, mul_comm]
  intro s hs s' hs' n
  refine Finset.disjoint_left.2 fun t h1 h2 => ?_
  exact n (m.apart t (Finset.mem_filter.1 h1).1 s hs s' hs' (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2)

/-- **Every matching is independent if no extra pair has two ordinary ends.** -/
theorem matching_independent (m : Matching F M) (h : ∀ v w, ExtraIn G F v w → ¬(times F v = 2 ∧ times F w = 2)) : ∀ s ∈ M, ∀ s' ∈ M, ¬G.Adj s s' := fun s hs s' hs' a =>
  h s s' ⟨a, fun ⟨t, ht, h1, h2⟩ => a.ne (m.apart t ht s hs s' hs' h1 h2)⟩ ⟨m.two s hs, m.two s' hs'⟩

section
variable (L : Listed G F) (hS : ∀ s ∈ M, ∀ s' ∈ M, ¬G.Adj s s')

include L in
/-- **Each of the `b` edges contributes two lost counts.** -/
theorem lost_two {y : V} (hy : y ∈ inside F M) : y ∈ nbrs G F M ∧ 2 ≤ dd G M y := by
  obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hy
  obtain ⟨s, t, st, e⟩ := Finset.card_eq_two.1 h4
  have hs : s ∈ (hit F M).filter fun t => y ∈ t := by rw [e]; simp
  have ht : t ∈ (hit F M).filter fun t => y ∈ t := by rw [e]; simp
  obtain ⟨hs, ys⟩ := Finset.mem_filter.1 hs; obtain ⟨ht, yt⟩ := Finset.mem_filter.1 ht
  obtain ⟨hs, u, hu, us⟩ := Finset.mem_filter.1 hs; obtain ⟨ht, v, hv, vt⟩ := Finset.mem_filter.1 ht
  have uy : u ≠ y := fun e => h3 (e ▸ hu)
  have vy : v ≠ y := fun e => h3 (e ▸ hv)
  have a := L.adj hs us ys uy; have b := L.adj ht vt yt vy
  have uv : u ≠ v := by rintro rfl; exact st (L.base_eq hs ht uy us ys vt yt)
  refine ⟨mem_nbrs.2 ⟨⟨s, hs, ys⟩, u, hu, a⟩, ?_⟩
  rw [← Finset.card_pair uv]
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  exacts [Finset.mem_filter.2 ⟨hu, a⟩, Finset.mem_filter.2 ⟨hv, b⟩]

include L hS in
theorem count_k : (survivors G F M).card + 2 * (inside F M).card ≤ ∑ s ∈ M, reach G F s := by
  have h := part_le L hS (A := inside F M) fun y hy => (lost_two L hy).1
  have h2 : ∑ y ∈ inside F M, (2 : ℤ) ≤ ∑ y ∈ inside F M, ((times F y : ℤ) * dd G M y - cc F M y - if cc F M y < times F y then 1 else 0) := by
    refine Finset.sum_le_sum fun y hy => ?_
    have h3 := (lost_two L hy).2
    obtain ⟨-, h5, -, h4⟩ := Finset.mem_filter.1 hy
    rw [h5, h4, ite_eq_right (by omega)]
    zify at h3; push_cast; linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  zify; push_cast at h; linarith

/-- In a flat list every member of `H` is a crossing ray or an end of an extra pair. -/
theorem survivors_sub (flat : ∀ v, times F v ≤ 2) : survivors G F M ⊆ crossing F M ∪ extraSurvivors G F M := fun y hy => by
  obtain ⟨h1, s, hs, a⟩ := Finset.mem_filter.1 hy
  by_cases h : ExtraIn G F s y
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, s, hs, h⟩)
  · refine Finset.mem_union_left _ ?_
    obtain ⟨t, ht, st, yt⟩ : ∃ t ∈ F, s ∈ t ∧ y ∈ t := by by_contra h'; exact h ⟨a, h'⟩
    obtain ⟨u, hu, yu⟩ := Finset.mem_biUnion.1 h1
    have e := split_times (F := F) (S := M) y
    have p : 0 < cc F M y := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, s, hs, st⟩, yt⟩⟩
    have q : 0 < ((unhit F M).filter fun t => y ∈ t).card := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, yu⟩⟩
    have := flat y
    exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, yt⟩, by omega, by omega⟩

theorem extraSurvivors_sub : extraSurvivors G F M ⊆ survivors G F M := fun _ hy => by
  obtain ⟨h1, s, hs, a⟩ := Finset.mem_filter.1 hy
  exact Finset.mem_filter.2 ⟨h1, s, hs, a.1⟩

theorem extraSurvivors_le : (extraSurvivors G F M).card ≤ ∑ s ∈ M, extras G F s := by
  refine le_trans (Finset.card_le_card (t := M.biUnion fun s => (raysOf F).filter fun y => ExtraIn G F s y) fun y hy => ?_) Finset.card_biUnion_le
  obtain ⟨h1, s, hs, a⟩ := Finset.mem_filter.1 hy
  obtain ⟨u, hu, yu⟩ := Finset.mem_biUnion.1 h1
  exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨u, (Finset.mem_filter.1 hu).1, yu⟩, a⟩⟩
end

section
variable {x : V → E} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : NineRequired.Uncolourable x F) (hS : Cutting.NoRightAngle x (M : Set V))
include hx hF hU hS

/-- **(3), first half**: `∑ k(x) ≥ 3 + 2b`.  Flatness is not needed. -/
theorem matching_k (m : Matching F M) (h8 : F.card ≤ 2 * M.card + 8) : 3 + 2 * (inside F M).card ≤ ∑ s ∈ M, reach (orthGraph x) F s := by
  have h1 := count_k (listed hx hF) (independent hS)
  have h2 := hit_add_unhit (F := F) (S := M)
  rw [m.hit_card] at h2
  have := three_le hx hF hU hS (by omega)
  omega

/-- **(3), second half**: `∑ m(x) ≥ 3 - a`; even the number of different extra neighbours on the unhit bases is at least `3 - a`. -/
theorem matching_m (m : Matching F M) (flat : ∀ v, times F v ≤ 2) (h8 : F.card ≤ 2 * M.card + 8) :
    3 ≤ (crossing F M).card + (extraSurvivors (orthGraph x) F M).card ∧ 3 ≤ (crossing F M).card + ∑ s ∈ M, extras (orthGraph x) F s := by
  have h2 := hit_add_unhit (F := F) (S := M)
  rw [m.hit_card] at h2
  have h3 := three_le hx hF hU hS (by omega)
  have h4 := (Finset.card_le_card (survivors_sub (G := orthGraph x) (M := M) flat)).trans (Finset.card_union_le _ _)
  have h5 := extraSurvivors_le (G := orthGraph x) (F := F) (M := M)
  omega

/-- **A perfect matching of a union of components** (no edge leaves it, `a = 0`): its extra neighbours on the other bases span the space; there are at least three, and they do not all come from one
selected ray. -/
theorem perfect (m : Matching F M) (flat : ∀ v, times F v ≤ 2) (h8 : F.card ≤ 2 * M.card + 8) (h0 : crossing F M = ∅) :
    Submodule.span ℝ (x '' (extraSurvivors (orthGraph x) F M : Set V)) = ⊤ ∧ 3 ≤ (extraSurvivors (orthGraph x) F M).card ∧
    ∀ s ∈ M, ∃ s' ∈ M, s' ≠ s ∧ ∃ y ∈ extraSurvivors (orthGraph x) F M, ExtraIn (orthGraph x) F s' y := by
  have h2 := hit_add_unhit (F := F) (S := M)
  rw [m.hit_card] at h2
  have e : survivors (orthGraph x) F M = extraSurvivors (orthGraph x) F M :=
    Finset.Subset.antisymm (by have := survivors_sub (G := orthGraph x) (M := M) flat; rwa [h0, Finset.empty_union] at this) extraSurvivors_sub
  have h3 := span_top hx hF hU hS (by omega)
  have h4 := three_le hx hF hU hS (by omega)
  refine ⟨e ▸ h3, e ▸ h4, fun s hs => ?_⟩
  obtain ⟨y, hy, s', hs', n, a, a'⟩ := two_origins hx hF hU hS (by omega) s
  rw [e] at hy
  refine ⟨s', hs', n, y, hy, a, fun ⟨t, ht, h5, h6⟩ => ?_⟩
  -- `y` is on an unhit base and on the hit base `t`, so it would be a crossing ray
  obtain ⟨u, hu, yu⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hy).1
  have f := split_times (F := F) (S := M) y
  have p : 0 < cc F M y := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨ht, s', hs', h5⟩, h6⟩⟩
  have q : 0 < ((unhit F M).filter fun t => y ∈ t).card := Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, yu⟩⟩
  have := flat y
  have : y ∈ crossing F M := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, ht, h6⟩, by omega, by omega⟩
  rw [h0] at this; exact absurd this (Finset.notMem_empty _)
end

section
variable {x : V → E} {S : Finset V} (hx : Cutting.IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : NineRequired.Uncolourable x F) (hS : Cutting.NoRightAngle x (S : Set V)) (h4 : (unhit F S).card ≤ 4)
include hx hF hU hS h4

/-- **At most four unhit bases: one of them has two members in `H`.** -/
theorem two_on_a_base : ∃ t ∈ unhit F S, ∃ y ∈ t, ∃ z ∈ t, y ≠ z ∧ y ∈ survivors (orthGraph x) F S ∧ z ∈ survivors (orthGraph x) F S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, c1, c2, c3⟩ := SevenApart.four_triples (SevenApart.noSquare hx) (unhit F S) (fun t ht => hF t (Finset.mem_filter.1 ht).1) h4 {a | a ∈ raysOf (unhit F S) ∧ a ∉ survivors (orthGraph x) F S} (by
    intro t ht
    have h := hF t (Finset.mem_filter.1 ht).1
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 h.2
    have av : ∀ v ∈ ({a, b, d} : Finset V), v ∈ raysOf (unhit F S) := fun v hv => Finset.mem_biUnion.2 ⟨_, ht, hv⟩
    have H := hcon _ ht
    by_cases ha : a ∈ survivors (orthGraph x) F S
    · exact ⟨b, by simp, d, by simp, bd, ⟨av b (by simp), H a (by simp) b (by simp) ab ha⟩, av d (by simp), H a (by simp) d (by simp) ad ha⟩
    · by_cases hb : b ∈ survivors (orthGraph x) F S
      · exact ⟨a, by simp, d, by simp, ad, ⟨av a (by simp), ha⟩, av d (by simp), H b (by simp) d (by simp) bd hb⟩
      · exact ⟨a, by simp, b, by simp, ab, ⟨av a (by simp), ha⟩, av b (by simp), hb⟩)
  have cr : ∀ a ∈ c, ∀ s ∈ S, ¬(orthGraph x).Adj s a := fun a ha s hs h => (c1 ha).2 (Finset.mem_filter.2 ⟨(c1 ha).1, s, hs, h⟩)
  obtain ⟨t, ht, miss⟩ := hU ((S : Set V) ∪ c) (by
    rintro a (ha | ha) b (hb | hb) e h
    exacts [hS a ha b hb e h, cr b hb a ha ⟨e, h⟩, cr a ha b hb (SimpleGraph.Adj.symm (G := orthGraph x) ⟨e, h⟩), c2 a ha b hb ⟨e, h⟩])
  have hu : t ∈ unhit F S := Finset.mem_filter.2 ⟨ht, fun s hs hst => miss s hst (Or.inl hs)⟩
  obtain ⟨a, h1, h2⟩ := c3 t hu
  exact miss a h1 (Or.inr h2)

/-- So the members of `H` are not pairwise nonorthogonal (for any size of `H`, not only three). -/
theorem not_apart : ∃ y ∈ survivors (orthGraph x) F S, ∃ z ∈ survivors (orthGraph x) F S, (orthGraph x).Adj y z := by
  obtain ⟨t, ht, y, hy, z, hz, n, h1, h2⟩ := two_on_a_base hx hF hU hS h4
  exact ⟨y, h1, z, h2, (listed hx hF).adj (Finset.mem_filter.1 ht).1 hy hz n⟩
end

end ThreeNeighbours
