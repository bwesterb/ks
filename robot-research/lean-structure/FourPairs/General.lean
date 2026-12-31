import FourPairs.Main

/-!
# Consequences and other numbers
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting NineRequired TwoSidedRepairs

namespace FourPairs

variable {V : Type} {x : V → E} {v y : V} {F : Finset (Finset V)}

/-- **No ray `y` at a right angle to `v` lies in all pair contexts**: some base of the list misses `y` and contains another ray at a right angle to `v`.
In particular at least two such rays occur in the list.  (Uses 027c only.) -/
theorem two_horizontals (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) (hy : ⟪x v, x y⟫_ℝ = 0) :
    ∃ t ∈ F, y ∉ t ∧ ∃ z ∈ t, ⟪x v, x z⟫_ℝ = 0 := by
  obtain ⟨n, m⟩ := nine_miss hx hF rt_retained (forbids_of hf) h9
  obtain ⟨t, ht, h⟩ := Nine.exists_other (Y := y) ⟨hx, fun t ht => ⟨hF t ht, m t ht⟩, hf, n, hy⟩
  obtain ⟨tF, z, hz, h0⟩ := mem_pairs.1 ht
  exact ⟨t, tF, h, z, hz, h0⟩

/-- **Pair contexts and horizontal rays**: with `b` pair contexts there are at least `b / 3` rays at a right angle to `v` in the list: `b ≤ 3 z`. -/
theorem pairs_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) :
    (ActivePairs.pairs x v F).card ≤ 3 * ((ActivePairs.rays F).filter fun z => ⟪x v, x z⟫_ℝ = 0).card := by
  have sub : ActivePairs.pairs x v F ⊆ ((ActivePairs.rays F).filter fun z => ⟪x v, x z⟫_ℝ = 0).biUnion fun z => through F z := fun t ht => by
    obtain ⟨tF, z, hz, h0⟩ := mem_pairs.1 ht
    exact Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, tF, hz⟩, h0⟩, mem_through.2 ⟨tF, hz⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun z hz => at_most_three hx hF h9 hf (Finset.mem_filter.1 hz).2

/-- **Uncolourable lists.**  If a ray `v` lies in all but nine bases of an uncolourable list (the most that is possible, `NineRequired.members_le`), then every ray at a
right angle to `v` lies in at most four bases of the list, however long it is. -/
theorem neighbour_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hu : Uncolourable x F) (h9 : F.card ≤ (through F v).card + 9) (hy : ⟪x v, x y⟫_ℝ = 0) :
    (through F y).card ≤ 4 := by
  have hf : Forces x (F \ through F v : Finset (Finset V)) v := fun c h1 h2 => by
    obtain ⟨t, ht, m⟩ := hu c h1
    exact ⟨t, by simpa [through] using ⟨ht, fun _ h => m v h h2⟩, m⟩
  have sub : through F v ⊆ F := Finset.filter_subset _ _
  have k := at_most_three hx (fun t ht => hF t (Finset.mem_sdiff.1 ht).1) (by rw [Finset.card_sdiff_of_subset sub]; omega) hf hy
  have one : ((through F y).filter fun t => v ∈ t).card ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨sF, ys⟩ := mem_through.1 s1
    obtain ⟨tF, yt⟩ := mem_through.1 t1
    have n : v ≠ y := fun e => hx.ne_zero v (inner_self_eq_zero (𝕜 := ℝ).1 (by rw [← e] at hy; exact hy))
    exact base_eq hx (hF s sF) (hF t tF) n s2 ys t2 yt
  have two : (through F y).filter (fun t => v ∉ t) ⊆ through (F \ through F v) y := fun t ht => by
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨tF, yt⟩ := mem_through.1 t1
    exact mem_through.2 ⟨Finset.mem_sdiff.2 ⟨tF, fun h => t2 (mem_through.1 h).2⟩, yt⟩
  have := Finset.card_le_card two
  have := Finset.card_filter_add_card_filter_not (s := through F y) fun t => v ∈ t
  omega

end FourPairs
