import SixPairs.Main
import FourPairs.General

/-!
# Consequences and other numbers (not in the text)

`FourPairs.at_most_three` (056bo) is used in `pairs_le` and `three_labels` only.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange NineRequired
open Cutting hiding through mem_through base_orth
open TwoSidedRepairs FourPairs

namespace SixPairs

variable {V : Type} {x : V → E} {v A B C : V} {F : Finset (Finset V)}

/-- **Three labels**: three different rays at right angles to `v` occur at most seven times together. -/
theorem three_labels (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) (hA : ⟪x v, x A⟫_ℝ = 0) (hB : ⟪x v, x B⟫_ℝ = 0)
    (hC : ⟪x v, x C⟫_ℝ = 0) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) : (through F A).card + (through F B).card + (through F C).card ≤ 7 := by
  have h1 := at_most_five hx hF h9 hf hA hB hAB
  have h2 := at_most_five hx hF h9 hf hA hC hAC
  have h3 := at_most_five hx hF h9 hf hB hC hBC
  omega

/-- **Pair contexts and labels**: with `b` pair contexts there are at least `(b - 1) / 2` rays at right angles to `v` in the list: `b ≤ 2 z + 1`. -/
theorem pairs_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 9) (hf : Forces x F v) :
    (ActivePairs.pairs x v F).card ≤ 2 * ((ActivePairs.rays F).filter fun z => ⟪x v, x z⟫_ℝ = 0).card + 1 := by
  set Z := (ActivePairs.rays F).filter fun z => ⟪x v, x z⟫_ℝ = 0 with hZ
  have sub : ActivePairs.pairs x v F ⊆ Z.biUnion fun z => through F z := fun t ht => by
    obtain ⟨tF, z, hz, h0⟩ := mem_pairs.1 ht
    exact Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨t, tF, hz⟩, h0⟩, mem_through.2 ⟨tF, hz⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  have hor : ∀ z ∈ Z, ⟪x v, x z⟫_ℝ = 0 := fun z hz => (Finset.mem_filter.1 hz).2
  by_cases k : ∃ a ∈ Z, 3 ≤ (through F a).card
  · obtain ⟨a, ha, a3⟩ := k
    have a4 := at_most_three hx hF h9 hf (hor a ha)
    have rest : ∑ z ∈ Z.erase a, (through F z).card ≤ (Z.erase a).card • 2 := Finset.sum_le_card_nsmul _ _ _ fun z hz => by
      have := at_most_five hx hF h9 hf (hor a ha) (hor z (Finset.mem_of_mem_erase hz)) (Finset.ne_of_mem_erase hz).symm
      omega
    rw [← Finset.add_sum_erase _ _ ha]
    have c := Finset.card_erase_add_one ha
    rw [smul_eq_mul] at rest
    omega
  · push Not at k
    have := Finset.sum_le_card_nsmul Z (fun z => (through F z).card) 2 fun z hz => by have := k z hz; omega
    rw [smul_eq_mul] at this
    omega

/-- Bases with two given rays at a right angle: at most one. -/
theorem common_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hAB : A ≠ B) : ((through F A).filter fun t => B ∈ t).card ≤ 1 :=
  Finset.card_le_one.2 fun s hs t ht => by
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 hs
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    obtain ⟨sF, As⟩ := mem_through.1 s1
    obtain ⟨tF, At⟩ := mem_through.1 t1
    exact base_eq hx (hF s sF) (hF t tF) hAB As s2 At t2

/-- **Uncolourable lists.**  If `v` lies in all but nine bases of an uncolourable list (the most that is possible, `NineRequired.members_le`), then two different
rays at right angles to `v` occur at most seven times together in the whole list, however long it is. -/
theorem neighbours_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hu : Uncolourable x F) (h9 : F.card ≤ (through F v).card + 9) (hA : ⟪x v, x A⟫_ℝ = 0)
    (hB : ⟪x v, x B⟫_ℝ = 0) (hAB : A ≠ B) : (through F A).card + (through F B).card ≤ 7 := by
  have hf : Forces x (F \ through F v : Finset (Finset V)) v := fun c h1 h2 => by
    obtain ⟨t, ht, m⟩ := hu c h1
    exact ⟨t, by simpa [through] using ⟨ht, fun _ h => m v h h2⟩, m⟩
  have sub : through F v ⊆ F := Finset.filter_subset _ _
  have k := at_most_five hx (fun t ht => hF t (Finset.mem_sdiff.1 ht).1) (by rw [Finset.card_sdiff_of_subset sub]; omega) hf hA hB hAB
  have one : ∀ y, ⟪x v, x y⟫_ℝ = 0 → (through F y).card ≤ (through (F \ through F v) y).card + 1 := fun y hy => by
    have n : y ≠ v := fun e => hx.ne_zero v (inner_self_eq_zero (𝕜 := ℝ).1 (by rw [e] at hy; exact hy))
    have a := common_le hx hF n
    have two : (through F y).filter (fun t => v ∉ t) ⊆ through (F \ through F v) y := fun t ht => by
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      obtain ⟨tF, yt⟩ := mem_through.1 t1
      exact mem_through.2 ⟨Finset.mem_sdiff.2 ⟨tF, fun h => t2 (mem_through.1 h).2⟩, yt⟩
    have := Finset.card_le_card two
    have := Finset.card_filter_add_card_filter_not (s := through F y) fun t => v ∈ t
    omega
  have := one A hA
  have := one B hB
  omega

/-- **Ten bases that force a one.**  If at most ten bases force the ray `u` to one and `z` is another ray of a listed base through `u`, then `u` and `z` occur at
most seven times together.  So if `u` occurs four times (the most by `FourPairs.at_most_four`), each of its mates occurs at most three times. -/
theorem mate_le (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card ≤ 10) {u z : V} (hu : ForcesOne x F u) {t : Finset V} (tF : t ∈ F) (ut : u ∈ t)
    (zt : z ∈ t) (uz : u ≠ z) : (through F u).card + (through F z).card ≤ 7 := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < ((t.erase u).erase z).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨uz.symm, zt⟩), Finset.card_erase_of_mem ut, (hF t tF).card_eq]; norm_num)
  obtain ⟨wz, hw⟩ := Finset.mem_erase.1 hw
  obtain ⟨wu, wt⟩ := Finset.mem_erase.1 hw
  have o1 := FourPairs.base_orth (hF t tF) wt ut wu
  have o2 := FourPairs.base_orth (hF t tF) wt zt wz
  have hf : Forces x (F.erase t : Finset (Finset V)) w := by
    intro c h1 h2
    by_contra hc
    push Not at hc
    refine h1 w h2 u (hu c h1 fun s hs => ?_) wu o1
    by_cases e : s = t
    · exact ⟨w, e ▸ wt, h2⟩
    · exact hc s (by simpa using ⟨hs, e⟩)
  have k := at_most_five hx (fun s hs => hF s (Finset.mem_of_mem_erase hs)) (by rw [Finset.card_erase_of_mem tF]; omega) hf o1 o2 uz
  have one : ∀ y, (through F y).card ≤ (through (F.erase t) y).card + 1 := fun y => by
    refine (Finset.card_le_card (t := insert t (through (F.erase t) y)) fun s hs => ?_).trans (Finset.card_insert_le _ _)
    obtain ⟨h1, h2⟩ := mem_through.1 hs
    by_cases e : s = t
    · exact e ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (mem_through.2 ⟨Finset.mem_erase.2 ⟨e, h1⟩, h2⟩)
  have := one u
  have := one z
  omega

end SixPairs
