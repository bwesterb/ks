import ForcedTwentyEight.Main
import VirtualContact.Examples

/-!
# Controls

The 18 integer vectors of `VirtualContact.Examples`: exactly ten bases, and two rays with `|cos| = 1/6`.
* `needs_forced`: the theorem is false without the assumption that the two rays are forced.
* `not_both`: so one of these two rays is 0 in some colouring.
* `missing_y`: the count of missing contacts is not always 0 (in these ten bases a pair without common ray and without right angle).
* No ten bases are known that force two rays at `|cos| ≤ 1/3` (057j: there are none), so no example can meet all hypotheses together.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace ForcedTwentyEight.Examples

open VirtualContact.Examples (y ten_exist rays_y angle_y)

theorem needs_forced : ¬∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 → a ≠ b →
    TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 → 29 ≤ {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard := by
  intro h
  have h1 := h _ y 5 14 rays_y ten_exist.2.1 (by decide) (by rw [angle_y]; norm_num)
  have h2 := Set.ncard_le_ncard (Set.subset_univ {v | ∃ t ∈ Cutting.bases y, v ∈ t}) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2
  omega

theorem not_both : ¬(PentagonCut.ForcedAt y (Cutting.bases y) 5 ∧ PentagonCut.ForcedAt y (Cutting.bases y) 14) := fun ⟨h1, h2⟩ => by
  have := forcedPair_28 _ y 5 14 rays_y (by simp) ten_exist.2.1
    (VirtualContact.colours_ten rays_y (fun _ ht => PentagonCut.mem_bases.1 ht) ten_exist.2.1.le) (by decide) h1 h2
  rw [angle_y] at this; norm_num at this

/-- Bases without a common ray, and with a right angle between them. -/
theorem contact_y : ¬NoContact y {0, 2, 8} {5, 7, 13} := fun h =>
  h.2 2 (by decide) 7 (by decide) ((VirtualContact.Examples.inner_y_zero 2 7).2 (by decide +kernel))

/-- **A missing contact.** -/
theorem missing_y : NoContact y {0, 4, 17} {1, 13, 15} := by
  refine ⟨by decide, fun a ha b hb e => ?_⟩
  have k : ∀ a ∈ ({0, 4, 17} : Finset (Fin 18)), ∀ b ∈ ({1, 13, 15} : Finset (Fin 18)), VirtualContact.Examples.ip a b ≠ 0 := by decide +kernel
  exact k a ha b hb ((VirtualContact.Examples.inner_y_zero a b).1 e)

end ForcedTwentyEight.Examples
