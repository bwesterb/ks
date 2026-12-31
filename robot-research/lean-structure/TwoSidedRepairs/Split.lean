import TwoSidedRepairs.Slots
import SplitSlots.Uses

/-! The named hypothesis `Splits` follows from the library `SplitSlots` for at most two full contexts. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting NineRequired

namespace TwoSidedRepairs
variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

theorem splits (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h9 : F.card = 9) (h7 : 7 ≤ (ActivePairs.pairs x v F).card) : Splits x v F := by
  classical
  intro hf f hf'
  have := (SplitSlots.nine_seven hx hF h9 h7).1 hf
  by_contra hcon
  push Not at hcon
  refine this ⟨f, hf', fun s hs t ht h => hcon s hs t ht ?_⟩
  have r : ∀ s ∈ F, (s, f s) ∈ F ×ˢ ActivePairs.rays F := fun s hs =>
    Finset.mem_product.2 ⟨hs, by unfold ActivePairs.rays; exact Finset.mem_biUnion.2 ⟨s, hs, (hf' s hs).1⟩⟩
  exact Finset.mem_filter.2 ⟨Finset.mk_mem_sym2_iff.2 ⟨r s hs, r t ht⟩, s, t, f s, f t, rfl, h.1, (hf' s hs).1, (hf' t ht).1, (hf' s hs).2, (hf' t ht).2, h.2⟩

/-- **Both parts of 056al without a hypothesis about the splitting.** -/
theorem seven_forced' (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hf : Forces x F v) (h9 : F.card = 9)
    (h7 : (ActivePairs.pairs x v F).card = 7) :
    (slotContacts x v F).card ≤ 31 ∧ (exceptional x v F (SlotBlocker (slotContacts x v F))).card ≤ 1 ∧
      ∀ t ∈ ActivePairs.pairs x v F, ∃ up, ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 → ∀ h ∈ t, ⟪x v, x h⟫_ℝ = 0 →
        ∃ y, SlotBlocker (slotContacts x v F) t u y ∧ Side x v h up y := seven_forced hx hF (splits hx hF h9 h7.ge) hf h9 h7

end TwoSidedRepairs
