import RestorationChance.Examples
import RestoredHoles.Examples

/-! # Two holes on thirty rays with at most 69 right angles (062h), from two explicit integrals

`RestoredHoles` assumes a lower bound for the chance of the restoration event.  Here the only assumption about it is a lower bound for the integral of 062d section 7. -/

open SeventyTwo TriangleRules FrameCover HoleLimits RestoredHoles RestorationChance

namespace SixtyNineAngles

/-- **The computed tables (hypothesis)**: `U` has the values of `loss_arcs.cpp`; `F` is at most the integral of 062d section 7, as `restore_leaf.cpp` shows; the other lines are the
comparisons between the two tables in `extra_pairs.py`. -/
def Computed : Prop := ∃ U F c45 c30 w, MoreLoss U ∧ IntTable U F c45 c30 w

theorem Computed.tables (h : Computed) : Tables := by
  obtain ⟨U, F, c45, c30, w, h1, h2⟩ := h
  exact ⟨U, F, c45, c30, w, h1, table h2⟩

/-- **Thirty rays, each in a base, with at most 69 right angles: two holes suffice.** -/
theorem sixty_nine (h : Computed) {V : Type} [Fintype V] {x : V → E} (hx : Rays x) (h30 : Fintype.card V = 30) (hc : ∀ v, Covered x v) (h69 : angles x ≤ 69) : HolesSuffice x 2 :=
  sixtyNine h.tables V x hx h30 hc h69

/-- Thirty rays in bases for which two holes do not suffice have 70 to 75 right angles. -/
theorem obstruction (h : Computed) {V : Type} [Fintype V] {x : V → E} (hx : Rays x) (h30 : Fintype.card V = 30) (hc : ∀ v, Covered x v) (no : ¬HolesSuffice x 2) :
    70 ≤ angles x ∧ angles x ≤ 75 := RestoredHoles.obstruction h.tables hx h30 hc no

/-- For a Kochen-Specker system: at most two holes, and the bases through them number at least three. -/
theorem ks_thirty (h : Computed) {V : Type} [Fintype V] {x : V → E} (hK : IsKS x) (h30 : Fintype.card V = 30) (hc : ∀ v, Covered x v) (h69 : angles x ≤ 69) :
    ∃ H : Finset V, H.card ≤ 2 ∧ Holes x H ∧ 3 ≤ ∑ v ∈ H, mult x v := RestoredHoles.ks_thirty h.tables hK h30 hc h69

end SixtyNineAngles
