import SevenCaps.Main

/-!
# More general forms

* `transport` (Transport.lean): any space of finite measure with a distance, any two finite covers.
* `chain` (Slots.lean): any number of centres on a circle of any circumference.
* `eight_of_cover_of_check` (Core.lean): any certificate, not only this one.
* Below: seven bases with repetitions, and the statement about lists that do not force.
-/

open TriangleRules Exchange CapCircles

namespace SevenCaps

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- **Any seven bases** (repetitions allowed; rays may be parallel or shared; `p` need not be a ray of the system) leave a
direction less than 45 degrees from `p` that is less than 45 degrees from a ray of each of them. -/
theorem uncovered_family {p : E} (hx : ∀ v, x v ≠ 0) (hp : p ≠ 0) (t : Fin 7 → Finset V) (ht : ∀ i, IsBase x (t i)) :
    ∃ u : E, Near u p ∧ ∀ i, ∃ a ∈ t i, Near u (x a) := by
  classical
  obtain ⟨u, h1, h2⟩ := uncovered (F := Finset.univ.image t) hx hp (by simpa using ht)
    (Finset.card_image_le.trans (by simp))
  exact ⟨u, h1, fun i => h2 (t i) (by simp)⟩

/-- **At most seven bases force nothing outside themselves**: they force to 0 no ray that lies in none of them. -/
theorem not_forced (hx : Cutting.IsRays x) {v : V} (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (h7 : F.card ≤ 7) :
    ¬Cutting.Forces x F v := fun h => by
  have := basePrice_eight x v F hx hF h
  omega

end SevenCaps
