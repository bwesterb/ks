import NineRequired.Main

/-!
# Eight bases cannot force a zero: general form

Only the bases that miss `v` count; the list may also contain any number of bases through `v`.
-/

open TriangleRules Exchange

namespace NineRequired

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

open Classical in
/-- **All bases through `v` are free.**  If at most eight bases of a finite list miss `v`, there is a set of rays without a right
angle that contains `v` and a ray of every base of the list. -/
theorem exists_choice_through (hx : Cutting.IsRays x) (v : V) (hF : ∀ t ∈ F, IsBase x t) (h8 : (F.filter fun t => v ∉ t).card ≤ 8) :
    ∃ c : Set V, Cutting.NoRightAngle x c ∧ v ∈ c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  obtain ⟨c, h1, h2, h3⟩ := exists_choice hx (F := F.filter fun t => v ∉ t) (v := v)
    (fun t ht => ⟨hF t (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩) h8
  refine ⟨c, h1, h2, fun t ht => ?_⟩
  by_cases hv : v ∈ t
  · exact ⟨v, hv, h2⟩
  · exact h3 t (Finset.mem_filter.2 ⟨ht, hv⟩)

end NineRequired
