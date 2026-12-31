import ForcedOne24.Main
import ForcedOne24.Cuts
import ForcedOne24.Cells
import LowMates.Examples
import SmallCuts.Examples
import ForcedCosts.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood LowMates.Kernel LowMates.Examples

namespace ForcedOne24.Examples

/-- **The number cannot grow beyond 25**: 25 rays with a ray that is 1 in every colouring are known.  So the least number is 24 or 25. -/
theorem not_forcedOneNeeds_26 : ¬TypeCosts.ForcedOneNeeds 26 := fun h => not_oneNeeds_26 (forcedOneNeeds_iff.1 h)

theorem least_number (S : Searches) (N : ℕ) (h : ForcedOne.OneNeeds N) (h' : ¬ForcedOne.OneNeeds (N + 1)) : N = 24 ∨ N = 25 := by
  have h1 : ¬N < 24 := fun k => h' (oneNeeds_mono (by omega) S.oneNeeds_24)
  have h2 : ¬26 ≤ N := fun k => not_oneNeeds_26 (oneNeeds_mono k h)
  omega

/-- **Two rays at a right angle that are 0 in every colouring exist** on 25 rays (two mates of the forced one), and the system has a colouring: 057zzf is
about something. -/
theorem perpendicular_exists : ∃ (x : Fin 25 → E) (v w : Fin 25), IsRays x ∧ Orth x v w ∧ BothZero x v w ∧ ∃ c, IsColouring x Set.univ c := by
  obtain ⟨a, b, m⟩ : ∃ a b, Mates (ray 25 v25) 16 a b := by
    have : (0 : Fin 25) ∈ mates (ray 25 v25) 16 := by rw [mates25]; simp
    exact ⟨0, this⟩
  refine ⟨_, a, b, rays25, m.orth, fun c hc => ⟨fun k => ?_, fun k => ?_⟩, colourable25⟩
  · exact col_indep rays25 hc (one25 c hc) k m.left
  · exact col_indep rays25 hc (one25 c hc) k m.right

/-- **The right angle is used**: without it (here even with `v = w`) the bound 23 is false; on 21 rays one ray is 0 in every colouring. -/
theorem orth_needed : ∃ (x : Fin 21 → E) (v : Fin 21), IsRays x ∧ BothZero x v v :=
  ⟨_, 20, ForcedCosts.Examples.degree_three.1, fun c hc => ⟨ForcedCosts.Examples.degree_three.2.1 c hc, ForcedCosts.Examples.degree_three.2.1 c hc⟩⟩

/-- **The graphs of section 3 exist** where a forced one exists: on the 25 rays (four wings) there is such a graph.  So `IsWingCover` is not contradictory in
itself, and the number of rays is what `TwoWingSearch` uses. -/
theorem wing_cover_25 : ∃ G, IsWingCover (ray 25 v25) 16 G := exists_wing_cover rays25 ex25.2.2.2.1 least25

/-- **The assumptions of section 6 can be met**: there is a critical system with at most 31 rays. -/
theorem cuts_system : ∃ (V : Type) (_ : Fintype V) (x : V → E), RayCritical x ∧ Fintype.card V ≤ 31 := SmallCuts.Examples.system

/-- **The small side of a two-vertex cut is real**, with the overlap 1/3 of the bound. -/
theorem clifton_side : ∃ x : Fin 8 → E, IsRays x ∧ SmallCuts.IsClifton x Set.univ 0 1 := by
  obtain ⟨x, h1, h2, -⟩ := SmallCuts.Examples.clifton_real; exact ⟨x, h1, h2⟩

end ForcedOne24.Examples
