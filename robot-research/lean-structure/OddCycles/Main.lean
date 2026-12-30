import OddCycles.Rings

/-! # The main theorems of `OddCycles` (math-model 045b) -/

open Classical TriangleRules

namespace OddCycles

/-- **The diameter bound** (section 1 of 045b). -/
theorem main_diameter : Diameter := diameter'

/-- **Bound (1)** of 045b, and the smaller number that is proved. -/
theorem main_share : ShareBound ∧ ShareBoundSharper := ⟨shareBound, shareBoundSharper⟩

/-- **Inequality (2)** of 045b, and the form with `4643` and rings. -/
theorem main_inequality : CycleInequality ∧ CycleInequalitySharper := ⟨cycleInequality, cycleInequalitySharper⟩

/-- 35 contacts with at most two odd cycles, 34 with at most eight. -/
theorem main_fewCycles : FewCycles := fewCycles

/-- **Theorem of 045b.** -/
theorem main : TenRepeats := fun x T hx hT h unc => by
  by_contra hc
  exact hc (of_rings hx hT unc (rings_le_two hx hT (no_branch hx hT unc (by omega)) h))

/-- **Kochen-Specker systems.** -/
theorem main_systems : SystemsThirtyFive := by
  intro V _ x hKS T h
  exact main x T hKS.isRays (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) (by omega) hKS.uncol

end OddCycles
