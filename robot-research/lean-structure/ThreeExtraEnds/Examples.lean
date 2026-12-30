import ThreeExtraEnds.Main
import TwoExtraEnds.Examples

/-!
# Controls

No uncolourable list on at most 30 rays is known, so the hypotheses of the theorems cannot be met by an example.
* `ck_ends`: the 31 rays of Conway and Kochen meet all hypotheses except the bound (31 for 30), and have three extra ends, shown directly.
* `needs_uncolourable`: two bases with a common ray meet all other hypotheses, and have no extra end: the conclusions of `OneRay`,
  `TwoRays` and `ThreeEnds` are false for them.
-/

open Classical
open TriangleRules Exchange Cutting Exchange.Examples SharedDegree TwoExtraEnds
open scoped InnerProductSpace

namespace ThreeExtraEnds.Examples

theorem ck_ends : IsRays ck ∧ (∀ t ∈ bases ck, IsBase ck t) ∧ (Partial.raysOf (bases ck)).card ≤ 31 ∧
    SevenCaps.Uncolourable ck (bases ck) ∧ ∃ e₁ e₂ e₃ : Fin 31 × Fin 31, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ IsEnd ck (bases ck) e₁.1 e₁.2 ∧
      IsEnd ck (bases ck) e₂.1 e₂.2 ∧ IsEnd ck (bases ck) e₃.1 e₃.2 := by
  have m1 : ({0, 3, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  have m2 : ({1, 7, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  have m3 : ({2, 4, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  obtain ⟨h1, h2, h3, h4, -⟩ := TwoExtraEnds.Examples.ck_ends
  exact ⟨h1, h2, h3, h4, (15, 2), (15, 4), (15, 0), by decide, by decide, by decide,
    ⟨_, m1, _, m2, by decide, by decide, by decide, ⟨_, m3, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩,
    ⟨_, m1, _, m2, by decide, by decide, by decide, ⟨_, m3, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩,
    ⟨_, m2, _, m3, by decide, by decide, by decide, ⟨_, m1, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩⟩

/-- Without "uncolourable" all three conclusions fail. -/
theorem needs_uncolourable : ∃ T : Finset (Finset (Fin 31)), IsRays ck ∧ (∀ t ∈ T, IsBase ck t) ∧ (Partial.raysOf T).card ≤ 30 ∧
    ∀ v w, ¬IsEnd ck T v w := by
  obtain ⟨T, h1, h2, h3, -, -, h4⟩ := TwoExtraEnds.Examples.needs_uncolourable
  exact ⟨T, h1, h2, h3, h4⟩

end ThreeExtraEnds.Examples
