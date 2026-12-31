import HeightSupports.Records
import HeightSupports.Intervals
import HeightSupports.Moving

/-!
# Minimum supports give intervals for the heights of rays: main theorems (math-model 056bc)

No hypothesis on tables or searches is left: the table `B` is the one proved in `NineCuts` (027h, section 2).

* Section 1: `support_interval_active` (the text's setting) and `support_interval` (any set of selectable rays that contains the active ones), `span_bound`,
  `pair_bound` in `Bounds.lean`; `main_interval` below puts (1) and the consequences for the sizes together.
* Section 2: `mem_visit`, `visit_maximal`, `mem_propagate`, `on_exact`, `off_exact`, `all_supports` in `Records.lean`.
* Section 3: `base_sum`, `pair_sum`, `path_rule`, `sound`, `no_realisation`, `cost_ge` in `Intervals.lean`.
* Section 4: `needs_edge`, `mate_case`, `extra_case`, `reduced_twelve`, `four_active`, `slots_count` in `Moving.lean`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace HeightSupports

/-- **Section 1 for an active ray.**  `x`: different rays; `X`: any direction; `F`: finitely many bases; `H`: some of the right angles, with all pairs inside
the bases.  Let `i`, `j` be the least sizes of a subfamily of `F` that cannot be met, by rays not perpendicular to `X` of which no two are a pair of `H`, with
`v` selected and with `v` omitted.  Then `1 - B(j) ≤ c(v) ≤ B(i)`, `i ≥ 2`, `i + j ≥ 10`, and `j ≥ 3` if `v` is not on the line of `X`. -/
theorem main_interval {V : Type} {H : SimpleGraph V} {F : Finset (Finset V)} {x : V → E} {X : E} (hx : IsRays x) (hX : X ≠ 0) (hF : ∀ t ∈ F, IsBase x t)
    (hH : H ≤ orthGraph x) (hf : Full H F) {v : V} (hv : ⟪X, x v⟫_ℝ ≠ 0) :
    let S := {a | ⟪X, x a⟫_ℝ ≠ 0}
    (1 - B (forceSize H S F v) ≤ cosSq X (x v) ∧ cosSq X (x v) ≤ B (forbidSize H S F v)) ∧ 2 ≤ forbidSize H S F v ∧
      10 ≤ forbidSize H S F v + forceSize H S F v ∧ (cosSq X (x v) ≠ 1 → 3 ≤ forceSize H S F v) := by
  intro S
  have R : Realises H S F x X := ⟨hx, hX, hF, fun _ _ hab => (hH hab).2, fun _ h => h⟩
  exact ⟨support_interval R v, two_le_forbidSize R hv, ten_le R hv, three_le_forceSize R hf⟩

end HeightSupports
