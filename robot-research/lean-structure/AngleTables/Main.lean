import AngleTables.Estimates
import MarkedComparisons.Main

/-!
# The main results

Source: math-model 042c (`three-bowties/042c-marked-comparisons.md`), by another model; the statements are those of
`MarkedComparisons` (`Statement.lean`, `Local.lean` there).

* `restBounds`: all rows of the two tables of local bounds that `MarkedComparisons` assumed;
* `extraPairs`, `line_six`: the theorem of 042c, without a hypothesis.
-/

open TriangleRules

namespace AngleTables

/-- **The local bounds of 042c.** -/
theorem localBounds : MarkedComparisons.LocalBounds := MarkedComparisons.localBounds restBounds

/-- **The theorem of 042c.**  Eleven bases, no ray in three of them, at most one second centre in a base.  29 rays: at least
37, 36, 35 right angles in no base, if 0, 1, 2 bases contain two centres.  30 rays: at least 36, 35, if 0, 1 bases do. -/
theorem extraPairs : MarkedComparisons.ExtraPairs := MarkedComparisons.extraPairs_rest restBounds

/-- 29 rays, four centres, one base with two centres: at least 36 extra pairs. -/
theorem line_six {V : Type} [Fintype V] (x : V → E) (S : TurnsHarmonic.Eleven x 1) (h : Fintype.card V = 29) :
    36 ≤ ThreeLoose.numExtra (orthGraph x) := MarkedComparisons.line_six restBounds x S h

end AngleTables
