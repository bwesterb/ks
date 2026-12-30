import TangentTurns.Matrix
import TangentTurns.Count
import TangentTurns.Table

/-!
# The main theorems (math-model 040c)

* `matrixBound : MatrixBound`: the matrix bound (1), and `matrixBound_sharp`; no computation.
* `inequality_two_t` (`Turn.lean`): inequality (2) without the winners, for any `l ≥ 0`, `κ` with `V + l J ≤ κ`.
* `localEstimates : LocalEstimates` (`Table.lean`): the tables of section 3, by computation in the kernel.
* `extraPairs : ExtraPairs`: at least 36, 35, 34 extra pairs on 29 rays, 35, 34 on 30 rays.  No hypotheses.
-/

namespace TangentTurns

/-- **The theorem of 040c.** -/
theorem extraPairs : ExtraPairs := extraPairs_of matrixBound localEstimates

end TangentTurns
