import TurnsHarmonic.Joint
import TurnsHarmonic.Count
import TurnsHarmonic.Estimates

/-!
# The main theorems, without hypotheses

* `jointBound`: the matrix bound (1).
* `inequality_two` (`Harmonic.lean`): the inequality (2).
* `localEstimates` (`Estimates.lean`): the tables of section 4.
* `extraPairsTheorem`: at least 34, 34, 33 extra pairs on 29 rays, 34, 33 on 30 rays.
-/

namespace TurnsHarmonic

/-- **(1).** -/
theorem jointBound : JointBound := fun _ hR => joint hR

/-- **The theorem of 040b.** -/
theorem extraPairsTheorem : ExtraPairs := fun x s h => extraPairs localEstimates x s h

end TurnsHarmonic
