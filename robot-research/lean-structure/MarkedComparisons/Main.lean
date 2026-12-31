import MarkedComparisons.Local

/-!
# The main theorems

* `matrixBound : MatrixBound` (`Matrix.lean`): (1) of 042c, `18000 V + 3000 J ≤ 15850`, no hypotheses.
* `reserve_inequality`, `reserve_scaled` (`Reserve.lean`): (2) with reserves, for any reserves and constants, no
  hypotheses.
* `extraPairs (H : LocalBounds) : ExtraPairs` (`Count.lean`): at least 37, 36, 35 extra pairs on 29 rays, 36, 35 on 30
  rays, from the local bounds of section 2.
* `localBounds (H : RestBounds) : LocalBounds` (`Local.lean`): the rows with at most one blocker are proved; the hypothesis
  that remains is `RestBounds`: private rays with `m ≥ 2`, centres with `m ≥ 1`.
* `extraPairs_rest`, `line_six`: the theorem from `RestBounds`; its case of four centres and one base with two of them.
-/

open TriangleRules

namespace MarkedComparisons

/-- **The theorem of 042c from the rows of the tables that remain.** -/
theorem extraPairs_rest (H : RestBounds) : ExtraPairs := extraPairs (localBounds H)

/-- Line 6: 29 rays, four centres, one base with two centres: at least 36 extra pairs. -/
theorem line_six (H : RestBounds) {V : Type} [Fintype V] (x : V → E) (S : TurnsHarmonic.Eleven x 1)
    (h : Fintype.card V = 29) : 36 ≤ ThreeLoose.numExtra (orthGraph x) :=
  ((extraPairs_rest H x 1 S).1 h).2.1 rfl

end MarkedComparisons
