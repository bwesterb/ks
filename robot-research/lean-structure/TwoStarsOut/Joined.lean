import TwoStarsOut.Main
import TwoStars.Main

/-!
# The theorem without hypotheses

`Main.lean` with the two results of math-model 020 proved in the library `TwoStars`.
-/

namespace TwoStarsOut

open TriangleRules

/-- **math-model 023, complete.**  Eleven triples of pairwise orthogonal rays of 3-space cover 29 rays, two rays
lie in three of them each, no triple contains both: some set of rays without a right angle meets all
eleven triples. -/
theorem no_two_stars {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V)
    (h : TwoStars.IsTwoStars x T v w) : ¬GraphUncolourable (orthGraph x) T :=
  main TwoStars.twoStars TwoStars.savings x T v w h

end TwoStarsOut
