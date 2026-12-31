import PentagonCut.StatementPair

/-!
# Two forced ones on ten bases, 28 rays (057e, sections 4 to 6): statement

Definition only.  Source: math-model 057e (`frame-cliques/057e-seven-dense-frames.md`), by another model.  Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `Cutting.IsRays x`: nonzero vectors on different lines; `Cutting.bases x`: ALL bases (three rays at right
angles) among the rays; `TwoTerminals.absCos v w = |v · w| / (‖v‖ ‖w‖)`; `PentagonCut.ForcedAt x F v`: `v` is in every set of rays that has no two at a
right angle and meets every member of `F`; `PentagonCut.ForcedPair N`: two such rays for exactly ten bases on at most `N` rays have `|cos| > 1/3`.
-/

open TriangleRules Exchange Cutting

namespace ForcedTwentyEight

/-- **057e**: exactly ten bases among the rays; two different rays that are 1 in every colouring, with `|cos| ≤ 1/3`: then at least 29 rays occur in the ten bases.
(There may be more rays, in no base.) -/
def AtLeast29 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 → a ≠ b →
  PentagonCut.ForcedAt x (Cutting.bases x) a → PentagonCut.ForcedAt x (Cutting.bases x) b → TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 →
  29 ≤ {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard

end ForcedTwentyEight
