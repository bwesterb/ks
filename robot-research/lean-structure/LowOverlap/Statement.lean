import PentagonCut.StatementPair
import PentagonCut.StatementTwelve
import AlmostAllContacts.Statement

/-!
# Ten bases cannot force two rays at `|cos| ≤ 1/3` (057j): statements

Definitions and statements (as `Prop`s) only.  Source: math-model 057j (`type-costs/057j-ten-bases-cannot-force-a-clifton-pair.md`), by another model.
Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `Cutting.IsRays x`: nonzero vectors on different lines; `Cutting.bases x`: ALL bases (three rays at right
angles) among the rays; `TwoTerminals.absCos v w = |v · w| / (‖v‖ ‖w‖)`; `PentagonCut.ForcedAt x F v`: `v` is in every set of rays that has no two rays at
a right angle and meets every member of `F` (every right angle between the rays counts); `PentagonCut.RayCritical x`: the rays have no colouring, but have one
after any one ray is deleted; `PentagonCut.IsPentagon x c`: five different rays, each at a right angle to the next, cyclically; `PentagonCut.rest x c`: the
graph of right angles without these five rays.

Named hypotheses (all from other libraries):
* `PentagonCut.ForcedPair 28` (057e, with 057d for 27 rays): the theorem below for at most 28 rays;
* `AlmostAllContacts.EightUnique` (057i, section 2, two programs): eight disjoint bases without an external triangle and with 25 contacts have only one
  pattern of contacts.  It is used only through `TwoMoreLines.ContactBound 9 30` and `ContactBound 10 37`: at most 30, 37 contacts between 9, 10 disjoint bases;
* for the corollary, the three searches of 055 and 055b, statements about finite graphs: `SixSingleton`, `ThreeTriangles`, `TwelveSearch`.
-/

open TriangleRules Exchange Cutting

namespace LowOverlap

/-- **The theorem of 057j.**  Finitely many rays with exactly ten bases, any number of rays: two different rays that are 1 in every colouring have `|cos| > 1/3`. -/
def TenBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 → a ≠ b →
  PentagonCut.ForcedAt x (Cutting.bases x) a → PentagonCut.ForcedAt x (Cutting.bases x) b → 1 / 3 < TwoTerminals.absCos (x a) (x b)

/-- **The part that is proved here**: with `|cos| ≤ 1/3` at most 28 rays occur in the ten bases. -/
def AtMost28 : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → (Cutting.bases x).card = 10 → a ≠ b →
  PentagonCut.ForcedAt x (Cutting.bases x) a → PentagonCut.ForcedAt x (Cutting.bases x) b → TwoTerminals.absCos (x a) (x b) ≤ 1 / 3 →
  {v | ∃ t ∈ Cutting.bases x, v ∈ t}.ncard ≤ 28

/-- **The corollary of 057j**: a ray-critical system with exactly twelve bases, any number of rays, stays connected when the five rays of a pentagon are deleted. -/
def TwelveConnected : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (c : Fin 5 → V), PentagonCut.RayCritical x → PentagonCut.IsPentagon x c →
  (Cutting.bases x).card = 12 → (PentagonCut.rest x c).Connected

end LowOverlap
