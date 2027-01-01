import NineOff.Main

/-!
# At least nine bases miss every extra pair through thirty rays: statements (math-model 092f)

From `NineOff` (M535): `numB x`: the number `T` of bases; `mul G v`: `r(v)`; `avoid x e`: the bases
with no ray on an axis of the frame `e`; `OnAxis x e v`; `Cited`: the earlier results 057zj, 056ay,
047f, 056x, 057zh, 091m; `NoOrdinaryExtra`: 066j; `Runs092c`: the runs of 092c; `NoExtra N T a b`:
the outcome of a run with an absent third axis.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra)
namespace NineOffAny
open NineOff

/-- **066k** at thirty rays: twelve bases, no right angle outside the bases between two rays in two
bases.  (Hypothesis; through 29 rays 092c is used.) -/
def TwelveThirty : Prop := ∀ {V : Type} [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V = 30 →
  numB x = 12 → ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u = 1 ∨ mul (orthGraph x) v = 1

/-- **All earlier results that 092f uses.** -/
structure Before : Prop where
  cited : Cited
  ordinary : NoOrdinaryExtra
  runs : Runs092c
  twelve : TwelveThirty

/-- **The run 32030** of 092f: thirty rays, thirteen bases, multiplicities 3 and 2 at an extra pair,
exactly eight bases off it. -/
def Run32030 : Prop := NoExtra 30 13 3 2

/-- **092f**, for pairs: any family of at most thirty rays without a colouring; `u`, `v` at a right angle
and their common normal is not in the family (they have no common base). -/
def PairBound : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u + mul (orthGraph x) v + 9 ≤ numB x

/-- **092f, second wording**: a frame with at least one absent axis. -/
def FrameBound : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
  ∀ e : Fin 3 → E, Orthonormal ℝ e → (∃ i, ¬∃ v, ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0) → 9 ≤ (avoid x e).card

end NineOffAny
