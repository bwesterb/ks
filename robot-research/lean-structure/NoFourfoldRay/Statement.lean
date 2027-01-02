import NineFromFourteen.Main
import InteriorBases.Main
import LooseFull.Family
import SmallCuts.Main

/-!
# No fourfold ray at fourteen bases on twenty-nine rays (math-model 092h): statements

From other libraries: `RayCritical x`: no colouring, but one as soon as any ray is deleted; `bases G`: ALL bases, `numB x` their number; `mul G v`: the number of bases through `v`; `Extra G u v`: a right angle in no
base; `extraDeg`, `sharedMates`: the number of extra neighbours, and of mates in two or more bases; from M612 (092g) `touch x v`: the `k(v)` bases that miss `v` and contain a neighbour of it; `inner x F`: the bases with all
rays nonorthogonal to the three of `F`; `sides x F v`: the bases disjoint from `F` with a neighbour of `v`. -/

open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open InteriorBases (touch inner sides)

namespace NoFourfoldRay

/-- **030i**, the consequence that is used: if at most eleven bases miss `v`, its degree is at most `N - 21`. -/
def Theorem030i : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → ∀ v, numB x ≤ mul (orthGraph x) v + 11 → (orthGraph x).degree v + 21 ≤ Fintype.card V

/-- **The input of the runs** (sections 1 and 2): `X` is the only fourfold ray, `F = {X, Y, Z}` a base with multiplicities 4, 2, 1 and exactly `g` bases of interiors, the least number at such a base. -/
structure Input {V : Type} [Fintype V] (x : V → E) (X Y Z : V) (g : ℕ) : Prop where
  crit : RayCritical x
  order : Fintype.card V = 29
  fourteen : numB x = 14
  base : {X, Y, Z} ∈ bases (orthGraph x)
  mults : mul (orthGraph x) X = 4 ∧ mul (orthGraph x) Y = 2 ∧ mul (orthGraph x) Z = 1
  interiors : (inner x {X, Y, Z}).card = g
  /-- section 1: the facts at `X` -/
  only : ∀ v, v ≠ X → mul (orthGraph x) v ≤ 3
  atX : (orthGraph x).degree X = 8 ∧ extraDeg (orthGraph x) X = 0 ∧ 3 ≤ sharedMates (orthGraph x) X
  sideCounts : 2 ≤ (sides x {X, Y, Z} X).card ∧ 1 ≤ (sides x {X, Y, Z} Y).card ∧ 1 ≤ (sides x {X, Y, Z} Z).card
  seven : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v ≤ 7
  /-- rule 2 -/
  noMate : ∀ v, 2 ≤ mul (orthGraph x) v → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v
  /-- rule 3 -/
  extraPairs : ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u + mul (orthGraph x) v ≤ 5
  degrees : ∀ v, 3 ≤ mul (orthGraph x) v → (orthGraph x).degree v ≤ 8
  /-- rule 4 -/
  least : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v = 7 → ∑ v ∈ t, (touch x v).card ≤ if X ∈ t then 17 - g else 14

/-- **A row of the table**: no case remains.  (That the words and records cover all such families is part of the hypothesis.) -/
def Row (g : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y Z : V), ¬Input x X Y Z g

/-- The three rows. -/
structure Runs : Prop where
  three : Row 3
  four : Row 4
  five : Row 5

/-- **The theorem of 092h.** -/
def Theorem092h : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → numB x = 14 → ∀ v, mul (orthGraph x) v ≤ 3

/-- **The consequences**: a base with multiplicity sum seven is 331 or 322; perpendicular threefold rays share a base; with `h` threefold rays there are `13 - 2h` ordinary and `16 + h` private ones, so `h ≤ 6`. -/
def Consequences : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → numB x = 14 →
  (∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v ≤ 7 ∧ (∑ v ∈ t, mul (orthGraph x) v = 7 →
    ∃ u v w, t = {u, v, w} ∧ mul (orthGraph x) u = 3 ∧ (mul (orthGraph x) v = 3 ∧ mul (orthGraph x) w = 1 ∨ mul (orthGraph x) v = 2 ∧ mul (orthGraph x) w = 2))) ∧
  (∀ u v, mul (orthGraph x) u = 3 → mul (orthGraph x) v = 3 → (orthGraph x).Adj u v → Together (orthGraph x) u v) ∧
  (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card + 2 * (Finset.univ.filter fun v => mul (orthGraph x) v = 3).card = 13 ∧
  (Finset.univ.filter fun v => mul (orthGraph x) v = 1).card = 16 + (Finset.univ.filter fun v => mul (orthGraph x) v = 3).card

end NoFourfoldRay
