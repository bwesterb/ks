import NoFourfoldRay.Main

/-!
# At multiplicity sum seven at least four bases are interior (math-model 092i): statements

`RayCritical x`: no colouring, but one as soon as any ray is deleted; `bases G`: ALL bases, `numB x` their number; `mul G v` (the `r(v)` of the text): the number of bases through `v`; `Extra G u v`: a right angle in no base; `extraDeg`,
`sharedMates`: the number of extra neighbours, and of mates in two or more bases; `touch x v`: the `k(v)` bases that miss `v` and contain a neighbour of it; `inner x F`: the bases with all rays nonorthogonal to the three of `F`;
`sides x F v`: the bases disjoint from `F` with a neighbour of `v` (M612, M637). -/

open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open NineOff (numB)
open InteriorBases (touch inner sides)

namespace FourInteriors

/-- **The input of the runs**: a base `F = {X, Y, Z}` of multiplicity sum seven with exactly three bases of interiors, in a critical system with fourteen bases on 29 rays, and the rules of the search. -/
structure Input {V : Type} [Fintype V] (x : V → E) (X Y Z : V) : Prop where
  crit : RayCritical x
  order : Fintype.card V = 29
  fourteen : numB x = 14
  ne : X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z
  base : {X, Y, Z} ∈ bases (orthGraph x)
  interiors : (inner x {X, Y, Z}).card = 3
  /-- six side bases, at most three in each plane -/
  sideCounts : ((sides x {X, Y, Z} X).card ≤ 3 ∧ (sides x {X, Y, Z} Y).card ≤ 3 ∧ (sides x {X, Y, Z} Z).card ≤ 3) ∧ (sides x {X, Y, Z} X).card + (sides x {X, Y, Z} Y).card + (sides x {X, Y, Z} Z).card = 6
  /-- no fourfold ray (092h) -/
  only : ∀ v, mul (orthGraph x) v ≤ 3
  seven : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v ≤ 7
  /-- the rules of 092h, section 2 -/
  noMate : ∀ v, 2 ≤ mul (orthGraph x) v → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v
  extraPairs : ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u + mul (orthGraph x) v ≤ 5
  degrees : ∀ v, 3 ≤ mul (orthGraph x) v → (orthGraph x).degree v ≤ 8
  /-- the ranking: the bound of 092g at every base of sum seven -/
  rank : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v = 7 → ∑ v ∈ t, (touch x v).card ≤ 14

/-- **The two rows of the table** that are needed: no case remains for the types 331 and 322.  (That the words and records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  r331 : ∀ (V : Type) [Fintype V] (x : V → E) (X Y Z : V), Input x X Y Z → ¬(mul (orthGraph x) X = 3 ∧ mul (orthGraph x) Y = 3 ∧ mul (orthGraph x) Z = 1)
  r322 : ∀ (V : Type) [Fintype V] (x : V → E) (X Y Z : V), Input x X Y Z → ¬(mul (orthGraph x) X = 3 ∧ mul (orthGraph x) Y = 2 ∧ mul (orthGraph x) Z = 2)

/-- **The theorem of 092i**: at every base `F` of multiplicity sum seven the `k` add up to at most thirteen, and at least four bases are interior to `F`. -/
def Theorem092i : Prop := ∀ (V : Type) [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → numB x = 14 → ∀ F ∈ bases (orthGraph x), ∑ v ∈ F, mul (orthGraph x) v = 7 →
  ∑ v ∈ F, (touch x v).card ≤ 13 ∧ 4 ≤ (inner x F).card

end FourInteriors
