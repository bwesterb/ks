import FourSignPaths.Main
import FifteenForests.Main
import SlidingBasis.Statement

/-!
# The field of any selection missing one base, through thirty rays (math-model 107r): statements

`Loss x S F`, `IsPaths`, `numPaths`, `sideGraph`, `Interior`: see `MissingSignPaths.Statement`.  `cosField x` is `K`, `partField x S` is `L`; `tri p q r` is the signed triangle product of the
unit vectors. -/

open TriangleRules OneFailure
open MissingSignPaths
open scoped Classical InnerProductSpace
open TwoThreefold (bases mul)
open CommonMate (Extra)

namespace FieldThroughThirty

/-- What the theorem says about one selection. -/
def Conclusion {V : Type} (x : V → E) (S : Set V) : Prop :=
  (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, SignField.tri (x i) (x j) (x k) ∈ LinearRelations.partField x S) ∧ (SevenPairs.reached x S = Set.univ → CosineField.cosField x = LinearRelations.partField x S)

/-- **The theorem of 107r.** -/
def Theorem107r : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 → ∀ (S : Set V) (F : Fin 3 → V), IsOneFailure (orthGraph x) S F → Conclusion x S

/-! ### Cited results -/

/-- **107n**: a member of `S` with three nonzero coordinates gives `K = L`, through 31 rays. -/
def OneInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 → ∀ (S : Set V) (F : Fin 3 → V), IsOneFailure (orthGraph x) S F →
  SevenPairs.reached x S = Set.univ → (∃ s ∈ S, Interior x F s) → CosineField.cosField x = LinearRelations.partField x S

/-- **097b**: six independent rays that meet all bases except `F` have an interior member, through 30 rays. -/
def SixInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ S F, SlidingBasis.Choice (orthGraph x) S F → ∃ s ∈ S, ∀ a ∈ F, ¬(orthGraph x).Adj a s

/-- **056x**: at least twelve bases through 30 rays. -/
def TwelveBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → 12 ≤ (bases (orthGraph x)).card

/-- **The bounds on multiplicities and degrees that the search uses** (section 2); `T` bases, `N` rays. -/
structure Bounds {V : Type} [Fintype V] (x : V → E) : Prop where
  /-- 056ay -/
  ten : ∀ v, mul (orthGraph x) v + 10 ≤ (bases (orthGraph x)).card
  /-- 092f -/
  extra : ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u + mul (orthGraph x) v + 9 ≤ (bases (orthGraph x)).card
  /-- 092b -/
  pair : ∀ t ∈ bases (orthGraph x), ∀ u ∈ t, ∀ v ∈ t, u ≠ v → mul (orthGraph x) u + mul (orthGraph x) v + 8 ≤ (bases (orthGraph x)).card
  /-- 057zj -/
  base : ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v + 6 ≤ (bases (orthGraph x)).card
  /-- 092e -/
  base14 : 14 ≤ (bases (orthGraph x)).card → ∀ t ∈ bases (orthGraph x), ∑ v ∈ t, mul (orthGraph x) v + 7 ≤ (bases (orthGraph x)).card
  /-- 057zh: at every ray `v` at least six bases have no member equal or perpendicular to `v` -/
  plane : ∀ v, 6 ≤ ((bases (orthGraph x)).filter fun t => ∀ u ∈ t, u ≠ v ∧ ¬(orthGraph x).Adj v u).card
  /-- 030e -/
  degree : ∀ v, (orthGraph x).degree v + 20 ≤ Fintype.card V
  /-- 091m -/
  degree10 : ∀ v, mul (orthGraph x) v + 10 = (bases (orthGraph x)).card → (orthGraph x).degree v + 21 ≤ Fintype.card V

/-- The cited results.  `gen` is 064g, `least` is 048f, `fifteen` is 047f, `forests` is the classification of 095e. -/
structure Cited : Prop where
  gen : SignField.ThroughThirtyOne
  interior : OneInterior
  six : SixInterior
  least : SlidingBasis.AtLeast26
  twelve : TwelveBases
  fifteen : TwoHighStars.Interiors 15
  forests : FifteenForests.Classification
  bounds : ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 30 → Bounds x

/-! ### The run -/

/-- **What the input lists of the run describe**: `T` bases, the facts of section 1 and of 107p. -/
structure Input {V : Type} [Fintype V] (T : ℕ) (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop where
  loss : Loss x S F
  order : 26 ≤ Fintype.card V ∧ Fintype.card V ≤ 30
  number : (bases (orthGraph x)).card = T
  seven : 7 ≤ S.ncard
  interiors : 16 ≤ Fintype.card {v // Interior x F v}
  /-- paths with labels in turn from two planes -/
  paths : IsPaths x S F
  /-- `m = N - 2 - s - T ≥ 3` -/
  count : numPaths x S F + (2 + S.ncard + T) = Fintype.card V
  three : 3 ≤ numPaths x S F
  /-- at three paths two axes are in other bases -/
  two : 4 ≤ numPaths x S F ∨ ∃ i j, i ≠ j ∧ 2 ≤ mul (orthGraph x) (F i) ∧ 2 ≤ mul (orthGraph x) (F j)
  bounds : Bounds x

/-- **A row of the table**: no input with `T` bases survives.  (That the records cover all such systems, by the rules of sections 2 and 3, is part of the hypothesis.) -/
def Row (T : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), ¬Input T x S F

/-- The seven rows. -/
def Run : Prop := ∀ T, 12 ≤ T → T ≤ 18 → Row T

end FieldThroughThirty
