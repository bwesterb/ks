import HigherCounts.Prices
import OrdinaryInteriors.Statement

/-!
# Higher contact counts on seven twelve-base patterns (math-model 066h): definitions

Only definitions.  `Prices.lean`: 1. the local prices; 2. the rows of the tables that the lines need, with the five prices that are cited.  This file: 3. the earlier results that are cited; 4. the theorem.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  For a
graph `G`: `EndPrices.bases G`: ALL triangles; `IsShared G v`: `v` lies in two bases (a *centre*; the other rays are *private*); `Partner G v u`: joined, in no common base (an
*extra pair*); `zz`, `mm`, `qq`: the numbers of centre mates, of extra neighbours, of extra neighbours that are centres; `kk` their sum; `ThreeLoose.numExtra G`: the number
`E` of extra pairs.  `OrdinaryInteriors.line i`: line `i` of `flat12.txt`; `Arranged x 29 L`: the bases of `x` are exactly those of `L`, renamed.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace HigherCounts

/-! ### 3. The earlier results that are cited -/

/-- **056bq**: on at most 24 different rays with exactly ten bases, any ray can be given zero. -/
def TenForcing : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x → Fintype.card V ≤ 24 → (EndPrices.bases (orthGraph x)).card = 10 → ∀ u : V,
    ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj v w) ∧ (∀ t ∈ EndPrices.bases (orthGraph x), ∃ v ∈ t, v ∈ c) ∧ u ∉ c

/-- **066d**, 29 rays: a base `B` of three centres that is redundant (the other eleven bases cannot be coloured either) costs at least 28 extra pairs, and at least 33 if no
other base contains two rays that are in two of the remaining bases (the row "No edges" of its table). -/
def RedundantBase : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Fintype.card V = 29 → Flat12 x → ∀ B ∈ EndPrices.bases (orthGraph x),
    (∀ v ∈ B, EndPrices.IsShared (orthGraph x) v) → GraphUncolourable (orthGraph x) ((EndPrices.bases (orthGraph x)).erase B) →
    28 ≤ ThreeLoose.numExtra (orthGraph x) ∧
    ((∀ t ∈ (EndPrices.bases (orthGraph x)).erase B, ∀ u ∈ t, ∀ w ∈ t, SharedWinner.Shared ((EndPrices.bases (orthGraph x)).erase B) u →
      SharedWinner.Shared ((EndPrices.bases (orthGraph x)).erase B) w → u = w) → 33 ≤ ThreeLoose.numExtra (orthGraph x))

/-- **066g**: if two centres form an extra pair and each has a centre mate, each has exactly one centre mate and no other extra neighbour. -/
def HighPair : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Fintype.card V = 29 → Flat12 x → ∀ v u, EndPrices.IsShared (orthGraph x) v → EndPrices.IsShared (orthGraph x) u →
    Partner (orthGraph x) v u → 1 ≤ EndPrices.zz (orthGraph x) v → 1 ≤ EndPrices.zz (orthGraph x) u →
    (EndPrices.zz (orthGraph x) v = 1 ∧ EndPrices.mm (orthGraph x) v = 1) ∧ EndPrices.zz (orthGraph x) u = 1 ∧ EndPrices.mm (orthGraph x) u = 1

/-- **The earlier results**: computer-assisted theorems of other texts; none is proved here. -/
structure Cited : Prop where
  /-- 056x: at least twelve bases through thirty rays -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 057zh for rays: `r(v) + k(v) ≤ T - 6` -/
  load : SixUntouched.LoadBound
  /-- 056bq -/
  forcing : TenForcing
  /-- 066d -/
  redundant : RedundantBase
  /-- 066g -/
  highPair : HighPair
  /-- 056av, second part -/
  three : OrdinaryInteriors.Three

/-! ### 4. The theorem -/

/-- **At least `n` extra pairs**, hence at least `n + 36` right angles, for the line `i`. -/
def AtLeast (i n : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → OrdinaryInteriors.Arranged x 29 (OrdinaryInteriors.line i) →
    n ≤ ThreeLoose.numExtra (orthGraph x) ∧ n + 36 ≤ (orthGraph x).edgeFinset.card

/-- **The theorem of 066h.** -/
def SevenPatterns : Prop :=
  (∀ i ∈ [33, 41, 44, 51], AtLeast i 28) ∧ ∀ i ∈ [45, 52, 53], AtLeast i 29

end HigherCounts
