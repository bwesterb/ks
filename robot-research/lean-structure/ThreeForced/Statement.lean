import PentagonCut.StatementPair
import TypeCosts.Statement
import EndPrices.Statement

/-!
# Three rays of degree three in a private base (055d, 055f): statements

Definitions and statements (as `Prop`s) only.  Source: math-model 055d (`pentagon-types/055d-three-forced-winners.md`) and 055f
(`055f-cubic-through-thirty-one.md`), by another model.  Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles between the rays; `EndPrices.bases G`: the triangles of `G`, so `bases (orthGraph x)` are ALL bases of the system;
`EndPrices.numBases G v`: the number of bases through `v`; `G.degree v`: the number of rays at a right angle to `v`.

The two hypotheses of the main theorems, each a `Prop` of an earlier library:
* `TypeCosts.ForcedOneNeeds 23` (037b): on fewer than 23 rays every ray is 0 in some colouring of all bases;
* `PentagonCut.ForcedPair N` (055c for `N = 26`, 057d for `N = 27`, 057e for `N = 28`): at most `N` rays, exactly ten bases in all, a colouring exists:
  two different rays that are 1 in every colouring have `|cos| > 1/3`.
-/

open Classical TriangleRules

namespace ThreeForced

open EndPrices

/-- **The theorem of 055d (`N = 30`) and 055f (`N = 31`).**  A Kochen-Specker system of at most `N` rays with exactly eleven bases (all bases and all right
angles count; rays in no base are allowed): a base whose three rays lie in no other base contains a ray with at least four neighbours. -/
def NoCubicBase (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ N → (bases (orthGraph x)).card = 11 →
    ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, numBases (orthGraph x) v = 1) → ∃ v ∈ t, 4 ≤ (orthGraph x).degree v

end ThreeForced
