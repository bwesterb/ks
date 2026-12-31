import ThreeForced.Statement
import Polygon.Statement
import PatternRule.Statement

/-!
# Three signed winners (057l): definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 057l (`type-costs/057l-three-signed-winners.md`), by another model.
Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right
angles between the rays; `EndPrices.bases G`: the triangles of `G`, so `bases (orthGraph x)` are ALL bases of the system; `EndPrices.numBases G v`: the
number of bases through `v`; `G.degree v`: the number of rays at a right angle to `v`; `Polygon.Frame a b c`: orthonormal vectors; `PatternRule.dir`: the
uniform probability measure on directions.

Hypotheses of the main theorems, each a `Prop` of an earlier library:
* `TypeCosts.ForcedOneNeeds 23` (037b): on fewer than 23 rays every ray is 0 in some colouring of all bases;
* `PentagonCut.ForcedPair 28` (057e): ten bases, at most 28 rays: two rays that are 1 in every colouring have `|cos| > 1/3`;
* `AlmostAllContacts.EightUnique` (057i, section 2): eight disjoint bases without an external triangle and with 25 contacts have only one pattern of contacts.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace SignedWinners

open EndPrices
open Polygon (Frame)

/-- **The theorem of 057l.**  A Kochen-Specker system with exactly eleven bases, *any number of rays* (all bases and all right angles count; rays in no base are
allowed): a base whose three rays lie in no other base contains a ray with at least four neighbours. -/
def NoCubicBase : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 →
    ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, numBases (orthGraph x) v = 1) → ∃ v ∈ t, 4 ≤ (orthGraph x).degree v

/-- **The same, counted** (the form used in 057m): each of the three rays has a neighbour outside the base, and one has two: at least four right angles leave the
base.  With the two mates of each ray the degrees add up to at least ten. -/
def FourOutgoing : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 →
    ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, numBases (orthGraph x) v = 1) →
      (∀ v ∈ t, 3 ≤ (orthGraph x).degree v) ∧ 10 ≤ ∑ v ∈ t, (orthGraph x).degree v

/-! ### The estimates on the sphere -/

/-- `u, (B k).1, (B k).2` is an orthonormal base for each `k`. -/
def Bases {ι : Type} (u : E) (B : ι → E × E) : Prop := ∀ k, Frame u (B k).1 (B k).2

/-- The directions at which `u` wins one of the bases `u, (B k).1, (B k).2`: its projection is longer than those of its two mates. -/
def Wins {ι : Type} (u : E) (B : ι → E × E) : Set E :=
  {p | ∃ k, ⟪p, (B k).1⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2 ∧ ⟪p, (B k).2⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2}

/-- **(1), (2) of 057l.**  `x ⟂ e`; `x` wins one of its bases, `e` wins its base `e, b, c`, and the two projections have the same sign: probability (in units of
`10⁻⁷`) at most `155524` if `x` has one base, `195234` if it has two (text: 195231). -/
def SignedContact : Prop :=
  ∀ {ι : Type} [Fintype ι] {x e b c : E} {B : ι → E × E}, Frame e b c → ‖x‖ = 1 → Bases x B → ⟪x, e⟫_ℝ = 0 →
    (Fintype.card ι = 1 → 10 ^ 7 * PatternRule.dir.real {p | p ∈ Wins x B ∧ p ∈ Wins e (fun _ : Unit => (b, c)) ∧ 0 < ⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ} ≤ 155524) ∧
    (Fintype.card ι = 2 → 10 ^ 7 * PatternRule.dir.real {p | p ∈ Wins x B ∧ p ∈ Wins e (fun _ : Unit => (b, c)) ∧ 0 < ⟪p, x⟫_ℝ * ⟪p, e⟫_ℝ} ≤ 195234)

/-- **The sign rule of section 2.**  `e` an orthonormal base, `x i ⟂ e i` unit vectors with pairwise `|cos| > 1/3`.  There are fixed signs `σ i` such that at every
direction `p` where all three `x i` have projections at least `1/√3` (so whenever all three win a base) `p·x i` and `p·e i` have the relative sign `σ i`, for all three `i`. -/
def SignRule : Prop :=
  ∀ (e x : Fin 3 → E), Frame (e 0) (e 1) (e 2) → (∀ i, ‖x i‖ = 1) → (∀ i, ⟪x i, e i⟫_ℝ = 0) → (∀ i j, i ≠ j → 1 / 3 < |⟪x i, x j⟫_ℝ|) →
    ∃ σ : Fin 3 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ p : E, p ≠ 0 → (∀ i, ‖p‖ ^ 2 ≤ 3 * ⟪p, x i⟫_ℝ ^ 2) → ∀ i, 0 < σ i * (⟪p, x i⟫_ℝ * ⟪p, e i⟫_ℝ)

/-- **(3) of 057l**, for any number of `x i` in two bases: all three win with probability at most `466572 + 39710 h` (text: `39707 h`), `h` the number of those in
two bases. -/
def ThreeWinners : Prop :=
  ∀ (e x : Fin 3 → E) (ι : Fin 3 → Type) [∀ i, Fintype (ι i)] (B : ∀ i, ι i → E × E), Frame (e 0) (e 1) (e 2) → (∀ i, ‖x i‖ = 1) → (∀ i, ⟪x i, e i⟫_ℝ = 0) →
    (∀ i j, i ≠ j → 1 / 3 < |⟪x i, x j⟫_ℝ|) → (∀ i, Bases (x i) (B i)) → (∀ i, Fintype.card (ι i) = 1 ∨ Fintype.card (ι i) = 2) →
      10 ^ 7 * PatternRule.dir.real {p | ∀ i, p ∈ Wins (x i) (B i)} ≤ 466572 + 39710 * ((Finset.univ.filter fun i => Fintype.card (ι i) = 2).card : ℝ)

end SignedWinners
