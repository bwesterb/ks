import ThreeForced.Statement
import Turns.Statement
import Polygon.Statement

/-!
# A private base at eleven needs five blockers through thirty rays (057m): definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 057m (`type-costs/057m-four-blockers.md`), by another model.
Main theorem: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E`: Euclidean 3-space; `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right angles
between the rays; `EndPrices.bases G`: the triangles of `G`, so `bases (orthGraph x)` are ALL bases of the system; `EndPrices.numBases G v`: the number of
bases through `v`; `Turns.untouched x R`: the number of pairs of members of `R` that are disjoint and have no right angle between them (a *missing contact*);
`Polygon.Frame a b c`: orthonormal vectors; `PatternRule.dir`: the uniform probability measure on directions.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FourBlockers

open EndPrices
open Polygon (Frame)

/-! ### The theorem -/

/-- The right angles that leave `t`: pairs of a ray in `t` and a ray outside `t`. -/
noncomputable def outgoing {V : Type} [Fintype V] (x : V → E) (t : Finset V) : ℕ :=
  ({p | p.1 ∈ t ∧ p.2 ∉ t ∧ (orthGraph x).Adj p.1 p.2} : Finset (V × V)).card

/-- **The theorem of 057m (`N = 30`).**  A Kochen-Specker system of at most `N` rays with exactly eleven bases (all bases and all right angles count; rays in no base
are allowed): from a base whose three rays lie in no other base at least five right angles go outside. -/
def FiveOutgoing (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ N → (bases (orthGraph x)).card = 11 →
    ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, numBases (orthGraph x) v = 1) → 5 ≤ outgoing x t

/-! ### The hypotheses about contacts (057h, 057k)

They are the fields `seven` and `eight` of `ElevenThrough28.ContactLimits`, word for word. -/

/-- **No transverse triple**: no three rays of three pairwise disjoint members of `R` are pairwise at right angles. -/
def NoTransverse {V : Type} (x : V → E) (R : Finset (Finset V)) : Prop :=
  ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, Disjoint s t → Disjoint s r → Disjoint t r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r,
    ¬(⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0)

/-- `k` pairwise disjoint bases among the eleven bases of an uncolourable system, without a transverse triple: at least `u` contacts are missing. -/
def Missing (k u : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = k →
    (∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) → NoTransverse x R → u ≤ Turns.untouched x R

/-! ### The estimates on the sphere -/

/-- The directions at which `u` wins one of the bases `u, (B k).1, (B k).2`: it is nearer to the direction than its two mates. -/
def RayWins (u : E) {r : ℕ} (B : Fin r → E × E) : Set E :=
  {p | ∃ k, ⟪p, (B k).1⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2 ∧ ⟪p, (B k).2⟫_ℝ ^ 2 < ⟪p, u⟫_ℝ ^ 2}

/-- One base, or two. -/
structure Bases12 (u : E) {r : ℕ} (B : Fin r → E × E) : Prop where
  one_two : r = 1 ∨ r = 2
  frame : ∀ k, Frame u (B k).1 (B k).2

/-- **(1) of 057m, two winners at small overlap**: `|cos| ≤ 0.17`.  Both win with probability at most the average of two prices, one per ray (in units of
`10⁻⁷`): `P` for a ray in one base, `C` for a ray in two bases.  In the text `P = 387434`, `C = 528899`. -/
def LowOverlap (P C : ℝ) : Prop :=
  ∀ (u v : E) (r s : ℕ) (B : Fin r → E × E) (D : Fin s → E × E), Bases12 u B → Bases12 v D → |⟪u, v⟫_ℝ| ≤ 17 / 100 →
    10 ^ 7 * PatternRule.dir.real (RayWins u B ∩ RayWins v D) ≤ ((if r = 1 then P else C) + (if s = 1 then P else C)) / 2

end FourBlockers
