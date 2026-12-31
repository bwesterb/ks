import TwoMoreLines.Statement
import Turns.Statement

/-!
# At most 28 rays with at most eleven bases are colourable: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 056p (`base-types/056p-eleven-bases-through-twenty-eight.md`, with `compact.py`),
by another model.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right
angles between the rays; `EndPrices.bases G`: the triangles of `G`, so `bases (orthGraph x)` are ALL bases of the system; `Turns.untouched x R`: the
number of pairs of members of `R` that are disjoint and have no right angle between them (a *missing contact*); `TwoMoreLines.ContactBound k N`:
`k` disjoint bases without an external triangle have at most `N` contacts.

The finite calculation of the source is proved in the kernel (`Chk5`, …, `Chk16`, `Ext0_0`, …); it is no hypothesis here.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices

/-- **No transverse triple**: no three rays of three pairwise disjoint members of `R` are pairwise at right angles. -/
def NoTransverse {V : Type} (x : V → E) (R : Finset (Finset V)) : Prop :=
  ∀ s ∈ R, ∀ t ∈ R, ∀ r ∈ R, Disjoint s t → Disjoint s r → Disjoint t r → ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ r,
    ¬(⟪x a, x b⟫_ℝ = 0 ∧ ⟪x a, x c⟫_ℝ = 0 ∧ ⟪x b, x c⟫_ℝ = 0)

/-- **The four limits**, for the bases `R` chosen among the eleven bases of an uncolourable system.  They are computer-assisted theorems of the
source (057g, 057h, 057i, 057k); in this library they are only ever a hypothesis. -/
structure ContactLimits : Prop where
  /-- 057h: seven pairwise disjoint bases, at least two contacts are missing. -/
  seven : ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = 7 →
    (∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) → NoTransverse x R → 2 ≤ Turns.untouched x R
  /-- 057g: seven bases, at most one pair of which has a common ray: at least one contact is missing. -/
  sevenOne : ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = 7 →
    (∀ s ∈ R, ∀ t ∈ R, ∀ s' ∈ R, ∀ t' ∈ R, s ≠ t → s' ≠ t' → ¬Disjoint s t → ¬Disjoint s' t' → ({s, t} : Finset (Finset V)) = {s', t'}) →
    NoTransverse x R → 1 ≤ Turns.untouched x R
  /-- 057k: eight pairwise disjoint bases have at most 24 contacts, so at least four are missing. -/
  eight : ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = 8 →
    (∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) → NoTransverse x R → 4 ≤ Turns.untouched x R
  /-- 057i: nine disjoint bases without an external triangle have at most 30 contacts (no colouring is involved). -/
  nine : TwoMoreLines.ContactBound 9 30

/-- `c`: the set of the rays with the value 1.  No two of them are at right angles, and each base has one. -/
structure IsColouring {V : Type} [Fintype V] (x : V → E) (c : Set V) : Prop where
  noPair : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0
  hits : ∀ t ∈ bases (orthGraph x), ∃ v ∈ t, v ∈ c

/-- **The theorem of 056p**: at most 28 different rays with at most eleven bases have a colouring; all right angles and all bases count. -/
def Colourable28 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) → Fintype.card V ≤ 28 →
    (bases (orthGraph x)).card ≤ 11 → ∃ c, IsColouring x c

/-- A little more: in an uncolourable system with at most eleven bases at least 29 rays lie in a base, whatever the number of rays. -/
def Covered29 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card ≤ 11 → 29 ≤ ({v | ∃ t ∈ bases (orthGraph x), v ∈ t} : Finset V).card

end ElevenThrough28
