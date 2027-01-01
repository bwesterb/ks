import LooseFull.Statement
import ExtraPairThirty.Statement

/-! # Internal paths and cycles have no extra right angle (math-model 094d): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bg G`: the graph of the bases, joined if they share a
ray; `Extra G u v`: a right angle in no base; `off x F`: the bases without a ray of `F`; `side x F a`: those among them with a ray at a right angle to `a`;
`ExtraPairThirty.sideAt x u v p`: the bases without `u`, `v` that have a ray at a right angle to the direction `p`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat)
open EightOffFrame (off side)
open ExtraPairThirty (sideAt)

namespace InternalRays

variable {V : Type} [Fintype V] (x : V → E)

/-- No base has all its rays in two bases. -/
def NoFull : Prop := ∀ t ∈ bases (orthGraph x), ¬Full (orthGraph x) t

/-- **Internal**: in two bases, and both have degree two in the graph of bases. -/
def Internal (v : V) : Prop := mul (orthGraph x) v = 2 ∧ ∀ t : Bas (orthGraph x), v ∈ t.1 → (bg (orthGraph x)).degree t = 2

/-- **Section 1 of the text**: an extra pair `u`, `v` of internal rays; the nine bases without `u` and `v`, of which `s₁`, `s₂`, `s₃` have a ray in the plane of `u`, of `v` and of
their common perpendicular `p`, which is no ray; no base is counted twice here; at most two loose bases. -/
structure Sides (u v : V) (s₁ s₂ s₃ : ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  no_full : NoFull x
  loose : ((bases (orthGraph x)).filter fun t => LooseFull.Loose (orthGraph x) t).card ≤ 2
  extra : Extra (orthGraph x) u v
  internal : Internal x u ∧ Internal x v
  nine : (off x {u, v}).card = 9
  first : (side x {u, v} u).card = s₁
  second : (side x {u, v} v).card = s₂
  third : ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧ (sideAt x u v p).card = s₃ ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p)

/-- **The outcome of the search for the side counts `s₁ s₂ s₃`**: there is no such family. -/
def Run (s₁ s₂ s₃ : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), ¬Sides x u v s₁ s₂ s₃

/-- **The three rows of the table.**  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  r220 : Run 2 2 0
  r221 : Run 2 2 1
  r230 : Run 2 3 0

/-- **The theorem of 094d.** -/
def InternalApart : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → ∀ u v, Internal x u → Internal x v → (orthGraph x).Adj u v →
  ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t

/-- **"In particular"**: internal rays of which no two are in a common base are independent. -/
def MatchingFree : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → ∀ M : Finset V, (∀ v ∈ M, Internal x v) →
  (∀ t ∈ bases (orthGraph x), ∀ u ∈ M, ∀ v ∈ M, u ∈ t → v ∈ t → u = v) → ∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v

end InternalRays
