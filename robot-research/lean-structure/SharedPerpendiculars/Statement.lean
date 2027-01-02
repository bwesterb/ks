import NoSharedExtra.Statement
import PendantPairs.Statement
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! # All perpendicularities of shared rays come from the thirteen bases (math-model 094h): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases
through `v`; `bg G`: the graph of the bases, joined if they share a ray; `Full G t`: every ray of `t` is in two bases; `NoFull x`: there is no such base; `Extra G u v`: a right angle in no
base; `sharedMates G v`: the number `z(v)`; `kk G v`: the number `k(v)`; `HasCode x v c`: the code of 094f (0: 00, 1: 01, 2: 11, 3: 02); `off`, `side`, `sideAt`, `Tests`, `IsMatching`: as in
094g (`NoSharedExtra`).  A ray is ordinary if it is in two bases. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul)
open CommonMate (Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat kk)
open EightOffFrame (off side)
open ExtraPairThirty (sideAt)
open OrdinaryExtra (HasCode)
open NoSharedExtra (Tests IsMatching)

namespace SharedPerpendiculars

variable {V : Type} [Fintype V] (x : V → E)

/-- **Section 1**: as in 094g, now with a full base: `u`, `v` is an extra pair of ordinary rays with `z(u) = a ≤ b = z(v)`; nine bases off the frame, both first planes with one to three sides,
at most five sides in the three planes; no extra pair of ordinary rays has a larger type, and for the same type `k(p) + k(q)` is at most `4 + s₁ + s₂`; the facts of 094, 094b and 094e. -/
structure Ranked (u v : V) (a b : ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  full : ∃ t ∈ bases (orthGraph x), Full (orthGraph x) t
  loose : ((bases (orthGraph x)).filter fun t => LooseFull.Loose (orthGraph x) t).card ≤ 2
  pendants : ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 → 2 ≤ (Finset.univ.filter fun B => (bg (orthGraph x)).Adj P B ∧ (bg (orthGraph x)).degree B = 1).card
  apart : ∀ A ∈ bases (orthGraph x), ∀ B ∈ bases (orthGraph x), A ≠ B → Full (orthGraph x) A → Full (orthGraph x) B → Disjoint A B
  extra : Extra (orthGraph x) u v
  twice : mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2
  type : sharedMates (orthGraph x) u = a ∧ sharedMates (orthGraph x) v = b
  nine : (off x {u, v}).card = 9
  first : 1 ≤ (side x {u, v} u).card ∧ a ≤ (side x {u, v} u).card ∧ (side x {u, v} u).card ≤ 3
  second : 1 ≤ (side x {u, v} v).card ∧ b ≤ (side x {u, v} v).card ∧ (side x {u, v} v).card ≤ 3
  third : ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧
    (side x {u, v} u).card + (side x {u, v} v).card + (sideAt x u v p).card ≤ 5 ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p)
  /-- first the smaller `z`, then the larger, then the sum of the `k` -/
  best : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → sharedMates (orthGraph x) p ≤ sharedMates (orthGraph x) q →
    sharedMates (orthGraph x) p < a ∨ sharedMates (orthGraph x) p = a ∧ (sharedMates (orthGraph x) q < b ∨ sharedMates (orthGraph x) q = b ∧
      kk (orthGraph x) p + kk (orthGraph x) q ≤ 4 + (side x {u, v} u).card + (side x {u, v} v).card)
  bound : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → kk (orthGraph x) p + kk (orthGraph x) q ≤ 9

/-- **A row for the codes `k`, `l` and the type `a b`**, with the two further tests of 094g: nothing is left. -/
def Row (k l a b : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), Ranked x u v a b → HasCode x u k → HasCode x v l → Tests x → False

/-- **A row of the large version**: without the two further tests. -/
def LargeRow (k l a b : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), Ranked x u v a b → HasCode x u k → HasCode x v l → False

/-- **The seven rows of the table.**  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  c13 : LargeRow 1 3 1 2
  c12 : LargeRow 1 2 1 2
  c11 : Row 1 1 1 1
  c03 : Row 0 3 0 2
  c02 : Row 0 2 0 2
  c01 : Row 0 1 0 1
  c00 : Row 0 0 0 0

/-- **The theorem of 094h**: two rays in two bases each are at a right angle exactly if they are in a common base. -/
def NoExtra : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 →
  ((orthGraph x).Adj u v ↔ u ≠ v ∧ ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t)

/-- **"In particular"**: ten ordinary rays, and the graph they induce is the line graph of the graph of the bases. -/
def IsLineGraph : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = 10 ∧
  Nonempty ((orthGraph x).induce {v | mul (orthGraph x) v = 2} ≃g (bg (orthGraph x)).lineGraph)

/-! ### Section 2 -/

section graph
variable {W : Type} [Fintype W] (Γ : SimpleGraph W)

/-- What is left when each vertex of degree three is deleted with its two chosen pendant neighbours. -/
def Left (g g' : W → W) : Set W := {w | ¬∃ v, Γ.degree v = 3 ∧ (v = w ∨ g v = w ∨ g' v = w)}

/-- The number of its components of odd order. -/
noncomputable def odd (g g' : W → W) : ℕ := Nat.card {c : (Γ.induce (Left Γ g g')).ConnectedComponent // Nat.card c.supp % 2 = 1}

end graph

/-- The number of full bases. -/
noncomputable def fulls : ℕ := ((bases (orthGraph x)).filter fun t => LooseFull.Full (orthGraph x) t).card

/-- **`13 - 2 ν = f + o`**, for any two chosen pendant neighbours of the full bases. -/
def Count : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ g g', PendantPairs.Pair (bg (orthGraph x)) g g' →
  (∃ M : Finset V, IsMatching x M ∧ 2 * M.card + (fulls x + odd (bg (orthGraph x)) g g') = 13) ∧ ∀ M : Finset V, IsMatching x M → 2 * M.card + (fulls x + odd (bg (orthGraph x)) g g') ≤ 13

/-- **With 097h**: every matching is a set of independent rays, `ν ≤ 5` and `f + o ≥ 3`. -/
def AtMostFive : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (∀ M : Finset V, IsMatching x M → (∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v) ∧ M.card ≤ 5) ∧
  ∀ g g', PendantPairs.Pair (bg (orthGraph x)) g g' → 3 ≤ fulls x + odd (bg (orthGraph x)) g g'

/-- **The unhit bases** of a greatest matching are pairwise disjoint, and there are `13 - 2 ν` of them. -/
def Unhit : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ M : Finset V, IsMatching x M → (∀ M' : Finset V, IsMatching x M' → M'.card ≤ M.card) →
  ((bases (orthGraph x)).filter fun t => ∀ v ∈ M, v ∉ t).card = 13 - 2 * M.card ∧
  ∀ s ∈ bases (orthGraph x), ∀ t ∈ bases (orthGraph x), (∀ v ∈ M, v ∉ s) → (∀ v ∈ M, v ∉ t) → s ≠ t → Disjoint s t

end SharedPerpendiculars
