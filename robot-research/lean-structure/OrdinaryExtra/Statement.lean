import SlidingBasis.Statement
import ExtraPairThirty.Statement

/-! # Which shared rays can have an extra pair? (math-model 094f): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bg G`: the graph of the bases, joined if they share a
ray; `Full G t`: every ray of `t` is in two bases; `Extra G u v`: a right angle in no base; `sharedMates G v`: the number `z(v)` of mates of `v` (rays in a common base) that are in two
bases; `off x F`: the bases without a ray of `F`; `side x F a`: those among them with a ray at a right angle to `a`; `sideAt x u v p`: the bases without `u`, `v` that have a ray at a
right angle to the direction `p`.  A ray is ordinary if it is in two bases. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat)
open EightOffFrame (off side)
open ExtraPairThirty (sideAt)

namespace OrdinaryExtra

variable {V : Type} [Fintype V] (x : V → E)

/-- The ordinary mates of `u` in the base `B`. -/
noncomputable def matesIn (B : Finset V) (u : V) : Finset V := B.filter fun p => p ≠ u ∧ mul (orthGraph x) p = 2

/-- The two bases at `u` have `a` and `b` ordinary mates of `u`. -/
def Pairs (u : V) (a b : ℕ) : Prop := ∃ A ∈ bases (orthGraph x), ∃ B ∈ bases (orthGraph x), A ≠ B ∧ u ∈ A ∧ u ∈ B ∧ (matesIn x A u).card = a ∧ (matesIn x B u).card = b

/-- **The codes of the text**: 0: 00, 1: 01, 2: 11, 3: 02, 4: 12. -/
def HasCode (u : V) : ℕ → Prop
  | 0 => Pairs x u 0 0
  | 1 => Pairs x u 0 1
  | 2 => Pairs x u 1 1
  | 3 => Pairs x u 0 2
  | 4 => Pairs x u 1 2
  | _ => False

/-- **Section 1**: an extra pair of ordinary rays and what is known about the nine bases off the frame: `z ≤ s ≤ 3` at both rays, at most five sides in the three planes, no base counted
twice, the third axis `p` is no ray; and what the programs keep: at most two loose bases, every full base has two pendant neighbours and no full one. -/
structure Setup (u v : V) : Prop where
  crit : RayCritical x
  flat : Flat x
  loose : ((bases (orthGraph x)).filter fun t => LooseFull.Loose (orthGraph x) t).card ≤ 2
  pendants : ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 → 2 ≤ (Finset.univ.filter fun B => (bg (orthGraph x)).Adj P B ∧ (bg (orthGraph x)).degree B = 1).card
  apart : ∀ P Q : Bas (orthGraph x), Full (orthGraph x) P.1 → Full (orthGraph x) Q.1 → ¬(bg (orthGraph x)).Adj P Q
  extra : Extra (orthGraph x) u v
  twice : mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2
  nine : (off x {u, v}).card = 9
  first : sharedMates (orthGraph x) u ≤ (side x {u, v} u).card ∧ (side x {u, v} u).card ≤ 3
  second : sharedMates (orthGraph x) v ≤ (side x {u, v} v).card ∧ (side x {u, v} v).card ≤ 3
  third : ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧
    (side x {u, v} u).card + (side x {u, v} v).card + (sideAt x u v p).card ≤ 5 ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p)

/-- **The run for the code pair `k`, `l`**: nothing is left. -/
def Run (k l : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), Setup x u v → HasCode x u k → HasCode x v l → False

/-- **The seven rows of the table.**  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  r34 : Run 3 4
  r24 : Run 2 4
  r33 : Run 3 3
  r23 : Run 2 3
  r14 : Run 1 4
  r22 : Run 2 2
  r04 : Run 0 4

/-- **The theorem of 094f.** -/
def FewMates : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v →
  (¬∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t) →
  sharedMates (orthGraph x) u ≤ 2 ∧ sharedMates (orthGraph x) v ≤ 2 ∧ sharedMates (orthGraph x) u + sharedMates (orthGraph x) v ≤ 3

/-- **"In particular"**: ordinary rays with `z ≥ 2`, no two in a common base, are independent. -/
def MatchingFree : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ M : Finset V, (∀ v ∈ M, mul (orthGraph x) v = 2 ∧ 2 ≤ sharedMates (orthGraph x) v) →
  (∀ t ∈ bases (orthGraph x), ∀ u ∈ M, ∀ v ∈ M, u ∈ t → v ∈ t → u = v) → ∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v

/-- **The last sentence**: an ordinary ray with `z ≥ 3` has only extra neighbours that are in one base. -/
def PrivateOnly : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ u, mul (orthGraph x) u = 2 → 3 ≤ sharedMates (orthGraph x) u → ∀ v, Extra (orthGraph x) u v →
  mul (orthGraph x) v = 1

end OrdinaryExtra
