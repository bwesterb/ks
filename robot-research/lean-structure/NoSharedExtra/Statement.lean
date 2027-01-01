import OrdinaryExtra.Statement
import InternalRays.Statement
import FiveIndependent.Main
import ForcedOne.Statement

/-! # No extra pairs between shared rays (math-model 094g): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases
through `v`; `bg G`: the graph of the bases, joined if they share a ray; `NoFull x`: no base has all its rays in two bases; `Extra G u v`: a right angle in no base; `extraDeg G v`: the
number of extra neighbours; `sharedMates G v`: the number `z(v)` of mates of `v` (rays in a common base) that are in two bases; `kk G v`: the number `k(v)` of bases without `v` that
contain a neighbour of `v`; `off x F`: the bases without a ray of `F`; `side x F a`: those among them with a ray at a right angle to `a`; `sideAt x u v p`: the bases without `u`, `v`
that have a ray at a right angle to the direction `p`.  A ray is ordinary if it is in two bases. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat kk)
open EightOffFrame (off side)
open ExtraPairThirty (sideAt)
open InternalRays (NoFull)

namespace NoSharedExtra

variable {V : Type} [Fintype V] (x : V → E)

/-- **Section 1**: `u`, `v` is an extra pair of ordinary rays with `z(u) = a ≤ b = z(v)`; the nine bases off the frame, of which `s₁` and `s₂`, both from 1 to 3, have a ray in the plane of
`u` and of `v`; at most five sides in the three planes, no base counted twice, the third axis `p` is no ray; and the choice: no extra pair of ordinary rays has a larger type, and for the
same type `k(p) + k(q)` is at most `4 + s₁ + s₂`. -/
structure Ranked (u v : V) (a b : ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  no_full : NoFull x
  loose : ((bases (orthGraph x)).filter fun t => LooseFull.Loose (orthGraph x) t).card ≤ 2
  extra : Extra (orthGraph x) u v
  twice : mul (orthGraph x) u = 2 ∧ mul (orthGraph x) v = 2
  type : sharedMates (orthGraph x) u = a ∧ sharedMates (orthGraph x) v = b
  nine : (off x {u, v}).card = 9
  first : 1 ≤ (side x {u, v} u).card ∧ a ≤ (side x {u, v} u).card ∧ (side x {u, v} u).card ≤ 3
  second : 1 ≤ (side x {u, v} v).card ∧ b ≤ (side x {u, v} v).card ∧ (side x {u, v} v).card ≤ 3
  third : ∃ p : E, p ≠ 0 ∧ ⟪p, x u⟫_ℝ = 0 ∧ ⟪p, x v⟫_ℝ = 0 ∧ (∀ z, ∀ r : ℝ, x z ≠ r • p) ∧
    (side x {u, v} u).card + (side x {u, v} v).card + (sideAt x u v p).card ≤ 5 ∧
    Disjoint (side x {u, v} u) (side x {u, v} v) ∧ Disjoint (side x {u, v} u) (sideAt x u v p) ∧ Disjoint (side x {u, v} v) (sideAt x u v p)
  /-- the pair has the greatest type and, for this type, the greatest sum -/
  best : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → sharedMates (orthGraph x) p ≤ sharedMates (orthGraph x) q →
    sharedMates (orthGraph x) p < a ∨ sharedMates (orthGraph x) p = a ∧ (sharedMates (orthGraph x) q < b ∨ sharedMates (orthGraph x) q = b ∧
      kk (orthGraph x) p + kk (orthGraph x) q ≤ 4 + (side x {u, v} u).card + (side x {u, v} v).card)
  /-- "the ordinary bound 9" -/
  bound : ∀ p q, Extra (orthGraph x) p q → mul (orthGraph x) p = 2 → mul (orthGraph x) q = 2 → kk (orthGraph x) p + kk (orthGraph x) q ≤ 9

/-- **The two further tests on the last four rows**: an ordinary ray without ordinary mates has at least two extra neighbours; among six ordinary rays, no two in a common base, there is an
extra pair (097h). -/
structure Tests : Prop where
  two : ∀ v, mul (orthGraph x) v = 2 → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v
  clash : ∀ M : Finset V, M.card = 6 → (∀ v ∈ M, mul (orthGraph x) v = 2) → (∀ t ∈ bases (orthGraph x), ∀ u ∈ M, ∀ v ∈ M, u ∈ t → v ∈ t → u = v) →
    ∃ u ∈ M, ∃ v ∈ M, Extra (orthGraph x) u v

/-- **The row for the type `a b`**, with the two further tests: nothing is left. -/
def Row (a b : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), Ranked x u v a b → Tests x → False

/-- **The five rows of the table.**  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  /-- the first row was checked without the two further tests -/
  r12 : ∀ {V : Type} [Fintype V] (x : V → E) (u v : V), ¬Ranked x u v 1 2
  r11 : Row 1 1
  r02 : Row 0 2
  r01 : Row 0 1
  r00 : Row 0 0

/-- **The theorem of 094g**: two rays in two bases each are at a right angle exactly if they are in a common base. -/
def NoExtra : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 →
  ((orthGraph x).Adj u v ↔ u ≠ v ∧ ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t)

/-- `M` is a set of rays in two bases each, no two in a common base: a matching in the graph of the bases. -/
def IsMatching (M : Finset V) : Prop := (∀ v ∈ M, mul (orthGraph x) v = 2) ∧ ∀ t ∈ bases (orthGraph x), ∀ u ∈ M, ∀ v ∈ M, u ∈ t → v ∈ t → u = v

/-- **Section 3**: every matching gives independent rays. -/
def MatchingFree : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x → ∀ M : Finset V, IsMatching x M → ∀ u ∈ M, ∀ v ∈ M, ¬(orthGraph x).Adj u v

/-- **Section 3**: the graph of the bases has exactly three components of odd order, and its matching number is five. -/
def ThreeOdd : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → NoFull x →
  Nat.card {c : (bg (orthGraph x)).ConnectedComponent // Nat.card c.supp % 2 = 1} = 3 ∧ (∀ M : Finset V, IsMatching x M → M.card ≤ 5) ∧ ∃ M : Finset V, IsMatching x M ∧ M.card = 5

end NoSharedExtra
