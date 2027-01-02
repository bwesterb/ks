import FewMarksPair.Closure
import FewMarksThirty.Shape
import SixUntouched.Statement

/-!
# Two choices at thirty rays when every base has a neighbour (math-model 107y): statements

`Family`, `Compatible`, `marks`, `looses`, `extras`: see `FewMarksPair.Statement` (107u).  A ray is ordinary if `mul G v = 2`. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open LooseFull (kk Loose Full)
open FewMarksPair

namespace FewMarksThirty

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- **The hypotheses**: thirty rays, thirteen bases, each ray in one or two; every base has one or two ordinary rays; two ordinary rays at a right angle are in a common base. -/
structure Covered : Prop extends Family G where
  thirty : Fintype.card V = 30
  mixed : ∀ t ∈ bases G, ¬Loose G t ∧ ¬Full G t
  noExtra : ∀ u v, mul G u = 2 → mul G v = 2 → G.Adj u v → ∃ t ∈ bases G, u ∈ t ∧ v ∈ t

/-- The duplicated rays that are left: other ordinary rays at a right angle to neither choice. -/
noncomputable def left (u v : V) : ℕ := #{w | mul G w = 2 ∧ w ≠ u ∧ w ≠ v ∧ ¬G.Adj u w ∧ ¬G.Adj v w}

/-- The number of lists of `B` with `v`. -/
noncomputable def times (B : Finset (Finset V)) (v : V) : ℕ := #{t ∈ B | v ∈ t}

/-- **The hypotheses of 090g**: nine bases, all bases on their union; `M` are the marked rays: at most five marks, every available ray in one or two lists, at least four in two, no list with three such. -/
structure NineLists (B : Finset (Finset V)) (M : Set V) : Prop where
  sub : B ⊆ bases G
  nine : #B = 9
  all : ∀ t ∈ bases G, (∀ v ∈ t, ∃ s ∈ B, v ∈ s) → t ∈ B
  five : ∑ t ∈ B, #{v ∈ t | v ∈ M} ≤ 5
  twice : ∀ v, v ∉ M → times B v ≤ 2
  four : 4 ≤ #{v | v ∉ M ∧ times B v = 2}
  noTriple : ∀ t ∈ B, ¬∀ v ∈ t, v ∉ M ∧ times B v = 2

/-- Independent available rays that meet at least eight of the nine bases. -/
def Repair (B : Finset (Finset V)) (M : Set V) : Prop := ∃ I : Set V, (∀ v ∈ I, v ∉ M) ∧ (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) ∧ 8 ≤ #{t ∈ B | ∃ v ∈ t, v ∈ I}

end

/-- **090g.** -/
def Theorem090g : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ B M, NineLists (orthGraph x) B M → Repair (orthGraph x) B M

/-- **The theorem of 107y, the statement about the pair.** -/
def PairAtThirty : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Covered G → ∃ u v, Compatible G u v ∧ marks G u v ≤ 5 ∧ 4 ≤ left G u v

/-- **The theorem of 107y, the consequence**: such a pair is part of an independent set that meets at least twelve of the thirteen bases. -/
def TwelveMet : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → Covered (orthGraph x) → ∃ u v, Compatible (orthGraph x) u v ∧ marks (orthGraph x) u v ≤ 5 ∧
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

/-- **Section 2**: thirty rays, thirteen bases, each ray in one or two, no colouring.  If an ordinary ray has `k ≤ 1`, then some compatible pair has at most five marks. -/
def SmallK : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Family (orthGraph x) → Fintype.card V = 30 → (∃ v, mul (orthGraph x) v = 2 ∧ kk (orthGraph x) v ≤ 1) →
  ∃ u v, Compatible (orthGraph x) u v ∧ marks (orthGraph x) u v ≤ 5

end FewMarksThirty
