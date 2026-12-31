import FifthNeighbour.Statement

/-!
# Six neighbours when the repeated rays occur together: definitions (math-model 051q)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `QuadrantSwitches` (051l) and `FifthNeighbour` (051p): `IsRays x`: finitely many different rays of ℝ³; `CannotBeZero x v`: no choice
of 1s without two rays at a right angle leaves `v` at 0 and meets all bases; `untouched x (allBases x) (x v)`: the bases without `v` and
without neighbour of `v`; `usedRays`: the different rays in them; `mult`: in how many of them a ray occurs; `neighbours x v`: the rays at
a right angle to `v`; `Horizontal`, `Active`: at a right angle to the pole `p`, or neither that nor on the pole; `slope p a b y`: the
planar vector of an active ray `y`; two active rays are perpendicular iff their slopes have dot product `-1`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

namespace SixNeighbours

variable {V : Type}

/-- **The repeated rays occur together**: two different rays, each in two of the untouched bases, lie in one of these bases. -/
def RepeatedTogether [Fintype V] (x : V → E) (v : V) : Prop :=
  ∃ u w, u ≠ w ∧ mult x (allBases x) (x v) u = 2 ∧ mult x (allBases x) (x v) w = 2 ∧ ∃ t ∈ untouched x (allBases x) (x v), u ∈ t ∧ w ∈ t

/-- **A binary pair** at the horizontal `g`, which is not selected (`g ∉ S`): two active rays `u ⟂ w`, both perpendicular to `g`.  As
`g` is at 0, one of them must receive 1. -/
structure Pair (x : V → E) (p : E) (S : Set V) (g u w : V) : Prop where
  hor : Horizontal x p g
  free : g ∉ S
  au : Active x p u
  aw : Active x p w
  gu : Orth x g u
  gw : Orth x g w
  uw : Orth x u w

/-- **One forced step**: if `r` has 1, then `u` has 0, so the other member `w` of its pair has 1. -/
def Force (x : V → E) (p : E) (S : Set V) (r w : V) : Prop := ∃ g u, Pair x p S g u w ∧ Orth x r u

/-- `Steps x p S q m w`: `m` forced steps lead from `q` to `w`. -/
inductive Steps (x : V → E) (p : E) (S : Set V) (q : V) : ℕ → V → Prop
  | zero : Steps x p S q 0 q
  | succ {m r w} : Steps x p S q m r → Force x p S r w → Steps x p S q (m + 1) w

/-- **A path of `m` binary pairs** from `q` to `q'`: `q = w 0`, the pair number `i` is `u i`, `w (i+1)` at the horizontal `g i`, the ray `w i`
is perpendicular to `u i`, and `w m` to `q'`.  So `q` and `q'` cannot both have 1. -/
structure IsPath (x : V → E) (p : E) (S : Set V) (q q' : V) (m : ℕ) (g u w : ℕ → V) : Prop where
  start : w 0 = q
  pair : ∀ i < m, Pair x p S (g i) (u i) (w (i + 1))
  next : ∀ i < m, Orth x (w i) (u i)
  stop : Orth x (w m) q'

end SixNeighbours
