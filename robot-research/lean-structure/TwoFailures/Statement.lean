import OrdinaryMatching.Statement
import CoincidentFailures.Statement
import ThreePoles.Statement

/-!
# Three good poles do not all miss the same basis at 29 rays: definitions and statements (math-model 085e)

READ THIS.  Definitions and statements (as `Prop`s) only.  Theorems: `Signs.lean` (section 1: the signs), `Counts.lean` (section 2, for any graph with the rules), `Form.lean` (from rays to the rules),
`Main.lean` (the theorem); controls: `Examples.lean`; axioms: `Ax.lean`.
Source: `three-poles/085e-two-different-failures.md`.
From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  `cap x p`: the rays less than 45 degrees
from the line of `p`; `failing T D`: the bases of `T` without a member in `D`; `ThreePoles.GoodFrame x T p`: `p` is orthonormal and each cap misses exactly one base of `T` (the axes need not be rays).
For a graph `G`: `bases G`: ALL triangles; `mul G v`: the number of bases through `v` (1: *private*, 2: *ordinary*); `Together G v w`: a common base; `Extra G v w`: joined, in no common base; `extraDeg`,
`sharedMates`: the numbers of extra neighbours, and of mates in two bases; `load G v`: `k(v)`; `numExtra`: the number of extra pairs.
`place v`: the place of a ray in a frame: `axis i`; `plane i s`: in the coordinate plane at a right angle to the axis `i`, on no axis (a *normal*), with `s` the sign of its interior neighbours; `inner q`: no
coordinate is zero, octant `q`.  `pos q i`: the sign of the product of the two coordinates other than `i` in the octant `q`; it is `true` for `q = 0` and `q = i`.  So a normal has the place `plane i true` if
the product of its own two nonzero coordinates is NEGATIVE.  `TwoHighStars.Geo`: what the geometry of an orthonormal frame gives; `sides G place i`: the bases without an axis and with a normal of the
plane `i`; `triples`: the bases of three interior rays; `untouched`, `Groups` (051l), `needB` (Rule B).  The axes are 0, 1, 2 here and 1, 2, 3 in the text.
`OrdinaryMatching.Covered x`: 29 rays without a colouring, exactly twelve bases, every ray in a base.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open OneMistake
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups)
open OrdinaryMatching (Covered)

namespace TwoFailures

open Place

/-! ### 1. The theorem -/

/-- The three caps do not all miss the same base. -/
def Different {V : Type} (x : V → E) (T : Finset (Finset V)) (p : Fin 3 → E) : Prop := ∃ i j, failing T (cap x (p i)) ≠ failing T (cap x (p j))

/-- **The theorem of 085e**: in EVERY orthonormal frame of good poles at least two of the three missed bases are different. -/
def TwoDifferent : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Covered x → ∀ p, ThreePoles.GoodFrame x (bases (orthGraph x)) p → Different x (bases (orthGraph x)) p

/-- With the existence theorem of 085: there is such a frame. -/
def SomeFrame : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Covered x → ∃ p, ThreePoles.GoodFrame x (bases (orthGraph x)) p ∧ Different x (bases (orthGraph x)) p

/-! ### 2. The finite problem -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ)

/-- **The rules** of `rooted.py 0`, except "no colouring": twelve bases on 29 rays about a base `p 0, p 1, p 2` of three private rays, the axes; `s i` is the number of sides at the axis `i`.  No field speaks
of vectors or of poles. -/
structure Rules : Prop where
  geo : Geo G place l
  /-- the missed base gives the axes, and its rays are in no other base -/
  axes : ∀ i, place (p i) = axis i
  loose : ∀ i, mul G (p i) = 1
  order : Fintype.card V = 29
  twelve : (bases G).card = 12
  flat : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 2
  sides_card : ∀ i, (sides G place i).card = s i
  /-- the side counts, in increasing order -/
  row : s = ![3, 3, 3] ∨ s = ![3, 3, 4] ∨ s = ![3, 3, 5] ∨ s = ![3, 4, 4]
  /-- at each axis two different normals with a negative product of the two nonzero coordinates, and one with a positive product -/
  signs : ∀ i, ∃ a b c, a ≠ b ∧ place a = plane i true ∧ place b = plane i true ∧ place c = plane i false
  /-- 051l -/
  groups : ∀ i, Groups G place i (untouched G place i).card
  /-- 047f: the sum of the degrees on a base is at most `N - 12` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + 12 ≤ 29
  /-- 046f, section 1 -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 066e, section 1 -/
  two_extra : ∀ v, mul G v = 2 → sharedMates G v = 0 → 2 ≤ extraDeg G v
  /-- 057zh: `k(v) ≤ 6 - r(v)` -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- 066i: `k ≤ 3` at both ends of an extra pair of ordinary rays -/
  matching : ∀ v w, Extra G v w → mul G v = 2 → mul G w = 2 → load G v ≤ 3 ∧ load G w ≤ 3
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v

end

/-- **The search of 085e** (`rooted.py 0`: 35 word lists, 1,092,698 forms, 24,446,163 nodes, no open leaf), a statement about finite graphs with real numbers `l`, which occur only in linear equations and
comparisons (047d): the rules allow a choice of one ray in each base without right angles. -/
def RootedSearch : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ), Rules G place p l s → ¬GraphUncolourable G (bases G)

/-! ### 3. The numbers of section 2 -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place)

/-- The normals used on two sides; their number is `f` of the text. -/
noncomputable def twice : Finset V := Finset.univ.filter fun v => mul G v = 2 ∧ ∃ i s, place v = plane i s

/-- The ordinary interiors `v` on the sides of the normal `n`. -/
noncomputable def onSides (n : V) : Finset V := Finset.univ.filter fun v => mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v

end

end TwoFailures
