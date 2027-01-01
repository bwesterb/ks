import OrdinaryMatching.Statement
import OrdinaryInteriors.Statement

/-!
# The path of five bases with three separate pairs, `flat12` line 33 (math-model 087): definitions

Definitions only.  Theorems: `Frame.lean` (the repair test, the signs of the axes), `Rules.lean` (from rays to the rules), `Main.lean` (the exclusion), `Shape.lean` (the graph of bases), `Starts.lean`
(the 42,809 starting forms); controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL right angles; for a finite graph `G`: `bases G`:
ALL triangles; `mul G v`: the number of bases through `v`; `Extra G v w`: joined, but in no common base; `extraDeg`, `sharedMates`: the numbers of extra neighbours and of mates in two bases; `load G v`: `k(v)`;
`free G v`: the bases without `v` and without a neighbour of `v`.  `Place`: on the axis `i`, in the coordinate plane `i` with a sign, or interior in an octant `q`; `Placed`, `Groups`, `weight`, `signed`,
`needB`: what the geometry of a frame gives (056n, 051l, 056ad, 056v).  `OrdinaryInteriors.line 33`: line 33 of `flat12.txt`; `Arranged x 29 L`: the bases of the family are exactly the triples of the list.

The coordinates `1, 2, 3` of the text are `0, 1, 2` here; the octants are `0, 1, 2, 3` in both: in the octant `i + 1` the coordinate `i` has the exceptional sign.
A ray is *private* if it is in one base and *ordinary* if it is in two.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates needB)
open ThreeWings (signed)
open OrdinaryInteriors (Arranged line)

namespace FivePath

open Place

/-! ### 1. The theorem -/

/-- **The graph of the text**: a path on `0 - 1 - 2 - 3 - 4`, three separate edges `5 - 6`, `7 - 8`, `9 - 10`, and an isolated vertex `11`. -/
def shape : SimpleGraph (Fin 12) where
  Adj a b := (a.val, b.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (5, 6), (6, 5), (7, 8), (8, 7), (9, 10), (10, 9)]
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- **The systems of the text**: 29 rays in space on different lines, exactly twelve bases, every ray in one of them, and the graph of bases (joined if they share a ray) is `shape`.  ALL right angles and ALL
bases count.  Nothing is said about colourings. -/
structure PathSystem {V : Type} [Fintype V] (x : V → E) : Prop where
  rays : (∀ v, x v ≠ 0) ∧ ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  order : Fintype.card V = 29
  twelve : (bases (orthGraph x)).card = 12
  cover : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t
  shaped : Nonempty (FlatFits.baseGraph (bases (orthGraph x)) ≃g shape)

/-- **The theorem of 087**: such a system has a colouring: a set of rays without right angles that meets every base (so in exactly one ray). -/
def PathExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E), PathSystem x →
  ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧ ∀ t ∈ bases (orthGraph x), ∃ v ∈ t, v ∈ c

/-- The same for the list: no uncolourable family of 29 rays has exactly the bases of line 33. -/
def Line33Excluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → ¬Arranged x 29 (line 33)

/-! ### 2. The finite problem -/

/-- **The twelve bases**, line 33: `F = 0 1 2`, its neighbours `U = 0 3 4` and `V = 1 5 6`, the ends of the path `A = 3 7 8` and `B = 5 9 10`, the pairs `11 12 13 - 11 14 15`, `16 17 18 - 16 19 20`,
`21 22 23 - 21 24 25`, the isolated base `26 27 28`. -/
def list33 : List (Finset (Fin 29)) := [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {16, 17, 18}, {16, 19, 20}, {21, 22, 23}, {21, 24, 25}, {26, 27, 28}]

/-- The frame `F`: the rays `x = 0`, `y = 1`, `z = 2` on the axes. -/
def axes : Fin 3 → Fin 29 := ![0, 1, 2]

/-- **The word** of a set of rays: the octants of its interior rays. -/
noncomputable def word (place : Fin 29 → Place) (t : Finset (Fin 29)) : Finset (Fin 4) := Finset.univ.filter fun q => ∃ v ∈ t, place v = inner q

/-- The four rays of the two old pairs: `3, 4` in the plane of `x` and `5, 6` in the plane of `y`.  Any other plane ray is a *free normal*. -/
def old : Finset (Fin 29) := {3, 4, 5, 6}

section
variable (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ)

/-- **The rules** of the search (`rooted.py 33`) about the frame `F`, except "no colouring".  No field speaks of vectors. -/
structure Rules : Prop where
  /-- the frame, the places, no ring of four, the order rules of 047d -/
  placed : Placed G place axes l
  /-- all triangles are listed -/
  pattern : bases G = list33.toFinset
  /-- section 1: `1 ≤ sᵢ ≤ 3` -/
  sides_range : ∀ i, 1 ≤ (sides G place axes i).card ∧ (sides G place axes i).card ≤ 3
  /-- section 1: a free normal in the plane of `x` or of `y` is private -/
  private_normal : ∀ v i s, i ≠ 2 → place v = plane i s → v ∉ old → mul G v = 1
  /-- section 2, the repair test: for every octant and plane an interior triple, or a side in this plane, omits the octant from its word -/
  repair : ∀ q i, ∃ t ∈ bases G, (∀ j, axes j ∉ t) ∧ (∀ v ∈ t, ∀ j s, place v = plane j s → j = i) ∧ q ∉ word place t
  /-- section 2, the choice of signs: the words of `A` and `B` are 01 and 02 -/
  word_A : word place {3, 7, 8} = {0, 1}
  word_B : word place {5, 9, 10} = {0, 2}
  /-- 051l: the groups in the three planes; the bound for a free normal is `9 - sᵢ - 4 = 5 - sᵢ` (`Rules.free_group`) -/
  groups : ∀ i, Groups G place axes i
  spread : ∀ i h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (axes i) h h' q + 4 ≤ weight G place (axes i) h h' q' + (free G (axes i)).card
  axes_bound : ∀ i : Fin 3, ∑ s, ∑ s', |(signed G place axes (i + 1) s : ℤ) - signed G place axes (i + 2) s'| ≤ 2 * ((free G (axes i)).card - 4)
  /-- 047f: the sum of the degrees on a base is at most `N - 12` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + 12 ≤ 29
  /-- criticality: private rays, and ordinary rays with one ordinary mate, have an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 066e: an ordinary ray without ordinary mates has two -/
  two_extra : ∀ v, mul G v = 2 → sharedMates G v = 0 → 2 ≤ extraDeg G v
  /-- 057zh: `k(v) ≤ 6 - r(v)` -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v
  /-- 066i, as the search uses it: `k ≤ 3` at both ends of an extra pair of ordinary rays -/
  high : ∀ v w, Extra G v w → mul G v = 2 → mul G w = 2 → load G v ≤ 3 ∧ load G w ≤ 3

end

/-- **The search of 087** (`rooted.py 33`: 42,809 forms, 93,775,472 nodes, no open leaf), a statement about graphs on 29 vertices with real numbers `l`, which occur only in linear equations and comparisons (047d):
the rules allow a choice of one ray in each base without right angles. -/
def FivePathSearch : Prop := ∀ (G : SimpleGraph (Fin 29)) (place : Fin 29 → Place) (l : Fin 3 → Fin 29 → ℝ), Rules G place l → ¬GraphUncolourable G (bases G)

end FivePath
