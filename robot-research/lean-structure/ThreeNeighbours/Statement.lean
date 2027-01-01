import OrdinaryMatching.Main
import NineRequired.Main
import SevenApart.Main

/-!
# Three independent neighbours survive a partial selection: definitions (math-model 090, 066j, 087e)

Definitions only.  Theorems: `Span.lean`, `Identity.lean`, `Pair.lean`, `Matching.lean` (090, sections 1 and 2), `Small.lean` (066j), `Rows.lean` (087e, section 2, test 2); controls: `Examples.lean`;
list of axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space); `Cutting.IsRays x`: the vectors `x v` are nonzero and on different lines; `orthGraph x`: the graph of ALL right angles; `Exchange.IsBase x t`: three different rays,
pairwise at a right angle; `NineRequired.Uncolourable x F`: every set of rays without a right angle misses some base of the list `F`; `Cutting.NoRightAngle x S`: *independent*;
`Cutting.BasePrice 9`: 027c (a theorem, `NineRequired.basePrice_nine`); `SixResidual.times F v`: the number `r(v)` of members of `F` that contain `v`.

`F` is the list of the bases that count.  It may be any list of geometric bases, all of them or not; the right angles are always all of them.  `V` may be infinite in part 1.
-/

open Classical
open TriangleRules

namespace ThreeNeighbours

/-! ### 1. Selections (090, section 1) -/

section
variable {V : Type} (G : SimpleGraph V) (F : Finset (Finset V)) (S : Finset V)

/-- The bases of the list that the selection `S` **hits**. -/
noncomputable def hit : Finset (Finset V) := F.filter fun t => ∃ s ∈ S, s ∈ t

/-- The bases that it leaves **unhit**. -/
noncomputable def unhit : Finset (Finset V) := F.filter fun t => ∀ s ∈ S, s ∉ t

/-- The rays of the bases in `F`. -/
noncomputable def raysOf : Finset V := F.biUnion id

/-- **`H`**: the rays of the unhit bases that are at a right angle to a selected ray. -/
noncomputable def survivors : Finset V := (raysOf (unhit F S)).filter fun y => ∃ s ∈ S, G.Adj s y

/-- All rays of the list at a right angle to a selected ray: the `y` of the sum in (1). -/
noncomputable def nbrs : Finset V := (raysOf F).filter fun y => ∃ s ∈ S, G.Adj s y

/-- **`k(v)`**: the number of bases that miss `v` and contain a ray at a right angle to `v`. -/
noncomputable def reach (v : V) : ℕ := (F.filter fun t => v ∉ t ∧ ∃ y ∈ t, G.Adj v y).card

/-- `d(y)`: the number of selected rays at a right angle to `y`. -/
noncomputable def dd (y : V) : ℕ := (S.filter fun s => G.Adj s y).card

/-- `c(y)`: the number of hit bases that contain `y`. -/
noncomputable def cc (y : V) : ℕ := ((hit F S).filter fun t => y ∈ t).card

/-- `y` is an **extra neighbour** of `v`: a right angle, and no base of the list contains both. -/
def ExtraIn (v y : V) : Prop := G.Adj v y ∧ ¬∃ t ∈ F, v ∈ t ∧ y ∈ t

/-- **`m(v)`**: the number of extra neighbours of `v` among the rays of the list. -/
noncomputable def extras (v : V) : ℕ := ((raysOf F).filter fun y => ExtraIn G F v y).card

/-- What the counts use of the geometry: no ring of four right angles, and the members of the list are bases. -/
structure Listed : Prop where
  sq : SevenApart.NoSquare G
  clique : ∀ t ∈ F, G.IsNClique 3 t

/-! ### 2. Matchings of ordinary rays (090, section 2) -/

/-- **A matching in the graph of bases**, given by its ordinary rays: each is in exactly two bases of the list, no two are in a common base. -/
structure Matching : Prop where
  two : ∀ s ∈ S, SixResidual.times F s = 2
  apart : ∀ t ∈ F, ∀ s ∈ S, ∀ s' ∈ S, s ∈ t → s' ∈ t → s = s'

/-- The edges of the graph of bases with both ends at the matching, outside it; their number is `b`. -/
noncomputable def inside : Finset V := (raysOf F).filter fun y => SixResidual.times F y = 2 ∧ y ∉ S ∧ cc F S y = 2

/-- The edges with exactly one end at the matching; their number is `a`. -/
noncomputable def crossing : Finset V := (raysOf F).filter fun y => SixResidual.times F y = 2 ∧ cc F S y = 1

/-- The extra neighbours of the matching on the unhit bases. -/
noncomputable def extraSurvivors : Finset V := (raysOf (unhit F S)).filter fun y => ∃ s ∈ S, ExtraIn G F s y

end

/-! ### 3. The last case of an ordinary extra pair (066j) -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → TwoThreefold.Place) (l : Fin 3 → V → ℝ) (x y : V)

/-- **The rules of `ordinary_link.py small`** about the frame of an ordinary extra pair `x`, `y` with `k = 3` at both ends, except "no colouring".  They are those of `OrdinaryMatching.Rules` and
`OrdinaryMatching.LinkRules` (066g, 066i) with other numbers of sides; `LinkRules.bare` is absent.  No field speaks of vectors.  Two sides at the absent axis may have different normals, and these may be
perpendicular (`type 12` of the program): nothing excludes that here, and `groups` is stated for such a pair too. -/
structure SmallRules (s : Fin 3 → ℕ) : Prop extends OrdinaryMatching.Frame G place l x y where
  order : Fintype.card V = 29
  sides_card : ∀ i, (TwoHighStars.sides G place i).card = s i
  /-- the only rows -/
  row : s = ![1, 1, 0] ∨ s = ![1, 1, 1] ∨ s = ![1, 1, 2]
  /-- all four words occur: every octant is missed by an interior triple -/
  words : ∀ q, ∃ t ∈ TwoThreefold.bases G, ∀ v ∈ t, ∃ q', place v = TwoThreefold.Place.inner q' ∧ q' ≠ q
  /-- 051l, in the plane of the absent axis too -/
  groups : ∀ i, TwoHighStars.Groups G place i (TwoHighStars.untouched G place i).card
  /-- 047f -/
  degrees : ∀ t ∈ TwoThreefold.bases G, ∑ v ∈ t, G.degree v + 12 ≤ 29
  /-- 046f, section 1 -/
  private_extra : ∀ v, TwoThreefold.mul G v = 1 → 1 ≤ CommonMate.extraDeg G v
  ordinary_extra : ∀ v, TwoThreefold.mul G v = 2 → TwoHighStars.sharedMates G v ≤ 1 → 1 ≤ CommonMate.extraDeg G v
  /-- 057zh -/
  load_one : ∀ v, TwoThreefold.load G v + TwoThreefold.mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, CommonMate.Extra G v w → TwoThreefold.load G v + TwoThreefold.load G w ≤ 8
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ TwoThreefold.bases G, ∑ v ∈ t, TwoThreefold.load G v + TwoHighStars.needB G t ≤ 8 + ∑ v ∈ t, TwoThreefold.mul G v
  /-- 066e, section 1 -/
  two_extra : ∀ v, TwoThreefold.mul G v = 2 → TwoHighStars.sharedMates G v = 0 → 2 ≤ CommonMate.extraDeg G v
  /-- 066g for every extra pair -/
  high : ∀ v w, CommonMate.Extra G v w → TwoThreefold.mul G v = 2 → TwoThreefold.mul G w = 2 → 1 ≤ TwoHighStars.sharedMates G v → 1 ≤ TwoHighStars.sharedMates G w →
    TwoThreefold.load G v ≤ 3 ∧ TwoThreefold.load G w ≤ 3

end

/-- **The search of 066j** (`flat-cycles/ordinary_link.py small`, table of section 3: 1,198,817 records, 317,190,505 nodes, no open leaf), a statement about finite graphs with real numbers `l` that occur only
in linear equations and comparisons: every graph with the rules has a choice of one ray in each base without right angles. -/
def SmallSearch : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → TwoThreefold.Place) (l : Fin 3 → V → ℝ) (x y : V) (s : Fin 3 → ℕ), SmallRules G place l x y s →
  ¬GraphUncolourable G (TwoThreefold.bases G)

/-- **066j**: on 29 covered rays with exactly twelve bases, without a colouring, two rays in two bases each are never perpendicular outside a base. -/
def NoOrdinaryExtra : Prop := ∀ {V : Type} [Fintype V] (x : V → E), OrdinaryMatching.Covered x → ∀ v u, TwoThreefold.mul (orthGraph x) v = 2 → TwoThreefold.mul (orthGraph x) u = 2 →
  ¬CommonMate.Extra (orthGraph x) v u

end ThreeNeighbours
