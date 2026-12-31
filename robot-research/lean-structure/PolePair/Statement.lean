import TwoThreefold.Statement

/-!
# An extra pair of rays of multiplicity three at twelve bases, any number of rays: definitions (math-model 056u)

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a
colouring; `orthGraph x`: the graph of ALL right angles between the rays; `Needed G v`: without the vertex `v` and the triangles
through it the graph has a colouring; `GraphUncolourable G T`: no independent set of the graph meets every triple of `T`;
`pos q i`: the sign of the product of the two coordinates other than `i` in the octant `q` (`true` for the octants `0` and `i`,
counted as in the texts, `false` for the two others).

From `TwoThreefold` (056n), for a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number of bases through `v`;
`Together G v w`: a common base; `load G v`: the number `k(v)`, the sum of `r - 1` over the mates and of `r` over the extra
neighbours of `v`; `free G a`: the bases without a neighbour of `a`; `Place`: `axis i`, `plane i s` (in the coordinate plane `i`,
on no axis, `s` the sign of its interior neighbours), `inner q` (in the octant `q`); `Unpaired G place i h`: `h` is a ray of the
plane `i`, on no axis, without a perpendicular partner in this plane; `weight G place a h h' q`: the number of members of
`free G a` with a ray in the octant `q` that is joined to `h` or to `h'`.

There are only two axes among the rays, `p 0` and `p 1` (the text: x, y).  The third axis is orthogonal to both and is not a ray
of the family.  `i.castSucc : Fin 3` is the number `i : Fin 2` read as a coordinate.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwoThreefold

namespace PolePair

open Place

/-! ### 1. The families -/

/-- **A colouring of all bases**: the set `c` of the 1s has no two perpendicular rays and exactly one ray in every base.  All
right angles and all bases of the family count. -/
def Colours {V : Type} [Fintype V] (x : V → E) (c : Set V) : Prop :=
  (∀ v ∈ c, ∀ w ∈ c, v ≠ w → inner ℝ (x v) (x w) ≠ 0) ∧ ∀ t ∈ bases (orthGraph x), ∃! v, v ∈ t ∧ v ∈ c

/-- **A ray-critical uncolourable family with exactly twelve bases and an extra pair** `p 0`, `p 1` of rays of multiplicity
three: perpendicular, in no common base.  No bound on the number of rays. -/
structure Poles {V : Type} [Fintype V] (x : V → E) (p : Fin 2 → V) : Prop where
  ks : IsKS x
  critical : ∀ v, Needed (orthGraph x) v
  twelve : (bases (orthGraph x)).card = 12
  three : ∀ i, mul (orthGraph x) (p i) = 3
  extra : (orthGraph x).Adj (p 0) (p 1)
  apart : ¬Together (orthGraph x) (p 0) (p 1)

/-! ### 2. Forms: the input of the search, without vectors -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 2 → V) (l : Fin 3 → V → ℝ)

/-- **What the geometry gives** for any system and any extra pair `p 0`, `p 1` of its rays, whatever their multiplicities.
`l i u` is `log |u (i+1) / u (i+2)|` (indices modulo 3).  The same conditions as `TwoThreefold.Placed`, but the third axis is not
a ray. -/
structure Poled : Prop where
  /-- no ring of four right angles -/
  square : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a
  axis_iff : ∀ i v, place v = axis i.castSucc ↔ v = p i
  no_axis : ∀ v, place v ≠ axis 2
  /-- the neighbours of an axis are the other one and all rays of its plane -/
  axis_adj : ∀ i v, G.Adj (p i) v ↔ (∃ j, j ≠ i ∧ v = p j) ∨ ∃ s, place v = plane i.castSucc s
  plane_adj : ∀ v w i j s s', G.Adj v w → place v = plane i s → place w = plane j s' → i = j ∧ s ≠ s'
  normal_adj : ∀ h u i s q, G.Adj h u → place h = plane i s → place u = inner q → pos q i = s
  inner_adj : ∀ u v q q', G.Adj u v → place u = inner q → place v = inner q' → q ≠ q'
  sum_zero : ∀ u q, place u = inner q → l 0 u + l 1 u + l 2 u = 0
  edge : ∀ u v q q' i, G.Adj u v → place u = inner q → place v = inner q' → pos q i = pos q' i →
    l (i + 1) u + l (i + 1) v < 0 ∧ 0 < l (i + 2) u + l (i + 2) v
  order : ∀ u v u' v' q q' r r' i, G.Adj u v → place u = inner q → place v = inner q' → pos q i = pos q' i →
    G.Adj u' v' → place u' = inner r → place v' = inner r' → pos r i = pos r' i →
      (l i u + l i v < l i u' + l i v' ↔ l (i + 1) u' + l (i + 1) v' < l (i + 1) u + l (i + 1) v) ∧
      (l i u + l i v < l i u' + l i v' ↔ l (i + 2) u' + l (i + 2) v' < l (i + 2) u + l (i + 2) v)
  same : ∀ h u v i s q q', place h = plane i s → place u = inner q → place v = inner q' → G.Adj h u → G.Adj h v → l i u = l i v
  opposite : ∀ h h' u v i s s' q q', place h = plane i s → place h' = plane i s' → place u = inner q → place v = inner q' →
    G.Adj h h' → G.Adj h u → G.Adj h' v → l i u = -l i v

/-- The bases without an axis and with a ray of the plane `i`: the *sides* in `H₁` (`i = 0`) and in `H₂` (`i = 1`). -/
noncomputable def side (i : Fin 2) : Finset (Finset V) :=
  {t ∈ bases G | (∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i.castSucc s}

/-- **The bounds for the projection groups at the axis `i`**, which has five untouched bases. -/
structure Five (i : Fin 2) : Prop where
  /-- an unpaired normal: total weight at most one -/
  unpaired : ∀ h, Unpaired G place i.castSucc h → {t ∈ free G (p i) | ∃ v ∈ t, G.Adj h v}.card ≤ 1
  /-- a pair: total weight at most five -/
  total : ∀ h h' s s', place h = plane i.castSucc s → place h' = plane i.castSucc s' → G.Adj h h' →
    ∑ q, weight G place (p i) h h' q ≤ 5
  /-- a pair: at most two in every octant -/
  each : ∀ h h' s s', place h = plane i.castSucc s → place h' = plane i.castSucc s' → G.Adj h h' → ∀ q, weight G place (p i) h h' q ≤ 2
  /-- a pair: two in at most one octant -/
  one : ∀ h h' s s', place h = plane i.castSucc s → place h' = plane i.castSucc s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q = 2 → weight G place (p i) h h' q' = 2 → q = q'
  /-- no ray is in three untouched bases -/
  twice : ∀ v, {t ∈ free G (p i) | v ∈ t}.card ≤ 2

/-- **A form**: everything that `poles.py` uses.  No field speaks of vectors. -/
structure Form : Prop where
  poled : Poled G place p l
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)
  twelve : (bases G).card = 12
  three : ∀ i, mul G (p i) = 3
  between : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 3
  /-- section 1: no ray in the third plane `H₃` -/
  no_third : ∀ v s, place v ≠ plane 2 s
  /-- section 1: exactly one side in `H₁` and one in `H₂` -/
  one_side : ∀ i, (side G place p i).card = 1
  /-- the frame lemma: every octant is missed by an interior triple -/
  triples : ∀ q, ∃ t ∈ bases G, ∀ v ∈ t, ∃ q', place v = inner q' ∧ q' ≠ q
  /-- section 1, by 051l: at least twelve different interior rays -/
  interiors : 12 ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  five : ∀ i, Five G place p i
  /-- ray-criticality: a ray in one base only has an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → ∃ w, G.Adj v w ∧ ¬Together G v w
  /-- section 2: an unpaired normal has an extra neighbour besides its axis; it is interior -/
  normal_extra : ∀ i h, Unpaired G place i h → ∃ w q, place w = inner q ∧ G.Adj h w ∧ ¬Together G h w
  /-- section 2: `k(x) ≤ 8 - r(x)` (rule 1, any number of rays) -/
  load_one : ∀ v, load G v + mul G v ≤ 8
  /-- section 2: `k(x) + k(y) ≤ 8` for an extra pair (rule 2) -/
  load_two : ∀ v w, G.Adj v w → ¬Together G v w → load G v + load G w ≤ 8

end

/-- **The computer search of 056u** (`poles.py` with `high_frame.cpp` changed by it; 13,728 initial graphs with 26 to 32
vertices, 480,231 nodes, no open leaf): there is no form.  This is a statement about finite graphs with real numbers; the numbers occur
only in linear equations and comparisons (047d). -/
def PoleSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 2 → V) (l : Fin 3 → V → ℝ), ¬Form G place p l

end PolePair
