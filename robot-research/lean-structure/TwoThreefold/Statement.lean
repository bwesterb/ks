import SevenApart30.Statement

/-!
# No two perpendicular rays of multiplicity three at twelve bases: definitions (math-model 056n)

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a
colouring; `orthGraph x`: the graph of ALL right angles between the rays; `Needed G v`: without the vertex `v` and the triangles
through it the graph has a colouring; `GraphUncolourable G T`: no independent set of the graph meets every triple of `T`;
`times T v`: the number of members of `T` that contain `v`; `pos q i`: the sign of the product of the two coordinates other than
`i` in the octant `q` (`true` for the octants `0` and `i`, counted as in the texts, `false` for the two others).

The second half describes, without any geometry, the *forms* that the program `high_frame.py` / `high_frame.cpp` excludes: a
finite graph, a place for every vertex and three real numbers for every vertex.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual

namespace TwoThreefold

/-! ### 1. Bases, multiplicities, and the numbers `k` of section 4, for any graph -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The bases: all triangles of the graph. -/
noncomputable def bases : Finset (Finset V) := G.cliqueFinset 3

/-- `r(v)`: the number of bases through `v`. -/
noncomputable def mul (v : V) : ℕ := times (bases G) v

/-- `v` and `w` are in a common base.  Joined vertices in a common base are *mates*, other joined pairs are *extra*. -/
def Together (v w : V) : Prop := ∃ t ∈ bases G, v ∈ t ∧ w ∈ t

/-- What a neighbour `y` of `x` adds to `k(x)`: `r(y) - 1` for a mate, `r(y)` for an extra neighbour. -/
noncomputable def cost (x y : V) : ℕ := if Together G x y then mul G y - 1 else mul G y

/-- **`k(x)` of section 4.** -/
noncomputable def load (x : V) : ℕ := ∑ y with G.Adj x y, cost G x y

/-- The bases untouched by `a`: they contain no neighbour of `a` (and then not `a` either). -/
noncomputable def free (a : V) : Finset (Finset V) := {t ∈ bases G | ∀ v ∈ t, ¬G.Adj a v}

end

/-! ### 2. The systems -/

/-- **A ray-critical uncolourable family** of at most thirty rays with exactly twelve bases.  All right angles and all geometric
bases count. -/
structure Twelve {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  critical : ∀ v, Needed (orthGraph x) v
  order : Fintype.card V ≤ 30
  twelve : (bases (orthGraph x)).card = 12

/-! ### 3. Places -/

/-- Where a ray lies for a frame: on the axis `i`; in the coordinate plane `i` (orthogonal to the axis `i`) and on no axis; or
*interior*, in the octant `q`.  The sign `s` of a plane ray is the sign (`pos q i`) that its interior neighbours have. -/
inductive Place
  | axis (i : Fin 3)
  | plane (i : Fin 3) (s : Bool)
  | inner (q : Fin 4)
  deriving DecidableEq

open Place

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- **What the geometry gives** for any system and any frame `p 0, p 1, p 2` of three of its rays.  `l i u` is
`log |u (i+1) / u (i+2)|` (indices modulo 3). -/
structure Placed : Prop where
  /-- no ring of four right angles -/
  square : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a
  axis_iff : ∀ i v, place v = axis i ↔ v = p i
  /-- the neighbours of an axis are the two other axes and all rays of its plane -/
  axis_adj : ∀ i v, G.Adj (p i) v ↔ (∃ j, j ≠ i ∧ v = p j) ∨ ∃ s, place v = plane i s
  /-- joined plane rays lie in one plane and have opposite signs -/
  plane_adj : ∀ v w i j s s', G.Adj v w → place v = plane i s → place w = plane j s' → i = j ∧ s ≠ s'
  /-- a plane ray has interior neighbours of one sign only -/
  normal_adj : ∀ h u i s q, G.Adj h u → place h = plane i s → place u = inner q → pos q i = s
  /-- joined interior rays lie in different octants -/
  inner_adj : ∀ u v q q', G.Adj u v → place u = inner q → place v = inner q' → q ≠ q'
  sum_zero : ∀ u q, place u = inner q → l 0 u + l 1 u + l 2 u = 0
  /-- 047d, rule 1; `i` is the exceptional coordinate of the pair, the only one at which the octants have equal signs -/
  edge : ∀ u v q q' i, G.Adj u v → place u = inner q → place v = inner q' → pos q i = pos q' i →
    l (i + 1) u + l (i + 1) v < 0 ∧ 0 < l (i + 2) u + l (i + 2) v
  /-- 047d, the lemma: for pairs with the same exceptional coordinate the three sums, with signs `+, -, -`, are ordered alike -/
  order : ∀ u v u' v' q q' r r' i, G.Adj u v → place u = inner q → place v = inner q' → pos q i = pos q' i →
    G.Adj u' v' → place u' = inner r → place v' = inner r' → pos r i = pos r' i →
      (l i u + l i v < l i u' + l i v' ↔ l (i + 1) u' + l (i + 1) v' < l (i + 1) u + l (i + 1) v) ∧
      (l i u + l i v < l i u' + l i v' ↔ l (i + 2) u' + l (i + 2) v' < l (i + 2) u + l (i + 2) v)
  /-- two interior neighbours of one plane ray -/
  same : ∀ h u v i s q q', place h = plane i s → place u = inner q → place v = inner q' → G.Adj h u → G.Adj h v → l i u = l i v
  /-- interior neighbours of the two members of a perpendicular pair -/
  opposite : ∀ h h' u v i s s' q q', place h = plane i s → place h' = plane i s' → place u = inner q → place v = inner q' →
    G.Adj h h' → G.Adj h u → G.Adj h' v → l i u = -l i v

/-- `h` is an *unpaired normal* of the plane `i`: a ray of the plane, on no axis, without a perpendicular partner in it. -/
def Unpaired (i : Fin 3) (h : V) : Prop := (∃ s, place h = plane i s) ∧ ∀ h' s, G.Adj h h' → place h' ≠ plane i s

/-- The bases without an axis and with a ray of the plane `i`: the *sides of label `i`*. -/
noncomputable def sides (i : Fin 3) : Finset (Finset V) :=
  {t ∈ bases G | (∀ j, p j ∉ t) ∧ ∃ v ∈ t, ∃ s, place v = plane i s}

/-- The weight of the octant `q` in the group of the pair `h, h'`: the number of bases untouched by the axis `a` that contain a
ray of this octant joined to `h` or to `h'`. -/
noncomputable def weight (a h h' : V) (q : Fin 4) : ℕ :=
  {t ∈ free G a | ∃ v ∈ t, place v = inner q ∧ (G.Adj h v ∨ G.Adj h' v)}.card

/-- **The bounds of section 3 for the projection groups in the plane `i`**; `u = (free G (p i)).card` is `uᵢ = 7 - sᵢ`. -/
structure Groups (i : Fin 3) : Prop where
  /-- an unpaired normal: total weight at most `u - 4` -/
  unpaired : ∀ h, Unpaired G place i h → {t ∈ free G (p i) | ∃ v ∈ t, G.Adj h v}.card + 4 ≤ (free G (p i)).card
  /-- a pair: total weight at most `u` -/
  total : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∑ q, weight G place (p i) h h' q ≤ (free G (p i)).card
  /-- a pair: at most `u - 3` in every octant -/
  each : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q, weight G place (p i) h h' q + 3 ≤ (free G (p i)).card
  /-- a pair: at most one octant attains this bound -/
  one : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q + 3 = (free G (p i)).card → weight G place (p i) h h' q' + 3 = (free G (p i)).card → q = q'
  /-- an interior ray without a neighbour in the plane: weight at most `u - 4` -/
  alone : ∀ v q, place v = inner q → (∀ h s, G.Adj v h → place h ≠ plane i s) →
    {t ∈ free G (p i) | v ∈ t}.card + 4 ≤ (free G (p i)).card

/-- **A form**: everything that the program uses about a frame `p` of multiplicities `(3,3,1)` among twelve bases. -/
structure Form : Prop where
  placed : Placed G place p l
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)
  order : Fintype.card V ≤ 30
  twelve : (bases G).card = 12
  three : mul G (p 0) = 3 ∧ mul G (p 1) = 3
  private_axis : mul G (p 2) = 1
  between : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 3
  /-- section 1: `1 ≤ sᵢ ≤ 2` -/
  sides_one_two : ∀ i, 1 ≤ (sides G place p i).card ∧ (sides G place p i).card ≤ 2
  /-- 047c -/
  interiors : 14 ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  groups : ∀ i, Groups G place p i
  /-- ray-criticality: a ray in one base only has an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → ∃ w, G.Adj v w ∧ ¬Together G v w
  /-- section 3: an unpaired normal that is private, or whose mates are all private, has an interior neighbour outside its bases -/
  normal_extra : ∀ i h, Unpaired G place i h → (mul G h = 1 ∨ ∀ w, G.Adj h w → Together G h w → mul G w = 1) →
    ∃ w q, place w = inner q ∧ G.Adj h w ∧ ¬Together G h w
  /-- section 4: `k(x) ≤ 7 - r(x)` -/
  load_one : ∀ v, load G v + mul G v ≤ 7
  /-- section 4: `k(x) + k(y) ≤ 8` for an extra pair -/
  load_two : ∀ v w, G.Adj v w → ¬Together G v w → load G v + load G w ≤ 8

end

/-- **The computer search of 056n** (`high_frame.py`, `high_frame.cpp`; 100,396 initial graphs): there is no form.  This is a
statement about finite graphs with real numbers; the numbers occur only in linear equations and comparisons (047d). -/
def HighSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Form G place p l

end TwoThreefold
