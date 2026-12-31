import CommonMate.Statement
import PolePair.Statement

/-!
# Two nonorthogonal rays of multiplicity three at twelve bases: definitions (math-model 056v)

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a
colouring; `orthGraph x`: the graph of ALL right angles between the rays; `Needed G v`: without the vertex `v` and the triangles
through it the graph has a colouring; `GraphUncolourable G T`: no independent set of the graph meets every triple of `T`;
`pos q i`: the sign of the product of the two coordinates other than `i` in the octant `q` (`true` for the octants `0` and `i`,
counted as in the texts, `false` for the two others).

From `TwoThreefold` (056n), for a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`;
`Together G v w`: a common base; `load G v`: the number `k(v)`, the sum of `r - 1` over the mates and of `r` over the extra
neighbours of `v`; `Twelve x`: `IsKS x`, every ray needed, at most thirty rays, exactly twelve bases; `Place`: `axis i`, `plane i s`
(in the coordinate plane `i`, on no axis, `s` the sign of its interior neighbours), `inner q` (in the octant `q`);
`Unpaired G place i h`: `h` is a ray of the plane `i`, on no axis, without a perpendicular partner in this plane.
From `CommonMate` (056y): `Extra G v w`: perpendicular, in no common base; `extraDeg G v`: the number `m(v)` of extra neighbours.

**The frame of 056v.**  Axis `0` is the high ray `x`, axis `2` the common normal `h` of the high rays `x`, `y`, axis `1` the direction
`a` of their span at a right angle to `x`.  (The text counts the axes 1, 2, 3.)  `h` and `a` need not be rays of the family.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwoThreefold CommonMate

namespace TwoHighStars

open Place

/-! ### 1. The theorems -/

/-- **056v**: a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases cannot have exactly two rays in three
bases, if these are not orthogonal. -/
def NotTwoApart : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → 29 ≤ Fintype.card V → ∀ v w, v ≠ w → mul (orthGraph x) v = 3 →
    mul (orthGraph x) w = 3 → (∀ u, mul (orthGraph x) u = 3 → u = v ∨ u = w) → ¬(orthGraph x).Adj v w → False

/-- **Together with 056n, 056q, 056s**: at most one ray is in three bases (and none in more, `Twelve.le_three`). -/
def AtMostOne : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → 29 ≤ Fintype.card V →
    (Finset.univ.filter fun v => mul (orthGraph x) v = 3).card ≤ 1

/-- **047f, as it is used**: a system on at most thirty rays has at least `m` interior rays in every orthonormal frame, whether the
axes are rays or not.  047f says this for `m = 15`; `m = 14` is `SevenApart30.FourteenInterior` (047c). -/
def Interiors (m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ e : Fin 3 → E, Orthonormal ℝ e →
    m ≤ (Finset.univ.filter fun v => SevenApart30.Interior (TwelveInterior.coords e (x v))).card

/-! ### 2. Counting in a graph -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- `z(v)`: the mates of `v` that are in at least two bases. -/
noncomputable def sharedMates (v : V) : ℕ := (Finset.univ.filter fun w => G.Adj v w ∧ Together G v w ∧ 2 ≤ mul G w).card

/-- `S(v, B) = m(v) + z(v) - z(v, B)` of section 4: the neighbours of `v` outside the base `B` that are extra or in two bases. -/
noncomputable def sideRays (B : Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ w ∉ B ∧ (¬Together G v w ∨ 2 ≤ mul G w)).card

/-- **The table of Rule B**: how many bases have to be untouched by `B`. -/
noncomputable def needB (B : Finset V) : ℕ :=
  if ∃ v ∈ B, sideRays G B v = 0 then 4
  else if 2 ≤ (B.filter fun v => sideRays G B v ≤ 1).card then 3
  else if ∃ v ∈ B, sideRays G B v ≤ 1 then 2 else 0

end

/-! ### 3. Places, when an axis need not be a ray -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ)

/-- **What the geometry gives** for any system and any orthonormal frame.  `l i u` is `log |u (i+1) / u (i+2)|` (indices
modulo 3).  The conditions of `TwoThreefold.Placed`, but the axes need not be rays. -/
structure Geo : Prop where
  /-- no ring of four right angles -/
  square : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a
  axis_one : ∀ i v w, place v = axis i → place w = axis i → v = w
  /-- the neighbours of an axis are the other axes and all rays of its plane -/
  axis_adj : ∀ i a, place a = axis i → ∀ v, G.Adj a v ↔ (∃ j, j ≠ i ∧ place v = axis j) ∨ ∃ s, place v = plane i s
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

/-- The *sides* of label `i`: bases without an axis and with a ray of the plane `i`. -/
noncomputable def sides (i : Fin 3) : Finset (Finset V) :=
  {t ∈ bases G | (∀ v ∈ t, ∀ j, place v ≠ axis j) ∧ ∃ v ∈ t, ∃ s, place v = plane i s}

/-- The interior triples. -/
noncomputable def triples : Finset (Finset V) := {t ∈ bases G | ∀ v ∈ t, ∃ q, place v = inner q}

/-- The bases untouched by the axis `i`, whether it is a ray or not: no axis and no ray of the plane `i`. -/
noncomputable def untouched (i : Fin 3) : Finset (Finset V) :=
  {t ∈ bases G | ∀ v ∈ t, (∀ j, place v ≠ axis j) ∧ ∀ s, place v ≠ plane i s}

/-- The weight of the octant `q` in the group of the pair `h, h'` of the plane `i`: the untouched bases with a ray of this octant
joined to `h` or to `h'`. -/
noncomputable def weight (i : Fin 3) (h h' : V) (q : Fin 4) : ℕ :=
  {t ∈ untouched G place i | ∃ v ∈ t, place v = inner q ∧ (G.Adj h v ∨ G.Adj h' v)}.card

/-- **The bounds for the projection groups in the plane `i`** (051l), `u` the number of untouched bases: an unpaired normal has total
weight at most `u - 4`; a pair has total weight at most `u`, at most `u - 3` in every octant, and this in at most one octant. -/
structure Groups (i : Fin 3) (u : ℕ) : Prop where
  unpaired : ∀ h, Unpaired G place i h → {t ∈ untouched G place i | ∃ v ∈ t, G.Adj h v}.card + 4 ≤ u
  total : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' → ∑ q, weight G place i h h' q ≤ u
  each : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' → ∀ q, weight G place i h h' q + 3 ≤ u
  one : ∀ h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' → 5 ≤ u →
    ∀ q q', weight G place i h h' q + 3 = u → weight G place i h h' q' + 3 = u → q = q'

/-! ### 4. The four cases of sections 2 and 3 -/

variable (x y : V)

/-- **Case A** (`kind = 1`): neither `h` nor `a` is a ray; two sides in the plane of `x`, three in the plane of `x` and `y` (those at `y`), four
interior triples.  By symmetry `x` has at least as many shared mates as `y`. -/
structure CaseA : Prop where
  no_a : ∀ v, place v ≠ axis 1
  no_h : ∀ v, place v ≠ axis 2
  counts : (sides G place 0).card = 2 ∧ (sides G place 1).card = 0 ∧ (sides G place 2).card = 3 ∧ (triples G place).card = 4
  loads : load G x = 2 ∧ load G y = 2
  more : sharedMates G y ≤ sharedMates G x

/-- **Case B** (`kind = 2`): `h` is a ray in one base, which contains neither `x` nor `y`; `a` is no ray. -/
structure CaseB : Prop where
  no_a : ∀ v, place v ≠ axis 1
  normal : ∃ h, place h = axis 2 ∧ mul G h = 1 ∧ ¬Together G h x ∧ ¬Together G h y
  counts : (sides G place 0).card = 1 ∧ (sides G place 1).card = 0 ∧ (sides G place 2).card = 3 ∧ (triples G place).card = 4
  loads : load G x = 2 ∧ load G y = 2
  more : sharedMates G y ≤ sharedMates G x

/-- **Case C** (`kind = 3`): `h` is in a base with `y` but not with `x`; `a` is no ray. -/
structure CaseC : Prop where
  no_a : ∀ v, place v ≠ axis 1
  normal : ∃ h, place h = axis 2 ∧ Together G h y ∧ ¬Together G h x ∧ (load G y ≤ 2 ∨ load G y = 3 ∧ 2 ≤ extraDeg G h) ∧
    (mul G h = 2 ∧ (sides G place 0).card = 1 ∧ (sides G place 1).card = 0 ∧ (sides G place 2).card = 2 ∧ (triples G place).card = 4 ∨
     mul G h = 1 ∧ 1 ≤ (sides G place 0).card ∧ 2 ≤ (sides G place 2).card ∧
      (sides G place 0).card + (sides G place 1).card + (sides G place 2).card ≤ 4 ∧
      (sides G place 0).card + (sides G place 1).card + (sides G place 2).card + (triples G place).card = 8)

/-- **Case D** (`kind = 4`): `h` is in a base with `x` (and `a`) and in one with `y`; by symmetry `a` is in one base only. -/
structure CaseD : Prop where
  normal : ∃ a h, place a = axis 1 ∧ place h = axis 2 ∧ mul G a = 1 ∧ mul G h = 2 ∧ Together G h y ∧ Together G h x
  first : 1 ≤ (sides G place 0).card ∧ (sides G place 0).card ≤ 3
  second : 1 ≤ (sides G place 1).card ∧ (sides G place 1).card ≤ 3
  third : 2 ≤ (sides G place 2).card ∧ (sides G place 2).card ≤ 3
  counts : (sides G place 0).card + (sides G place 1).card + (sides G place 2).card + (triples G place).card = 8

/-- **The rules**: everything that `double_pole.py` and `double_pole.cpp` use except "no colouring", with at least `m` interior rays in
every frame (`m = 15` in the program).  No field speaks of vectors. -/
structure Rules (m : ℕ) : Prop where
  geo : Geo G place l
  pole : place x = axis 0
  second : ∃ s, place y = plane 2 s
  order : 29 ≤ Fintype.card V ∧ Fintype.card V ≤ 30
  twelve : (bases G).card = 12
  three : mul G x = 3 ∧ mul G y = 3
  others : ∀ v, v ≠ x → v ≠ y → 1 ≤ mul G v ∧ mul G v ≤ 2
  case : CaseA G place x y ∨ CaseB G place x y ∨ CaseC G place x y ∨ CaseD G place x y
  /-- the frame lemma: if the frame is not a base, every octant is missed by an interior triple -/
  words : (∃ i, ∀ v, place v ≠ axis i) → ∀ q, ∃ t ∈ bases G, ∀ v ∈ t, ∃ q', place v = inner q' ∧ q' ≠ q
  /-- 047f in the frame -/
  interiors : m ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  /-- 047f in the frame of a base: the sum of the degrees is at most `N + 3 - m` (`N - 12` for `m = 15`) -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + m ≤ Fintype.card V + 3
  free_four : ∀ i, 4 ≤ (untouched G place i).card
  free_five : ∀ i v, place v = axis i → 5 ≤ (untouched G place i).card
  groups : ∀ i, Groups G place i (untouched G place i).card
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  high_extra : 2 ≤ extraDeg G x + sharedMates G x ∧ 2 ≤ extraDeg G y + sharedMates G y
  /-- the only extra neighbour of a private ray is not joined to a high ray -/
  no_target : ∀ v w, mul G v = 1 → extraDeg G v = 1 → Extra G v w → ¬G.Adj w x ∧ ¬G.Adj w y
  load_one : ∀ v, load G v + mul G v ≤ 7
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- Rule B with the count `G(B) = 11 + Z - ∑ k`, `Z = ∑ r - 3` -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v

/-- **A form**: the rules hold and there is no colouring. -/
structure Form (m : ℕ) : Prop where
  rules : Rules G place l x y m
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)

end

/-- There is no form with the number `m`. -/
def NoForm (m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V), ¬Form G place l x y m

/-- **The computer search of 056v** (`double_pole.py` with `double_pole.cpp`; 58,860 initial graphs, 50,851,511 nodes, no open leaf):
there is no form.  This is a statement about finite graphs with real numbers; the numbers occur only in linear equations and
comparisons (047d). -/
def DoubleSearch : Prop := NoForm 15

end TwoHighStars
