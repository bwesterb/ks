import ThreeCuts.Statement
import NineCover.Statement
import SevenApart30.Statement

/-!
# Four occurrences require more than thirteen bases: definitions (math-model 057zi)

Only definitions.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles.  For a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `Together G v w`: a common base;
`load G v`: the number `k(v)`, the sum of `r - 1` over the mates and of `r` over the extra neighbours of `v`; `Mate`, `Extra`: at a right angle, in a / in no
common base; `extraDeg G v`: the number of extra neighbours (`E` of the text, at `X`); `TwoHighStars.sharedMates G v`: the number of mates in two or more bases
(`H` of the text, at `X`); `Act G X v`: `v` is not `X` and not joined to `X` (*active*); `ThreeCuts.cuts G X`: the bases that miss `X` and contain a neighbour of
`X` (*cuts*); `ThreeCuts.Thirteen x`: a ray-critical uncolourable family of at most thirty rays with exactly thirteen bases.
`Place`, `Geo`, `sides`, `triples`, `untouched`, `Groups`, `needB`: see `TwoHighStars` (056v): places in an orthonormal frame whose axes need not be rays, and all
conditions that the geometry gives, with three real numbers `l i v` for every ray.

The axes and planes 1, 2, 3 of the text are the labels 0, 1, 2 here.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides
open CommonMate
open TwoHighStars (Geo sides triples untouched sharedMates)
open ThreeCuts (Thirteen cuts)

namespace ThirteenThreefold

open Place

/-! ### 1. The theorem -/

/-- **The theorem of 057zi**: in a ray-critical uncolourable family of at most thirty rays with exactly thirteen bases no ray is in four or more bases. -/
def AtMostThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Thirteen x → ∀ X, mul (orthGraph x) X ≤ 3

/-! ### 2. Earlier results: only ever hypotheses

`ThreeCuts.EveryPlane` (057zh); `ThreeCuts.AtLeastThree` (056as); `NineTransfer.ExternalNine` (056bm); `NineTransfer.Searches` (056ar); `SevenApart30.SevenSearch`
(056e); `TwoHighStars.Interiors 15` (047f).  027c, 056y, 057c, 056ac, 056ae (its table), 051l, 047d, 046f, Rule B and the frame lemma are theorems of earlier libraries. -/

/-! ### 3. The five cases of sections 2 and 3 -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X : V)

/-- The numbers `s₁, s₂, s₃` of sides and the number `g` of interior triples. -/
def Counts (s₁ s₂ s₃ g : ℕ) : Prop :=
  (sides G place 0).card = s₁ ∧ (sides G place 1).card = s₂ ∧ (sides G place 2).card = s₃ ∧ (triples G place).card = g

/-- **Case C**: an active `W` in three bases; the common perpendicular `h` of `X` and `W` is a private ray of the base `{h, W, D}`, `D` is private, and the direction in the
plane of `X` and `W` at a right angle to `X` is no ray.  Axes: `X`, (no ray), `h`. -/
structure CaseC (W : V) : Prop where
  second : ∃ s, place W = plane 2 s
  three : mul G W = 3
  no_a : ∀ v, place v ≠ axis 1
  base : ∃ h d, place h = axis 2 ∧ {h, W, d} ∈ bases G ∧ mul G h = 1 ∧ mul G d = 1
  counts : Counts G place 2 0 2 4

/-- **Case D**: the same, but `h` is also in a base `{h, X, A}`; `A` and `D` are private.  Axes: `X`, `A`, `h`. -/
structure CaseD (W : V) : Prop where
  second : ∃ s, place W = plane 2 s
  three : mul G W = 3
  base : ∃ a h d, place a = axis 1 ∧ place h = axis 2 ∧ {h, X, a} ∈ bases G ∧ {h, W, d} ∈ bases G ∧ mul G a = 1 ∧ mul G h = 2 ∧ mul G d = 1
  counts : Counts G place 2 1 2 3 ∨ Counts G place 2 2 2 2

/-- The number of *ordinary active mates* of `v`: mates that are not at a right angle to `X` and lie in exactly two bases. -/
noncomputable def support (v : V) : ℕ := (Finset.univ.filter fun w => Mate G v w ∧ Act G X w ∧ mul G w = 2).card

/-- **What the cases E, F, G have in common**: thirty rays; no extra neighbour of `X`; no active ray in three bases, exactly three in two; the frame is a base
`{X, Y, Z}` for which `r(Y) + r(Z)` is largest among the bases through `X`. -/
structure Flat (Y Z : V) : Prop where
  thirty : Fintype.card V = 30
  no_extra : extraDeg G X = 0
  low : ∀ v, Act G X v → mul G v ≤ 2
  profile : (Finset.univ.filter fun v => Act G X v ∧ mul G v = 2).card = 3
  axis_Y : place Y = axis 1
  axis_Z : place Z = axis 2
  base : {X, Y, Z} ∈ bases G
  best : ∀ t ∈ bases G, X ∈ t → ∑ v ∈ t, mul G v ≤ mul G X + mul G Y + mul G Z

/-- **Case E**: `r(Y) = 3`, `r(Z) = 1`. -/
structure CaseE (Y Z : V) : Prop extends Flat G place X Y Z where
  muls : mul G Y = 3 ∧ mul G Z = 1
  counts : Counts G place 1 1 1 4

/-- **Case F**: `r(Y) = r(Z) = 2`. -/
structure CaseF (Y Z : V) : Prop extends Flat G place X Y Z where
  muls : mul G Y = 2 ∧ mul G Z = 2
  counts : ∃ s₂ ≤ 1, ∃ s₃ ≤ 1, ∃ g, g + s₂ + s₃ = 6 ∧ Counts G place 1 s₂ s₃ g

/-- **Case G**: `r(Y) = 2`, `r(Z) = 1`, and `Y` has the largest number of ordinary active mates among the neighbours of `X` in two bases. -/
structure CaseG (Y Z : V) : Prop extends Flat G place X Y Z where
  muls : mul G Y = 2 ∧ mul G Z = 1
  counts : ∃ s₂, 1 ≤ s₂ ∧ s₂ ≤ 2 ∧ ∃ s₃, 1 ≤ s₃ ∧ s₃ ≤ 2 ∧ ∃ g, g + s₂ + s₃ = 6 ∧ Counts G place 2 s₂ s₃ g
  most : ∀ y, G.Adj X y → mul G y = 2 → support G X y ≤ support G X Y

/-! ### 4. The finite problem -/

/-- **A shape**: a finite graph with a place and three real numbers for every vertex, `X` on the axis 0; sections 1 to 3 of the text.  No field speaks of vectors; the numbers
occur only in linear equations and comparisons (`Geo`). -/
structure Shape : Prop where
  geo : Geo G place l
  pole : place X = axis 0
  thirteen : (bases G).card = 13
  four : mul G X = 4
  others : ∀ v, v ≠ X → 1 ≤ mul G v ∧ mul G v ≤ 3
  three_cuts : (cuts G X).card = 3
  order : Fintype.card V ≤ 30
  /-- `H ≥ 31 - N` -/
  shared : 31 ≤ Fintype.card V + sharedMates G X
  /-- `2 ≤ H + E ≤ 3` -/
  horizontals : 2 ≤ sharedMates G X + extraDeg G X ∧ sharedMates G X + extraDeg G X ≤ 3
  /-- every active ray in three bases is in a cut -/
  high : ∀ v, Act G X v → mul G v = 3 → ∃ t ∈ cuts G X, v ∈ t
  case : (∃ W, CaseC G place W ∨ CaseD G place X W) ∨ ∃ Y Z, CaseE G place X Y Z ∨ CaseF G place X Y Z ∨ CaseG G place X Y Z

/-- **The rules that the search uses besides the shape**: those of sections 5 and 6, NONE of section 4.  (M245 ran the program with all rules of section 4 left out.)
`m` is the least number of interior rays; the program has `m = 15`. -/
structure Rules (m : ℕ) : Prop where
  /-- 047f in the frame -/
  interiors : m ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  /-- 047f in the frame of a base: the sum of the degrees is at most `N + 3 - m` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + m ≤ Fintype.card V + 3
  load_one : ∀ v, load G v + mul G v ≤ 7
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 9
  /-- Rule B with the count `12 + ∑ (r - 1 - k)` -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + TwoHighStars.needB G t ≤ 9 + ∑ v ∈ t, mul G v
  /-- at most one shared mate: an extra neighbour is needed -/
  extra : ∀ v, sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- `t ≥ 6` at the three axes, present or not -/
  free_six : ∀ i, 6 ≤ (untouched G place i).card
  /-- 051l -/
  groups : ∀ i, TwoHighStars.Groups G place i (untouched G place i).card

/-- **A form**: shape, rules, and "no colouring". -/
structure Form (m : ℕ) : Prop where
  shape : Shape G place l X
  rules : Rules G place m
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)

/-! ### 5. The local tests of section 4 -/

/-- `v` has an extra edge to a mate of `X`. -/
def MateContact (v : V) : Prop := ∃ h, Mate G X h ∧ Extra G v h

/-- The *directed contacts* of `v` seen from the base `t`: active neighbours of `v` that occur in a base disjoint from `t`. -/
noncomputable def directed (t : Finset V) (v : V) : Finset V :=
  Finset.univ.filter fun u => Act G X u ∧ G.Adj v u ∧ ∃ s ∈ bases G, Disjoint t s ∧ u ∈ s

/-- A cut is **low** if one of its two active rays has at most one directed contact. -/
noncomputable def lowCuts : Finset (Finset V) :=
  (cuts G X).filter fun t => ∃ v ∈ t, Act G X v ∧ (directed G X t v).card ≤ 1

/-- **The local tests of section 4.**  `ThreeCuts.activeLoad G X v` is `kₐ(v)`. -/
structure LocalTests : Prop where
  active_pair : ∀ u v, Extra G u v → Act G X u → Act G X v → ThreeCuts.activeLoad G X u + ThreeCuts.activeLoad G X v ≤ 8
  active_one : ∀ v, Act G X v → mul G v + ThreeCuts.activeLoad G X v ≤ 5 + if ∃ t ∈ cuts G X, v ∈ t then 1 else 0
  /-- outside the cuts -/
  outside : ∀ v, Act G X v → (∀ t ∈ cuts G X, v ∉ t) → mul G v + load G v ≤ 5 + if MateContact G X v then 1 else 0
  /-- equality in a cut: three conclusions -/
  equality : ∀ h v w, {h, v, w} ∈ cuts G X → G.Adj X h → mul G v + ThreeCuts.activeLoad G X v = 6 →
    ThreeCuts.activeLoad G X w ≤ mul G v + 1 ∧ mul G h = 1 + (if Together G h X then 1 else 0) ∧ mul G v + mul G w ≤ 3
  /-- 056ac -/
  contact : ∀ t ∈ bases G, ∀ v ∈ t, Act G X v → 1 ≤ (directed G X t v).card
  /-- "if `v` has no shared active mate outside `B` then `v` needs an active extra neighbour" -/
  active_extra : ∀ t ∈ bases G, ∀ v ∈ t, Act G X v → (∀ w, Mate G v w → Act G X w → 2 ≤ mul G w → w ∈ t) → ∃ w, Extra G v w ∧ Act G X w
  /-- the only extra neighbour of a private ray is not joined to `X` -/
  no_target : ∀ v w, mul G v = 1 → extraDeg G v = 1 → Extra G v w → ¬G.Adj w X
  one_low : (lowCuts G X).card ≤ 1

end

/-- There is no form with the number `m`. -/
def NoForm (m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X : V), ¬Form G place l X m

/-- **The search of 057zi without the local tests of section 4**: 130,571 frames, 186,687,410 nodes, no open leaf (M245, section 7). -/
def StarSearch : Prop := NoForm 15

/-- **The search of the text**, with the local tests (130,648,957 nodes).  This assumes less than `StarSearch`. -/
def StarSearchLocal : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X : V), Form G place l X 15 → ¬LocalTests G X

end ThirteenThreefold
