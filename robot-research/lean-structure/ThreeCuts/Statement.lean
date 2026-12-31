import TwoHighStars.Statement
import NineTransfer.Statement

/-!
# Two cuts at a fourfold ray with thirteen bases: definitions (math-model 056as)

Only definitions.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles; `Needed G v`: without the vertex `v` and the triangles through it the graph has a colouring; `GraphUncolourable G T`: no independent set of
the graph meets every triple of `T`.  For a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `Together G v w`: a
common base; `load G v`: the number `k(v)`; `Extra G v w`: joined, in no common base; `extraDeg G v`: the number of such `w`; `Act G X v`: `v` is not `X` and
not joined to `X` (*active*); `QuadrantSwitches.untouched x T p`: the bases of `T` without a ray at a right angle to `p`.

From `TwoHighStars` (056v), for an orthonormal frame `e 0, e 1, e 2` whose axes need not be rays: `Place`: `axis i`; `plane i s`: in the coordinate plane `i` (at a
right angle to `e i`), on no axis, `s` the sign of its interior neighbours; `inner q`: in the octant `q`; `Geo G place l`: all conditions that the geometry
gives, with `l i u = log |u (i+1) / u (i+2)|`; `sides G place i`: bases without an axis and with a ray of the plane `i`; `triples G place`: interior bases.

**The frame of 056as.**  Axis `0` is the fourfold ray `X`, axis `2` the common perpendicular `H` of `X` and the threefold ray `W`, axis `1` the direction `A` in
the plane of `X` and `W` at a right angle to `X`.  (The text counts 1, 2, 3.)  `H` and `A` need not be rays of the family.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides
open CommonMate
open TwoHighStars (Geo sides triples)

namespace ThreeCuts

open Place

/-! ### 1. The theorem -/

/-- **A ray-critical uncolourable family** of at most thirty rays with exactly thirteen bases.  All right angles and all geometric bases count. -/
structure Thirteen {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  critical : ∀ v, Needed (orthGraph x) v
  order : Fintype.card V ≤ 30
  thirteen : (bases (orthGraph x)).card = 13

/-- The **cuts** at `X`: the bases that miss `X` and contain a ray at a right angle to `X`. -/
noncomputable def cuts {V : Type} [Fintype V] (G : SimpleGraph V) (X : V) : Finset (Finset V) :=
  (bases G).filter fun t => X ∉ t ∧ ∃ h ∈ t, G.Adj X h

/-- **The theorem of 056as**: a ray in four of the thirteen bases has at least three cuts. -/
def AtLeastThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Thirteen x → ∀ X, mul (orthGraph x) X = 4 → 3 ≤ (cuts (orthGraph x) X).card

/-! ### 2. Earlier results: only ever hypotheses

Used besides these: `NineTransfer.ExternalNine` (056bm) and `NineTransfer.Searches` (the four searches of 056ar). -/

/-- **057zg, the local result**: at most thirty rays without a colouring; a direction `p` that is not a ray in three or more bases (it may be external) leaves at
least six bases untouched. -/
def SixLow : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ p : E, p ≠ 0 →
    (∀ v, (∃ r : ℝ, x v = r • p) → mul (orthGraph x) v ≤ 2) →
    6 ≤ (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) p).card

/-- **057zh**: the same for every direction.  Literally `SixUntouched.EveryPlane` of the library `SixUntouched`.  It gives `SixLow`. -/
def EveryPlane : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ p : E, p ≠ 0 →
    6 ≤ (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) p).card

/-! ### 3. The four cases of sections 2 and 3 -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X W : V)

/-- The numbers `s₁, s₂, s₃` of sides and the number of interior triples. -/
def Counts (s₁ s₂ s₃ g : ℕ) : Prop :=
  (sides G place 0).card = s₁ ∧ (sides G place 1).card = s₂ ∧ (sides G place 2).card = s₃ ∧ (triples G place).card = g

/-- **Case 0**: neither `H` nor `A` is a ray. -/
structure Case0 : Prop where
  no_a : ∀ v, place v ≠ axis 1
  no_h : ∀ v, place v ≠ axis 2
  counts : Counts G place 2 0 3 4

/-- **Case 1**: `H` is a mate of `X` only, so `A` is a ray; both are private.  Two sides in the plane of `A` have different normals. -/
structure Case1 : Prop where
  axes : ∃ a h, place a = axis 1 ∧ place h = axis 2 ∧ mul G a = 1 ∧ mul G h = 1
  counts : Counts G place 2 1 3 3 ∨ Counts G place 2 2 3 2 ∧ ∀ v s, place v = plane 1 s → mul G v = 1

/-- **Case 2**: `H` is a mate of `X` and of `W`; `A` and the third ray `D` of the base of `H` and `W` are private. -/
structure Case2 : Prop where
  axes : ∃ a h d, place a = axis 1 ∧ place h = axis 2 ∧ {h, W, d} ∈ bases G ∧ mul G a = 1 ∧ mul G h = 2 ∧ mul G d = 1
  counts : Counts G place 1 1 2 4 ∨ Counts G place 1 2 2 3

/-- **Case 3**: `H` is a mate of `W` only; `A` is no ray; `H` and `D` are private. -/
structure Case3 : Prop where
  no_a : ∀ v, place v ≠ axis 1
  axes : ∃ h d, place h = axis 2 ∧ {h, W, d} ∈ bases G ∧ mul G h = 1 ∧ mul G d = 1
  counts : Counts G place 1 0 2 5 ∨ Counts G place 1 1 2 4

/-! ### 4. The finite problem -/

/-- **A form**: a finite graph with a place and three real numbers for every vertex.  No field speaks of vectors; the numbers occur only in linear equations and
comparisons (`Geo`).  The local rules of section 4 are NOT here.  `Shape`: everything except "no colouring". -/
structure Shape : Prop where
  geo : Geo G place l
  pole : place X = axis 0
  second : ∃ s, place W = plane 2 s
  /-- the order `N` and the number `e` of extra neighbours of `X`: (29,0), (30,0), (30,1) -/
  order : Fintype.card V = 29 ∧ extraDeg G X = 0 ∨ Fintype.card V = 30 ∧ extraDeg G X ≤ 1
  thirteen : (bases G).card = 13
  four : mul G X = 4
  three : mul G W = 3
  others : ∀ v, v ≠ X → 1 ≤ mul G v ∧ mul G v ≤ 3
  /-- the two cuts have different horizontal rays: a neighbour of `X` is in at most one of them -/
  once : ∀ h, G.Adj X h → ((cuts G X).filter fun t => h ∈ t).card ≤ 1
  case : Case0 G place ∨ Case1 G place ∨ Case2 G place W ∨ Case3 G place W

/-- A **form**: the shape and "no colouring". -/
structure Form : Prop extends Shape G place l X W where
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)

/-! ### 5. The local rules of section 4 -/

/-- The extra pairs between active rays. -/
def activeExtra : SimpleGraph V where
  Adj a b := Extra G a b ∧ Act G X a ∧ Act G X b
  symm := ⟨fun _ _ h => ⟨⟨h.1.1.symm, fun ⟨t, ht, a, b⟩ => h.1.2 ⟨t, ht, b, a⟩⟩, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

/-- **`k′(v)`**: `k(v)` without the contributions of the rays at a right angle to `X`. -/
noncomputable def activeLoad (v : V) : ℕ := NineTransfer.kF G X (activeExtra G X) v

/-- **The rules of section 4 that `four_three.py` uses besides those of `Form`**, with at least `m` interior rays in every frame (`m = 15`, 047f, in the program). -/
structure LocalRules (m : ℕ) : Prop where
  /-- inequality (1) -/
  load_one : ∀ v, load G v + mul G v ≤ 7
  /-- Rule 2 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 9
  degree : ∀ v, 3 ≤ G.degree v
  /-- one extra neighbour is needed at a ray with at most one shared mate -/
  extra : ∀ v, TwoHighStars.sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 047f at a base; `N - 12` for `m = 15` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + m ≤ Fintype.card V + 3
  /-- Rule B with the count `12 + ∑ (r - 1 - k)` -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + TwoHighStars.needB G t ≤ 9 + ∑ v ∈ t, mul G v
  /-- `t ≥ 6` at the three axes, present or not -/
  free_six : ∀ i, 6 ≤ (TwoHighStars.untouched G place i).card
  groups : ∀ i, TwoHighStars.Groups G place i (TwoHighStars.untouched G place i).card
  /-- the only extra neighbour of a private ray is not joined to `X` -/
  no_target : ∀ v w, mul G v = 1 → extraDeg G v = 1 → Extra G v w → ¬G.Adj w X
  /-- **the two cuts** -/
  cut_sum : ∀ h v w, {h, v, w} ∈ cuts G X → G.Adj X h →
    mul G v + mul G w ≤ 4 ∧ (mul G v + mul G w = 4 → load G v + mul G v ≤ 6 ∧ load G w + mul G w ≤ 6)
  outside : ∀ v, Act G X v → (∀ t ∈ cuts G X, v ∉ t) → load G v + mul G v ≤ 6
  /-- **active counts** -/
  active_one : ∀ v, Act G X v → mul G v + activeLoad G X v ≤ 5 + if ∃ t ∈ cuts G X, v ∈ t then 1 else 0
  active_two : ∀ u v, Extra G u v → Act G X u → Act G X v → activeLoad G X u + activeLoad G X v ≤ 8
  /-- **active blockers** -/
  blocker : ∀ t ∈ bases G, ∀ v ∈ t, Act G X v → ∃ u, Act G X u ∧ G.Adj v u ∧ ∃ s ∈ bases G, Disjoint t s ∧ u ∈ s

end

/-- **The search of 056as without the local rules**: there is no form.  (M234: all 95,829 initial forms close with these rules alone, 8,218,925 nodes.) -/
def CutSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X W : V), ¬Form G place l X W

/-- **The search exactly as in the text** (`four_three.py`, 3,168,876 nodes): there is no form that satisfies the local rules.  This assumes less than `CutSearch`. -/
def CutSearchLocal (m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (X W : V), Form G place l X W → ¬LocalRules G place X m

end ThreeCuts
