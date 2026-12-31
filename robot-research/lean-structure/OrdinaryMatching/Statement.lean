import HigherCounts.Statement
import FlatTwelve.Statement

/-!
# Extra pairs of rays in two bases, twelve bases on 29 rays: definitions and statements (math-model 066i, with 066g)

Definitions and statements (as `Prop`s) only.  Theorems: `Frame.lean` (counting in a frame without its third axis), `Form.lean` (from rays to a form), `Counts.lean` (what the generator of forms uses,
consequences for any graph), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  For a graph `G`: `bases G`: ALL triangles;
`mul G v`: the number of bases through `v`; `Together G v w`: a common base; `Extra G v w` (`Partner`, the same): joined, in no common base; `extraDeg`, `sharedMates`: the numbers of extra neighbours, and of
mates in two bases; `load G v`: `k(v)`; `IsShared G v`: `v` is in two bases (*ordinary*; the others are *private*); `zz`, `mm`, `qq`: the numbers `z`, `m`, `q` of ordinary mates, extra neighbours, ordinary
extra neighbours; `kk = z + m + q`; `numExtra G`: the number `E` of extra pairs.  `TwoHighStars.Geo`: what the geometry of an orthonormal frame gives, the axes need not be rays: every ray is on an axis, in a
coordinate plane `i` with a sign (`plane i s`: at a right angle to the axis `i`, on no axis), or interior in one of four octants (`inner q`); `sides G place i`: the bases without an axis and with a ray of the
plane `i`; `triples`: the bases of three interior rays; `untouched`, `Groups` (051l, projection classes), `needB` (Rule B).  `HighPair`: the theorem of 066g.
The axes are numbered 0, 1, 2 here and 1, 2, 3 in the text.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides
open CommonMate
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups)

namespace OrdinaryMatching

open Place

/-! ### 1. The theorem -/

/-- **The systems of the text**: 29 real rays without a colouring, exactly twelve bases, every ray in a base. -/
structure Covered {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V = 29
  twelve : (bases (orthGraph x)).card = 12
  cover : ∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t

/-- **A small end**: one ordinary mate and no other extra neighbour, or no ordinary mate and just one other extra neighbour, which is private. -/
def SmallEnd {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop :=
  EndPrices.zz G v = 1 ∧ EndPrices.mm G v = 1 ∧ EndPrices.qq G v = 1 ∨ EndPrices.zz G v = 0 ∧ EndPrices.mm G v = 2 ∧ EndPrices.qq G v = 1

/-- **066i**: the extra pairs of ordinary rays form a matching, with small ends. -/
def OrdinaryMatching : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Covered x →
  (∀ v u w, EndPrices.IsShared (orthGraph x) v → EndPrices.IsShared (orthGraph x) u → EndPrices.IsShared (orthGraph x) w → Partner (orthGraph x) v u → Partner (orthGraph x) v w → u = w) ∧
  ∀ v u, EndPrices.IsShared (orthGraph x) v → EndPrices.IsShared (orthGraph x) u → Partner (orthGraph x) v u → SmallEnd (orthGraph x) v ∧ SmallEnd (orthGraph x) u

/-! ### 2. The finite problem -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V)

/-- **The frame**: twelve bases, every ray in one or two; `x`, `y` are in two bases, at a right angle, and are the axes 0 and 1; no ray is on the axis 2. -/
structure Frame : Prop where
  geo : Geo G place l
  twelve : (bases G).card = 12
  flat : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 2
  first : place x = axis 0
  second : place y = axis 1
  absent : ∀ v, place v ≠ axis 2
  two : mul G x = 2 ∧ mul G y = 2

/-- **The rules** of `ordinary_pair.py` (066g) about this frame, except "no colouring"; `s i` is the number of sides at the plane `i`.  No field speaks of vectors. -/
structure Rules (s : Fin 3 → ℕ) : Prop extends Frame G place l x y where
  order : Fintype.card V = 29
  sides_card : ∀ i, (sides G place i).card = s i
  /-- the only rows -/
  row : s = ![1, 2, 0] ∨ s = ![1, 2, 1] ∨ s = ![2, 2, 0]
  /-- all four words occur: every octant is missed by an interior triple -/
  words : ∀ q, ∃ t ∈ bases G, ∀ v ∈ t, ∃ q', place v = inner q' ∧ q' ≠ q
  /-- 051l: the projection classes in the three planes, that of the absent axis too -/
  groups : ∀ i, Groups G place i (untouched G place i).card
  /-- 047f: the sum of the degrees on a base is at most `N - 12` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + 12 ≤ 29
  /-- 046f, section 1 -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 057zh: `k(v) ≤ 6 - r(v)` -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v

/-- **The rules of `ordinary_link.py large`** (066i): those above, and the two of its section 2. -/
structure LinkRules (s : Fin 3 → ℕ) : Prop extends Rules G place l x y s where
  /-- one end has no ordinary mate -/
  bare : sharedMates G x = 0 ∨ sharedMates G y = 0
  /-- 066e, section 1: an ordinary ray without ordinary mates has two extra neighbours -/
  two_extra : ∀ v, mul G v = 2 → sharedMates G v = 0 → 2 ≤ extraDeg G v
  /-- 066g for any other extra pair -/
  high : ∀ v w, Extra G v w → mul G v = 2 → mul G w = 2 → 1 ≤ sharedMates G v → 1 ≤ sharedMates G w → load G v ≤ 3 ∧ load G w ≤ 3

end

/-- **The search of 066g** (`ordinary_pair.py`: 76,861 forms, 272,743,886 nodes, no open leaf), a statement about finite graphs with real numbers `l`, which occur only in linear equations and comparisons (047d):
if both ends have an ordinary mate, the rules allow a choice of one ray in each base without right angles. -/
def PairSearch : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V) (s : Fin 3 → ℕ), Rules G place l x y s →
  1 ≤ sharedMates G x → 1 ≤ sharedMates G y → ¬GraphUncolourable G (bases G)

/-- **The search of 066i** (`ordinary_link.py large`: 606,496 + 334,433 + 104,378 forms, 133,083,469 nodes, no open leaf). -/
def LinkSearch : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (l : Fin 3 → V → ℝ) (x y : V) (s : Fin 3 → ℕ), LinkRules G place l x y s → ¬GraphUncolourable G (bases G)

/-- **The earlier results**, each literally a hypothesis or a theorem of another library; none is proved here. -/
structure Earlier : Prop where
  /-- 056x: at least twelve bases through thirty rays -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 056ag: every ray in one or two bases, exactly seven in two -/
  flat : FlatTwelve.Flat
  /-- 047f: at least fifteen interior rays in every frame -/
  interiors : TwoHighStars.Interiors 15
  /-- 057zh for rays: `r(v) + k(v) ≤ T - 6` -/
  six : SixUntouched.LoadBound
  /-- 056bq: on at most 24 rays with exactly ten bases any ray can be given zero -/
  forcing : HigherCounts.TenForcing

/-! ### 3. Numbers used by the generator of forms -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (x y : V)

/-- A plane ray is **paired** if it is in one of the four bases through `x`, `y`; otherwise *free*. -/
def Paired (v : V) : Prop := Together G x v ∨ Together G y v

/-- The sides whose plane ray is paired; their number is `h` of the text. -/
noncomputable def pairedSides : Finset (Finset V) := (bases G).filter fun t => (∀ v ∈ t, ∀ j, place v ≠ axis j) ∧ ∃ v ∈ t, (∃ i s, place v = plane i s) ∧ Paired G x y v

/-- The free plane rays in two bases, so on two sides; their number is `f` of the text. -/
noncomputable def repeatedFree : Finset V := Finset.univ.filter fun v => mul G v = 2 ∧ (∃ i s, place v = plane i s) ∧ ¬Paired G x y v

/-- The ordinary interior rays. -/
noncomputable def ordinaryInner : Finset V := Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q

end

/-- The graph of the extra pairs of ordinary rays. -/
def ordinaryPairs {V : Type} [Fintype V] (G : SimpleGraph V) : SimpleGraph V where
  Adj v w := Partner G v w ∧ EndPrices.IsShared G v ∧ EndPrices.IsShared G w
  symm := ⟨fun _ _ h => ⟨EndPrices.partner_symm h.1, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => (EndPrices.partner_iff.1 h.1).1.ne rfl⟩

end OrdinaryMatching
