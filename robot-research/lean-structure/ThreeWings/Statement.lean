import ActiveProblem.Statement
import OneLowPair.Statement

/-!
# Three ordinary mates of a threefold ray in three different bases: definitions (math-model 056ad)

Definitions only.  Theorems: `Main.lean`; more general forms: `General.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles; `GraphUncolourable G T`: no independent set of the graph meets every triple of `T`; `pos q i`: the sign of the product of the two coordinates
other than `i` in the octant `q`.
From `TwoThreefold` (056n), for a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `Together G v w`: a common
base; `load G v`: `k(v)`, the sum of `r - 1` over the mates and of `r` over the extra neighbours; `free G v`: the bases without a neighbour of `v` (and
without `v`), "untouched at `v`", their number is `t(v)`; `Twelve x`: `IsKS x`, every ray needed, at most thirty rays, exactly twelve bases; `Place`: on the
axis `i`, in the coordinate plane `i` with a sign, or interior in an octant; `Placed G place p l`: everything that the geometry of a frame `p 0, p 1, p 2` of
rays gives (places of neighbours, no ring of four, the order rules of 047d for the logarithms `l`); `Unpaired`, `sides`, `weight`, `Groups` (051l).
From `CommonMate` (056y): `Mate`, `Extra`: at a right angle and in a / in no common base; `extraDeg G v`: `m(v)`; `Act G x v`: `v` is not `x` and not at a
right angle to it; `both G v z`: the number `a` of 056y, how many of `v`, `z` are mates of their common neighbour (0 if there is none).
From `TwoHighStars` (056v): `sharedMates G v`: `z(v)`, the mates of `v` in at least two bases; `sideRays G B v`: the neighbours of `v` outside `B` that are
extra or in two bases; `needB`: the table of Rule B; `AtMostOne`, `Interiors m`.  From `ActiveProblem`: `NoExtraThreeTwo` (056z).

`p 0`, `p 1`, `p 2` are the rays `X`, `Y`, `Z` of the text, and the planes `0, 1, 2` are its planes `H₁, H₂, H₃`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays needB)

namespace ThreeWings

open Place

/-! ### 1. The situation -/

/-- `t` is a base through `o` with a ray in exactly two bases. -/
def Winged {V : Type} [Fintype V] (G : SimpleGraph V) (o : V) (t : Finset V) : Prop := t ∈ bases G ∧ o ∈ t ∧ ∃ y ∈ t, mul G y = 2

/-- **The situation of the text**, for `H` wings with an ordinary mate (`H = 3` in the theorem): a ray-critical uncolourable family of 29 or 30 rays with
exactly twelve bases; `o` (the ray `X`) is in three of them and every other ray in one or two; every neighbour of `o` in two bases is a mate; no base at `o`
contains two of them; there are `H` of them. -/
structure Star {V : Type} [Fintype V] (x : V → E) (o : V) (H : ℕ) : Prop where
  twelve : Twelve x
  order : 29 ≤ Fintype.card V
  three : mul (orthGraph x) o = 3
  others : ∀ v, v ≠ o → mul (orthGraph x) v ≤ 2
  mates : ∀ y, (orthGraph x).Adj o y → mul (orthGraph x) y = 2 → Together (orthGraph x) o y
  single : ∀ t ∈ bases (orthGraph x), o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul (orthGraph x) y = 2 → mul (orthGraph x) z = 2 → y = z
  count : sharedMates (orthGraph x) o = H

/-! ### 2. The finite problem -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- The number of sides of label `i` whose plane ray has the sign `s`. -/
noncomputable def signed (i : Fin 3) (s : Bool) : ℕ := ((sides G place p i).filter fun t => ∃ v ∈ t, place v = plane i s).card

/-- A *pair context*: a base without `p 0 = X` that contains a neighbour of `X`. -/
def PairContext (t : Finset V) : Prop := t ∈ bases G ∧ p 0 ∉ t ∧ ∃ h ∈ t, G.Adj (p 0) h

/-- **The rules**: everything that `mate_projection.py` and its search use about the frame `(X, Y, Z)`, except "no colouring".  `H` is the number of
ordinary mates of `X`, `m` the number of interior rays that is granted (15 in the program).  No field speaks of vectors. -/
structure Rules (H m : ℕ) : Prop where
  /-- the frame, the places, no ring of four, the order rules -/
  placed : Placed G place p l
  order : 29 ≤ Fintype.card V ∧ Fintype.card V ≤ 30
  twelve : (bases G).card = 12
  /-- `X` is in three bases, `Y` in two, `Z` in one -/
  frame : mul G (p 0) = 3 ∧ mul G (p 1) = 2 ∧ mul G (p 2) = 1
  others : ∀ v, v ≠ p 0 → 1 ≤ mul G v ∧ mul G v ≤ 2
  /-- every neighbour of `X` in two bases is a mate of `X` (056z) -/
  mates : ∀ y, G.Adj (p 0) y → mul G y = 2 → Together G (p 0) y
  /-- at most one of them in each base at `X`, `H` in all -/
  single : ∀ t ∈ bases G, p 0 ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul G y = 2 → mul G z = 2 → y = z
  count : sharedMates G (p 0) = H
  /-- section 1, the choice of the wing: `k(Y') + k(Z') ≤ k(Y) + k(Z)` -/
  best : ∀ t, Winged G (p 0) t → ∑ v ∈ t, load G v ≤ ∑ i, load G (p i)
  /-- 047f in the frame, and 047f in the frame of any base: the sum of the degrees is at most `N + 3 - m` -/
  interiors : m ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + m ≤ Fintype.card V + 3
  /-- 024d: at least five bases are untouched at every ray -/
  free_five : ∀ v, 5 ≤ (free G v).card
  /-- 051l: the groups in the three planes -/
  groups : ∀ i, Groups G place p i
  /-- 051l: two octant weights of a pair of plane rays differ by at most `t - 4` -/
  spread : ∀ i h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q + 4 ≤ weight G place (p i) h h' q' + (free G (p i)).card
  /-- 051l for the pair of the two other axes: half the cyclic variation of the four numbers of signed sides is at most `t - 4` -/
  axes : ∀ i : Fin 3, ∑ s, ∑ s', |(signed G place p (i + 1) s : ℤ) - signed G place p (i + 2) s'| ≤ 2 * ((free G (p i)).card - 4)
  /-- 051l: if five bases are untouched, at most two rays occur twice in them -/
  five : ∀ v, (free G v).card = 5 → (Finset.univ.filter fun u => 2 ≤ ((free G v).filter fun t => u ∈ t).card).card ≤ 2
  /-- criticality: private rays, and rays with at most one shared mate, have an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  high_extra : 2 ≤ extraDeg G (p 0) + sharedMates G (p 0)
  /-- 056v: the only extra neighbour of a private ray is not a neighbour of `X` -/
  no_target : ∀ v w, mul G v = 1 → extraDeg G v = 1 → Extra G v w → ¬G.Adj w (p 0)
  /-- section 2, last item: of two private extra neighbours of `X` one has a further extra neighbour -/
  one_source : ∀ h h', Extra G (p 0) h → Extra G (p 0) h' → h ≠ h' → mul G h = 1 → mul G h' = 1 → 2 ≤ extraDeg G h ∨ 2 ≤ extraDeg G h'
  /-- 056aa: an active private ray has an active extra neighbour -/
  private_active : ∀ v, Act G (p 0) v → mul G v = 1 → ∃ w, Act G (p 0) w ∧ Extra G v w
  /-- 056z, section 2: so has an active ray in two bases, if all other active rays of one of them are private -/
  ordinary_active : ∀ v, Act G (p 0) v → mul G v = 2 → ∀ t ∈ bases G, v ∈ t → (∀ w ∈ t, w ≠ v → Act G (p 0) w → mul G w = 1) →
    ∃ w, Act G (p 0) w ∧ Extra G v w
  load_one : ∀ v, load G v + mul G v ≤ 7
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- 056y: `r(v) + r(z) + max(k(v), k(z)) ≤ 8 + a` for `v`, `z` not at a right angle -/
  load_far : ∀ v z, Act G v z → mul G v + mul G z + max (load G v) (load G z) ≤ 8 + both G v z
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v
  /-- 056ab: of two pair contexts, at most one has an active ray with fewer than two side rays -/
  low_pair : ∀ t t', PairContext G p t → PairContext G p t' → t ≠ t' → ∀ u ∈ t, ∀ v ∈ t', Act G (p 0) u → Act G (p 0) v →
    2 ≤ sideRays G t u ∨ 2 ≤ sideRays G t' v

/-- **A form**: the rules hold and there is no colouring. -/
structure Form (H m : ℕ) : Prop where
  rules : Rules G place p l H m
  uncolourable : GraphUncolourable G (bases G)

end

/-- There is no form with `H` ordinary mates of `X` and at least `m` interior rays. -/
def NoForm (H m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Form G place p l H m

/-- **The computer search of 056ad** (`mate_projection.py`, `H = 3`; 10,384 + 983 initial graphs, 98,958,510 + 280,932,875 nodes, no open leaf): there is no
form.  A statement about finite graphs with real numbers; the numbers occur only in linear equations and comparisons (047d). -/
def WingSearch : Prop := NoForm 3 15

/-! ### 3. The theorem -/

/-- **The theorem of 056ad**: in a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases, a ray `o` in three bases does not have exactly
one mate in two bases in each of the three. -/
def NotThreeWings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → 29 ≤ Fintype.card V → ∀ o, mul (orthGraph x) o = 3 →
    ¬∀ t ∈ bases (orthGraph x), o ∈ t → ∃! y, y ∈ t ∧ mul (orthGraph x) y = 2

end ThreeWings
