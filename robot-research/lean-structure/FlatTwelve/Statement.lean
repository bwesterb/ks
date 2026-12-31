import ThreeWings.Statement
import SixUntouched.Statement
import NineTransfer.Statement

/-!
# Twelve bases on 29 rays: every ray is in at most two of them: definitions (math-model 056af and 056ag)

Definitions only.  Theorems: `Main.lean`; more general forms: `General.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles; `Twelve x`: `IsKS x`, every ray needed, at most thirty rays, exactly twelve bases.  For a finite graph `G`: `bases G`: ALL triangles;
`mul G v`: the number `r(v)` of bases through `v`; `Together G v w`: a common base; `Extra G v w`: joined, but in no common base; `extraDeg G v`: the number of
extra neighbours; `sharedMates G v`: the mates of `v` in two or more bases; `load G v`: `k(v)`, the sum of `r - 1` over the mates and of `r` over the extra
neighbours; `free G v`: the bases without a neighbour of `v` (and without `v`); `Act G x v`: `v` is not `x` and not joined to it; `Winged G o t`: `t` is a base
through `o` with a ray in exactly two bases; `Star x o H` (`ThreeWings`): the situation, with `H` ordinary mates of `o`.  `Placed`, `Groups`, `signed`, `needB`,
`PairContext` and so on are those of `ThreeWings.Rules`, the finite problem of 056ad, from which `Rules` below differs in the fields marked NEW.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates sideRays needB)
open ThreeWings (Winged PairContext signed)

namespace FlatTwelve

open Place

/-! ### 1. The theorems -/

/-- **The theorem of 056af**: a ray-critical uncolourable family of 29 rays with exactly twelve bases; the ray `o` is in three of them and has exactly two mates in
two bases, not on one base.  Then `o` has no extra neighbour: every ray at a right angle to `o` is in a common base with it. -/
def NoExtraNeighbour : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → Fintype.card V = 29 → ∀ o, mul (orthGraph x) o = 3 → sharedMates (orthGraph x) o = 2 →
    (∀ t ∈ bases (orthGraph x), o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul (orthGraph x) y = 2 → mul (orthGraph x) z = 2 → y = z) →
      ∀ w, ¬Extra (orthGraph x) o w

/-- **The theorem of 056ag**: a ray-critical uncolourable family of 29 rays with exactly twelve bases: every ray is in one or two of them, and exactly seven
rays are in two. -/
def Flat : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → Fintype.card V = 29 →
    (∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2) ∧ (Finset.univ.filter fun v => mul (orthGraph x) v = 2).card = 7

/-! ### 2. The finite problem -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- **The number `d` of a wing `t` at `o`** (056af, section 1): the rays in two bases that are not joined to `o`, but are joined to a ray of `t`. -/
noncomputable def support (o : V) (t : Finset V) : ℕ := (Finset.univ.filter fun v => Act G o v ∧ mul G v = 2 ∧ ∃ y ∈ t, G.Adj v y).card

/-- **The rules** of `ordinary_mates.py b N H` about the frame `(X, Y, Z) = (p 0, p 1, p 2)`, except "no colouring": `N` rays, `H` ordinary mates of `X`,
`k(X) = b`, and `m` interior rays (15 in the program).  No field speaks of vectors. -/
structure Rules (N H b m : ℕ) : Prop where
  /-- the frame, the places, no ring of four, the order rules of 047d -/
  placed : Placed G place p l
  order : Fintype.card V = N
  twelve : (bases G).card = 12
  /-- `X` is in three bases, `Y` in two, `Z` in one -/
  frame : mul G (p 0) = 3 ∧ mul G (p 1) = 2 ∧ mul G (p 2) = 1
  others : ∀ v, v ≠ p 0 → 1 ≤ mul G v ∧ mul G v ≤ 2
  /-- every neighbour of `X` in two bases is a mate of `X` (056z) -/
  mates : ∀ y, G.Adj (p 0) y → mul G y = 2 → Together G (p 0) y
  /-- at most one of them in each base at `X`, `H` in all -/
  single : ∀ t ∈ bases G, p 0 ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul G y = 2 → mul G z = 2 → y = z
  count : sharedMates G (p 0) = H
  /-- NEW: the number `b` of sides relative to `X` -/
  sides_at : load G (p 0) = b
  /-- NEW, 056af, section 1, the choice of the wing: `d` is largest at the wing `(X, Y, Z)`, -/
  widest : ∀ t, Winged G (p 0) t → support G (p 0) t ≤ support G (p 0) (Finset.univ.image p)
  /-- NEW: and among the wings with this `d` the sum `k(Y) + k(Z)` is largest -/
  best : ∀ t, Winged G (p 0) t → support G (p 0) t = support G (p 0) (Finset.univ.image p) → ∑ v ∈ t, load G v ≤ ∑ i, load G (p i)
  /-- 047f in the frame, and 047f in the frame of any base: the sum of the degrees is at most `N + 3 - m` -/
  interiors : m ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + m ≤ Fintype.card V + 3
  /-- NEW, 057zh: at least six bases are untouched at every ray -/
  free_six : ∀ v, 6 ≤ (free G v).card
  /-- 051l: the groups in the three planes -/
  groups : ∀ i, Groups G place p i
  /-- 051l: two octant weights of a pair of plane rays differ by at most `t - 4` -/
  spread : ∀ i h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q + 4 ≤ weight G place (p i) h h' q' + (free G (p i)).card
  /-- 051l for the pair of the two other axes: half the cyclic variation of the four numbers of signed sides is at most `t - 4` -/
  axes : ∀ i : Fin 3, ∑ s, ∑ s', |(signed G place p (i + 1) s : ℤ) - signed G place p (i + 2) s'| ≤ 2 * ((free G (p i)).card - 4)
  /-- criticality: private rays, and rays with at most one shared mate, have an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  high_extra : 2 ≤ extraDeg G (p 0) + sharedMates G (p 0)
  /-- 056v: the only extra neighbour of a private ray is not a neighbour of `X` -/
  no_target : ∀ v w, mul G v = 1 → extraDeg G v = 1 → Extra G v w → ¬G.Adj w (p 0)
  /-- 056ad, section 2, last item: of two private extra neighbours of `X` one has a further extra neighbour -/
  one_source : ∀ h h', Extra G (p 0) h → Extra G (p 0) h' → h ≠ h' → mul G h = 1 → mul G h' = 1 → 2 ≤ extraDeg G h ∨ 2 ≤ extraDeg G h'
  /-- 056aa: an active private ray has an active extra neighbour -/
  private_active : ∀ v, Act G (p 0) v → mul G v = 1 → ∃ w, Act G (p 0) w ∧ Extra G v w
  /-- 056z, section 2: so has an active ray in two bases, if all other active rays of one of them are private -/
  ordinary_active : ∀ v, Act G (p 0) v → mul G v = 2 → ∀ t ∈ bases G, v ∈ t → (∀ w ∈ t, w ≠ v → Act G (p 0) w → mul G w = 1) →
    ∃ w, Act G (p 0) w ∧ Extra G v w
  /-- NEW: `k(v) ≤ 6 - r(v)` (057zh; 7 in 056ad) -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- 056y: `r(v) + r(z) + max(k(v), k(z)) ≤ 8 + a` for `v`, `z` not at a right angle -/
  load_far : ∀ v z, Act G v z → mul G v + mul G z + max (load G v) (load G z) ≤ 8 + both G v z
  /-- Rule B with its count -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v
  /-- 056ab: of two pair contexts, at most one has an active ray with fewer than two side rays -/
  low_pair : ∀ t t', PairContext G p t → PairContext G p t' → t ≠ t' → ∀ u ∈ t, ∀ v ∈ t', Act G (p 0) u → Act G (p 0) v →
    2 ≤ sideRays G t u ∨ 2 ≤ sideRays G t' v

/-- **A form**: the rules hold and there is no colouring. -/
structure Form (N H b m : ℕ) : Prop where
  rules : Rules G place p l N H b m
  uncolourable : GraphUncolourable G (bases G)

end

/-- There is no form on `N` rays with `H` ordinary mates of `X`, `k(X) = b` and at least `m` interior rays. -/
def NoForm (N H b m : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Form G place p l N H b m

/-- **The computer search of 056af**: `ordinary_mates.py 3 29 2` (63,617 initial graphs, 113,040,380 nodes, no open leaf).  A statement about finite graphs
with real numbers `l`; these occur only in linear equations and comparisons (047d). -/
def ThreeSidesSearch : Prop := NoForm 29 2 3 15

/-- **The computer search of 056ag**: `ordinary_mates.py 2 29 2` (68,693 initial graphs, 206,747,434 nodes, no open leaf). -/
def TwoSidesSearch : Prop := NoForm 29 2 2 15

/-! ### 3. An earlier result without a library of its own -/

/-- **056o** (computer-assisted, not proved here): in a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases there is no base with
multiplicities three, two, two. -/
def NoThreeTwoTwo : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → 29 ≤ Fintype.card V → ∀ t ∈ bases (orthGraph x), ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, b ≠ c →
    mul (orthGraph x) a = 3 → mul (orthGraph x) b = 2 → mul (orthGraph x) c ≠ 2

/-- **The earlier results**, each a named hypothesis; none is proved here.  All but `no322` are literally hypotheses or theorems of other libraries. -/
structure Earlier : Prop where
  /-- 056v: at most one ray in three bases -/
  one_high : TwoHighStars.AtMostOne
  /-- 056o -/
  no322 : NoThreeTwoTwo
  /-- 056z: no extra pair of a ray in three and a ray in two bases -/
  no32 : ActiveProblem.NoExtraThreeTwo
  /-- 057zh for rays: `r(v) + k(v) ≤ T - 6` -/
  six : SixUntouched.LoadBound
  /-- 056ar: the searches of 056bb, 056bd, 056bc, 056be, and 056bm -/
  nine : NineTransfer.Searches
  external : NineTransfer.ExternalNine
  /-- 056ad: the search -/
  wings : ThreeWings.WingSearch
  /-- 047f: at least fifteen interior rays in every frame -/
  interiors : TwoHighStars.Interiors 15
  /-- 057k, which 056ab needs -/
  eight : LastPattern.EightBound

end FlatTwelve
