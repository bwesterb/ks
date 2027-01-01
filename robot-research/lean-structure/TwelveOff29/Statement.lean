import OrdinaryMatching.Statement
import OrdinaryInteriors.Statement

/-!
# At least thirteen bases on 29 covered rays: definitions and statements (math-model 087f, with 087, 087b, 087c, 087d, 087e)

Definitions and statements (as `Prop`s) only.  Theorems: `Graph.lean` (graphs of maximum degree two: pure combinatorics), `Path.lean` (numbering a path, its middle), `Rules.lean` (from rays to forms),
`Neighbours.lean` (090, section 1), `Main.lean`; the finer form of the searches: `StatementForms.lean`, `Forms.lean`, `Lines.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  For a graph `G`: `bases G`: ALL triangles;
`mul G v`: the number of bases through `v`; `Together G v w`: a common base; `Extra G v w`: joined, in no common base (an *extra pair*); `extraDeg`, `sharedMates`: the numbers of extra neighbours, and of mates in
two bases; `load G v`: `k(v)`, the number of bases without `v` that contain a neighbour of `v`; `free G v`: the bases without a neighbour of `v`; `FlatFits.baseGraph T`: **the graph of bases**: the triples of `T`,
joined if they share a ray.  A ray is *private* if it is in one base, *ordinary* if it is in two.  `Placed G place p l`: what the geometry gives about the frame `p 0, p 1, p 2` of three rays: every ray is an axis, in
the coordinate plane `i` with a sign (`plane i s`) or interior in an octant (`inner q`), and real numbers `l i v` that occur only in linear equations and comparisons (047d); `sides G place p i`: the bases without
an axis and with a ray of the plane `i`; `Groups` (051l), `weight`, `signed`, `needB` (Rule B): see `TwoThreefold`, `ThreeWings`, `TwoHighStars`.  `OrdinaryMatching.Covered x`: **29 rays, `IsKS x`, exactly twelve
bases, every ray in a base**.  The axes are numbered 0, 1, 2 here and 1, 2, 3 in the text.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates needB)
open ThreeWings (signed)
open OrdinaryMatching (Covered)

namespace TwelveOff29

open Place

/-! ### 1. The theorems -/

/-- **The theorem of 087f, first form**: no uncolourable family of 29 rays is covered by exactly twelve bases.  ALL right angles and ALL bases of the family count. -/
def NoTwelve : Prop := ∀ {V : Type} [Fintype V] (x : V → E), ¬Covered x

/-- **The theorem of 087f**: an uncolourable family of 29 different rays, each in a base, has at least thirteen bases. -/
def AtLeast13 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → (∀ v, ∃ t ∈ bases (orthGraph x), v ∈ t) → 13 ≤ (bases (orthGraph x)).card

/-- **The theorem of 087d, its first half**: at most three of the twelve bases contain a ray on one of three directions at right angles (the directions need not be rays), so nine contain none. -/
def NineOff : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Covered x → ∀ e : Fin 3 → E, Orthonormal ℝ e →
    9 ≤ ((bases (orthGraph x)).filter fun t => ∀ v ∈ t, ∀ i, ¬SixResidual.OnLine x (e i) v).card

/-! ### 2. Graphs of maximum degree two -/

section
variable {B : Type} [Fintype B] (H : SimpleGraph B)

/-- The number of vertices of a component. -/
noncomputable def size (C : H.ConnectedComponent) : ℕ := (Finset.univ.filter fun b => H.connectedComponentMk b = C).card

/-- All vertices of the component have degree two: with maximum degree two it is a *ring* (a cycle); every other component is a *path*. -/
def Closed (C : H.ConnectedComponent) : Prop := ∀ b, H.connectedComponentMk b = C → H.degree b = 2

/-- The lengths of the rings, and the numbers of vertices of the paths (a single vertex is a path). -/
noncomputable def rings : Multiset ℕ := (Finset.univ.filter fun C => Closed H C).val.map (size H)
noncomputable def paths : Multiset ℕ := (Finset.univ.filter fun C => ¬Closed H C).val.map (size H)

/-- **The pattern**: maximum degree two, rings of the lengths `R`, paths of the orders `P`. -/
structure Pattern (R P : Multiset ℕ) : Prop where
  two : ∀ b, H.degree b ≤ 2
  rings : rings H = R
  paths : paths H = P

/-- **The seventeen patterns**: lines 5, 6, 8, 17 of `flat12.txt`, and the thirteen partitions of twelve into five parts: lines 24, 25, 26, 32, 30, 31, 33, 40, 41, 44, 45, 49, 53. -/
def patterns : List (Multiset ℕ × Multiset ℕ) := [
  ({5}, {3, 1, 1, 1, 1}), ({5}, {2, 2, 1, 1, 1}), ({6}, {2, 1, 1, 1, 1}), ({7}, {1, 1, 1, 1, 1}),
  (0, {8, 1, 1, 1, 1}), (0, {7, 2, 1, 1, 1}), (0, {6, 3, 1, 1, 1}), (0, {6, 2, 2, 1, 1}), (0, {5, 4, 1, 1, 1}), (0, {5, 3, 2, 1, 1}), (0, {5, 2, 2, 2, 1}),
  (0, {4, 4, 2, 1, 1}), (0, {4, 3, 3, 1, 1}), (0, {4, 3, 2, 2, 1}), (0, {4, 2, 2, 2, 2}), (0, {3, 3, 3, 2, 1}), (0, {3, 3, 2, 2, 2})]

/-- `f` numbers the vertices of a path component in their order. -/
structure Numbers (n : ℕ) (f : Fin n → B) : Prop where
  inj : Function.Injective f
  adj : ∀ i j, H.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  closed : ∀ i b, H.Adj (f i) b → ∃ j, f j = b

/-- The component is a longest one. -/
structure Longest (n : ℕ) (f : Fin n → B) : Prop extends Numbers H n f where
  most : ∀ C, size H C ≤ n

/-- **`F` is a middle vertex of a longest path.**  (For even `n` both middle vertices qualify, since a path can be numbered from both ends.) -/
def Middle (F : B) : Prop := ∃ (n : ℕ) (f : Fin n → B) (h : n / 2 < n), Longest H n f ∧ f ⟨n / 2, h⟩ = F

end

/-! ### 3. The finite problems -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- **The repair test** of 087, section 2: for every octant `q` and plane `i` some interior triple or side at the plane `i` has no ray in this octant. -/
def Repair : Prop := ∀ (q : Fin 4) (i : Fin 3), ∃ t ∈ bases G, (∀ v ∈ t, ∀ j, place v ≠ axis j) ∧ (∀ v ∈ t, place v ≠ inner q) ∧ ∀ v ∈ t, ∀ j s, place v = plane j s → j = i

/-- **No extra pair of two ordinary rays** (066j). -/
def NoPair : Prop := ∀ v w, Extra G v w → mul G v = 2 → mul G w ≠ 2

/-- 066i, as the programs use it: in an extra pair of ordinary rays both have `k ≤ 3`.  (So a free normal at an axis with two ordinary mates is private.) -/
def SmallPair : Prop := ∀ v w, Extra G v w → mul G v = 2 → mul G w = 2 → load G v ≤ 3 ∧ load G w ≤ 3

/-- 047f in the frame: at least fifteen interior rays. -/
def Fifteen : Prop := 15 ≤ (Finset.univ.filter fun v => ∃ q, place v = inner q).card

/-- **The rules for a base of three ordinary rays** (`stars.py k`, 087d, section 2), except "no colouring": those of `ordinary_frame.py` (056av) for 29 rays and `k` ordinary interiors, and the new ones. -/
structure StarRules (k : ℕ) : Prop extends OrdinaryInteriors.Rules G place p l 29 k where
  repair : Repair G place
  interiors : Fifteen place
  /-- 066e, section 1 -/
  two_extra : ∀ v, mul G v = 2 → sharedMates G v = 0 → 2 ≤ extraDeg G v
  small : SmallPair G

/-- **The rules for a base `p 0, p 1, p 2` with two ordinary rays `p 0`, `p 1`** (`chains.py`, `rooted.py`; 087, sections 1 to 3), except "no colouring" and the position of the base in the graph of bases.  No field
speaks of vectors.  The names are those of `OrdinaryInteriors.Rules`. -/
structure Rules : Prop where
  /-- the frame, the places, no ring of four, the order rules of 047d -/
  placed : Placed G place p l
  order : Fintype.card V = 29
  twelve : (bases G).card = 12
  frame : mul G (p 0) = 2 ∧ mul G (p 1) = 2 ∧ mul G (p 2) = 1
  others : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 2
  /-- 087, section 1: `1 ≤ sᵢ ≤ 3` -/
  sides_one_three : ∀ i, 1 ≤ (sides G place p i).card ∧ (sides G place p i).card ≤ 3
  repair : Repair G place
  /-- 047f: the sum of the degrees on a base is at most `N - 12` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + 12 ≤ 29
  /-- 057zh: at least six bases are untouched at every ray -/
  free_six : ∀ v, 6 ≤ (free G v).card
  /-- 051l: the groups in the three planes; for a normal without a partner this is the bound `5 - sᵢ` -/
  groups : ∀ i, Groups G place p i
  /-- 051l: two octant weights of a pair of plane rays differ by at most `t - 4` -/
  spread : ∀ i h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q + 4 ≤ weight G place (p i) h h' q' + (free G (p i)).card
  /-- 051l for the pair of the two other axes -/
  axes : ∀ i : Fin 3, ∑ s, ∑ s', |(signed G place p (i + 1) s : ℤ) - signed G place p (i + 2) s'| ≤ 2 * ((free G (p i)).card - 4)
  /-- 046f, section 1 -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 066e, section 1 -/
  two_extra : ∀ v, mul G v = 2 → sharedMates G v = 0 → 2 ≤ extraDeg G v
  /-- 066i -/
  small : SmallPair G
  /-- 057zh: `k(v) ≤ 6 - r(v)` -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- Rule B with its count (056v, section 4) -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v

/-- The graph of bases of `G`. -/
noncomputable abbrev graph : SimpleGraph {t // t ∈ bases G} := FlatFits.baseGraph (bases G)

/-- **The frame is a base on a ring** (087c): all bases of its component have degree two. -/
def OnRing : Prop := ∃ F : {t // t ∈ bases G}, F.1 = Finset.univ.image p ∧ Closed (graph G) ((graph G).connectedComponentMk F)

/-- **The frame is a middle base of a longest path** of at least three bases (087e, section 1; `components.hpp`); `p 0` is shared with the base before it, `p 1` with the base after it.  If the path has four bases, `p 0` is on
the side of the longer arm, as in 087b. -/
def OnPath : Prop := ∃ (n : ℕ) (f : Fin n → {t // t ∈ bases G}) (h₀ : n / 2 - 1 < n) (h₁ : n / 2 < n) (h₂ : n / 2 + 1 < n), 3 ≤ n ∧ Longest (graph G) n f ∧
  (f ⟨n / 2, h₁⟩).1 = Finset.univ.image p ∧ p 0 ∈ (f ⟨n / 2 - 1, h₀⟩).1 ∧ p 1 ∈ (f ⟨n / 2 + 1, h₂⟩).1

/-- The neighbours of the selection `S` that lie in a base without a ray of `S` (`H` in 090, section 1). -/
noncomputable def surviving (S : Finset V) : Finset V := Finset.univ.filter fun y => (∃ u ∈ S, G.Adj u y) ∧ ∃ t ∈ bases G, y ∈ t ∧ Disjoint t S

/-- **Test 2 of 087e, section 2** (`matching.hpp`; from 090, section 1). -/
structure Rows : Prop where
  /-- for at least two ordinary rays, no two in a common base: three surviving neighbours, -/
  three : ∀ S : Finset V, (∀ v ∈ S, mul G v = 2) → (∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together G v w) → 2 ≤ S.card → 3 ≤ (surviving G S).card
  /-- and they do not all come from one of the selected rays -/
  origins : ∀ S : Finset V, (∀ v ∈ S, mul G v = 2) → (∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬Together G v w) → 2 ≤ S.card → ∀ z ∈ S, ∃ u ∈ S, u ≠ z ∧ ∃ y ∈ surviving G S, G.Adj u y

/-- **The two additional tests of 087e, section 2** (`--matching`; `strongest.py`, `equivalent.hpp`, `matching.hpp`). -/
structure Matching : Prop extends Rows G where
  /-- test 1: the sum of `k` on the frame is largest among the middle bases of all longest paths -/
  best : ∀ F : {t // t ∈ bases G}, Middle (graph G) F → ∑ v ∈ F.1, load G v ≤ ∑ i, load G (p i)

end

/-- There is no form with a base of three ordinary rays and `k` ordinary interiors. -/
def NoStar (k : ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), StarRules G place p l k → ¬GraphUncolourable G (bases G)

/-- The same with no extra pair of ordinary rays. -/
def NoStarTight (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), StarRules G place p l k → NoPair G → ¬GraphUncolourable G (bases G)

/-- There is no form with the pattern `R`, `P` and the frame on a ring. -/
def NoRing (R P : Multiset ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ),
  Rules G place p l → OnRing G p → Pattern (graph G) R P → ¬GraphUncolourable G (bases G)

/-- There is no form with paths of the orders `P`, rooted at a middle base of a longest path. -/
def NoPath (P : Multiset ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ),
  Rules G place p l → OnPath G p → Pattern (graph G) 0 P → ¬GraphUncolourable G (bases G)

/-- The same with fifteen interior rays and no extra pair of ordinary rays. -/
def NoPathTight (P : Multiset ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ),
  Rules G place p l → OnPath G p → Pattern (graph G) 0 P → NoPair G → Fifteen place → ¬GraphUncolourable G (bases G)

/-- The same with no extra pair of ordinary rays and the two additional tests (without the fifteen). -/
def NoPathMatching (P : Multiset ℕ) : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ),
  Rules G place p l → OnPath G p → Pattern (graph G) 0 P → NoPair G → Matching G p → ¬GraphUncolourable G (bases G)

/-- **The eighteen computer searches**, one field for each run: statements about finite graphs with real numbers `l`, which occur only in linear equations and comparisons (047d).  (Forms at the start; nodes; no open leaf in
any run.)  Line 45 (`4,2,2,2,2`; 65,759; 63,618) is NOT here: it is proved by hand from 066j. -/
structure Searches : Prop where
  /-- 087d, `stars.py 3`: 268,168; 851,437,415 -/
  star3 : NoStar 3
  /-- 087d, `stars.py 4`: 434,711; 585,570,115 -/
  star4 : NoStarTight 4
  /-- 087c, `chains.py 5`: 22,427; 334,626,297 -/
  line5 : NoRing {5} {3, 1, 1, 1, 1}
  /-- 087c, `chains.py 6`: 33,059; 196,675,877 -/
  line6 : NoRing {5} {2, 2, 1, 1, 1}
  /-- 087c, `chains.py 8`: 19,275; 112,661,729 -/
  line8 : NoRing {6} {2, 1, 1, 1, 1}
  /-- 087c, `chains.py 17`: 6,327; 114,639,919 -/
  line17 : NoRing {7} {1, 1, 1, 1, 1}
  /-- 087e, `chains.py 24`: 74,088; 668,191,505 -/
  line24 : NoPath {8, 1, 1, 1, 1}
  /-- 087e, `chains.py 25 --matching`: 99,751; 507,348,680 -/
  line25 : NoPathMatching {7, 2, 1, 1, 1}
  /-- 087e, `chains.py 26 --matching`: 165,067; 423,249,244 -/
  line26 : NoPathMatching {6, 3, 1, 1, 1}
  /-- 087f, `chains.py 30`: 72,131; 361,446,820 -/
  line30 : NoPath {5, 4, 1, 1, 1}
  /-- 087f, `chains.py 31 --matching`: 158,334; 382,079,186 -/
  line31 : NoPathMatching {5, 3, 2, 1, 1}
  /-- 087e, `chains.py 32 --matching`: 190,770; 144,708,387 -/
  line32 : NoPathMatching {6, 2, 2, 1, 1}
  /-- 087, `rooted.py 33`: 42,809; 93,775,472 -/
  line33 : NoPath {5, 2, 2, 2, 1}
  /-- 087e, `chains.py 40`: 1,205,820; 361,004,601 -/
  line40 : NoPathTight {4, 4, 2, 1, 1}
  /-- 087b, `rooted.py 41`: 575,070; 553,567,079 -/
  line41 : NoPath {4, 3, 3, 1, 1}
  /-- 087e, `chains.py 44`: 926,676; 155,038,448 -/
  line44 : NoPathTight {4, 3, 2, 2, 1}
  /-- 087e, `chains.py 49`: 1,743,094; 249,223,097 -/
  line49 : NoPathTight {3, 3, 3, 2, 1}
  /-- 087e, `chains.py 53`: 491,220; 20,839,512 -/
  line53 : NoPathTight {3, 3, 2, 2, 2}

/-! ### 4. Earlier results -/

/-- **066j** (computer-assisted: `ordinary_link.py small`, 1,198,817 records, 317,190,505 nodes; not proved here): an uncolourable family of 29 rays covered by exactly twelve bases has no extra pair of two ordinary rays. -/
def NoOrdinaryExtra : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Covered x → NoPair (orthGraph x)

/-- **The earlier results**, each literally a hypothesis or a theorem of another library, except `private_end`. -/
structure Earlier : Prop where
  /-- 056x (at least twelve bases), 056ag (every ray in one or two bases), 047f, 057zh, 056bq -/
  basic : OrdinaryMatching.Earlier
  /-- 066i -/
  small_ends : OrdinaryMatching.OrdinaryMatching
  /-- 066j -/
  private_end : NoOrdinaryExtra
  /-- 056av: at least three ordinary rays are at a right angle to none of the rays of a base of three ordinary rays -/
  three : OrdinaryInteriors.Three

/-- **Everything that is assumed, as far down as the libraries go**: for each item the searches and earlier results from which a library proves it. -/
structure Deep : Prop where
  /-- 056x: the earlier results and the searches of 056k, 056l, 056m -/
  twelve : TwelveThroughThirty.Earlier
  path : TwelveThroughThirty.PathSearch
  edge : TwelveThroughThirty.EdgeSearch
  threes : TwelveThroughThirty.ThreeSearch
  /-- 056ag: the earlier results (among them 047f and 057zh) and the searches of 056af, 056ag -/
  flat : FlatTwelve.Earlier
  sides3 : FlatTwelve.ThreeSidesSearch
  sides2 : FlatTwelve.TwoSidesSearch
  /-- 056bq -/
  forcing : HigherCounts.TenForcing
  /-- 066g, 066i: the searches -/
  pair : OrdinaryMatching.PairSearch
  link : OrdinaryMatching.LinkSearch
  /-- 066j -/
  private_end : NoOrdinaryExtra
  /-- 056av: the thirteen searches -/
  ordinary : OrdinaryInteriors.Searches

end TwelveOff29
