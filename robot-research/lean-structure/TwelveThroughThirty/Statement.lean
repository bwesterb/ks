import LastPattern.Main
import SevenApart30.Statement
import ElevenThrough28.Statement
import TwoThreefold.Count

/-!
# Every uncolourable family of at most thirty rays has at least twelve bases (math-model 056x, 056k, 056l, 056m): definitions

Only definitions, no proofs.  From other libraries: `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right
angles; `bases G`: all triangles; `numBases G v`: the number of bases through `v`; a *centre* (`IsShared G v`) is in two bases; `mates`: neighbours in a
common base; `Partner G v w`: a right angle in no base (*extra pair*); `mm`, `zz`, `qq`: the numbers of extra neighbours, of centre mates, of extra neighbours
that are centres, `kk` their sum; `ThreeLoose.numExtra`: the number `E` of extra pairs; `Covered11`: uncolourable, eleven bases, every ray in one or two.
Order: the theorem; the three remaining patterns (`NoPath`, `NoEdge`, `NoThree`); the three finite searches; the earlier results (`Earlier`).
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices
open TwoMoreLines (Covered11 ContactBound)

/-- **The theorem of 056x**: every uncolourable family of at most thirty different rays has at least twelve bases.  ALL right angles and ALL
bases of the family count. -/
def TwelveBases : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → 12 ≤ (bases (orthGraph x)).card

section
variable {V : Type} [Fintype V] (x : V → E)

/-- `u` and `v` lie in a common base. -/
def Joined (u v : V) : Prop := ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t

/-- **Thirty rays covered by exactly eleven bases, the three rays `a`, `b`, `d` in two bases each**, all others in one. -/
structure Centres (a b d : V) : Prop where
  covered : Covered11 x
  rays : Fintype.card V = 30
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d
  shared : ∀ u, IsShared (orthGraph x) u ↔ u = a ∨ u = b ∨ u = d

end

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- **The bases `s` and `t` have no contact**: no common ray and no right angle between them. -/
def Miss (s t : Finset V) : Prop := Disjoint s t ∧ ∀ a ∈ s, ∀ b ∈ t, ¬G.Adj a b

/-- The bases without a contact to `t`. -/
noncomputable def missed (t : Finset V) : Finset (Finset V) := {s ∈ bases G | Miss G t s}

end

open TwoThreefold (Place) in
/-- The ray `h` has an extra neighbour that is interior.  (An interior mate of `h` does not count.) -/
def Further {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (h : V) : Prop := ∃ w q, place w = Place.inner q ∧ Partner G h w

/-- The sign test of 056, section 3: with `s₀, s₁, s₂` sides of the three labels at least so many interior triples are necessary. -/
def least (s₀ s₁ s₂ : ℕ) : ℕ :=
  if s₀ = 0 ∨ s₁ = 0 ∨ s₂ = 0 then 4 else
    if (s₀ = 1 ∧ s₁ = 1) ∨ (s₀ = 1 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 1) then 3 else if s₀ = 1 ∨ s₁ = 1 ∨ s₂ = 1 then 2 else 0

/-- **The price `R` of a centre** with `z` centre mates and `m` extra neighbours, `q` of them centres (040d, section 3; 042c, section 3): the
values that are proved in Lean.  They differ from the tables of 056k and 056l in six entries: `(1,2,0)` 410010 (text 409810), `(1,3,0)`
415550 (413690), `(0,3,0)` 361490 (360510), `(1,1,1)` 325305 (327305), `(2,1,0)` 467630 (457130), `(2,2,0)` 469160 (468360). -/
def price : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 0 => 15750
  | 0, 1, 0 => 172630
  | 0, 1, 1 => 178305
  | 0, 2, 0 => 316260
  | 0, 2, 1 => 319935
  | 0, 2, 2 => 330110
  | 0, 3, 0 => 361490
  | 0, 3, 1 => 385065
  | 0, 4, 0 => 384520
  | 1, 0, 0 => 197149
  | 1, 1, 0 => 313630
  | 1, 1, 1 => 325305
  | 1, 2, 0 => 410010
  | 1, 2, 1 => 432935
  | 1, 3, 0 => 415550
  | 2, 0, 0 => 307000
  | 2, 1, 0 => 467630
  | 2, 1, 1 => 471305
  | 2, 2, 0 => 469160
  | _, _, _ => 0

/-- **056k**: the three centres do not form a path `a - b - d`. -/
def NoPath : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) {a b d : V}, Centres x a b d → Joined x a b → Joined x b d → ¬Joined x a d → False

/-- **056l**: not just one pair of centres in a common base. -/
def NoEdge : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) {a b d : V}, Centres x a b d → Joined x a b → ¬Joined x a d → ¬Joined x b d → False

/-- **056m**: not three separate bow-ties. -/
def NoThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) {a b d : V}, Centres x a b d → ¬Joined x a b → ¬Joined x a d → ¬Joined x b d → False

/-! ### The three searches

A base `p 0, p 1, p 2` of the system is the frame.  `Place`, `Placed`, `Groups`, `sides`, `triples`, `Unpaired` are the definitions of `TwoThreefold`:
`place v` is an axis, a plane with a sign, or an octant; `Placed` lists what the geometry gives for the joined pairs, with three real numbers `l i v`
for every ray that occur only in linear equations and comparisons; `Groups` are the bounds of 051l for the neighbours of the rays of one plane.  A
*form* is a finite graph with such data. -/

section
open TwoThreefold (Place Placed Groups sides triples Unpaired)
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- **What the three programs have in common.**  `mm G v`: the number of extra neighbours of `v`; `zz`, `qq`: of its centre mates and of its extra
neighbours that are centres; `kk = zz + mm + qq`; `numBases G v`: the number of bases through `v`, `IsShared G v`: it is 2. -/
structure Common : Prop where
  placed : Placed G place p l
  /-- the blocking rows: every choice of one ray in each base contains a right angle -/
  uncolourable : GraphUncolourable G (bases G)
  rays : Fintype.card V = 30
  /-- all triangles of the graph are bases: no further base arises in the search -/
  eleven : (bases G).card = 11
  one_or_two : Flat G
  /-- 051l at the three axes -/
  groups : ∀ i, Groups G place p i
  /-- 036 -/
  private_extra : ∀ v, ¬IsShared G v → 1 ≤ mm G v
  /-- 056i, section 1: `k ≤ 5` at a private ray, `k ≤ 4` at a centre, sum at most 7 for an extra pair -/
  k_private : ∀ v, ¬IsShared G v → kk G v ≤ 5
  k_centre : ∀ v, IsShared G v → kk G v ≤ 4
  k_pair : ∀ v w, Partner G v w → kk G v + kk G w ≤ 7

/-- **A form of `thirty.py`** (056k).  The centres are `p 0`, `p 1` and `d` (`a`, `b`, `d` in the text); `{p 1, d, e}` is the base `D`. -/
structure PathForm (d e : V) : Prop extends Common G place p l where
  shared : ∀ u, IsShared G u ↔ u = p 0 ∨ u = p 1 ∨ u = d
  different : d ≠ p 0 ∧ d ≠ p 1
  second : ({p 1, d, e} : Finset V) ∈ bases G
  /-- `g ≤ 2` after the choice of the orientation -/
  few_triples : (triples G place).card ≤ 2
  /-- `1 ≤ sᵢ ≤ 3` -/
  sides_one_three : ∀ i, 1 ≤ (sides G place p i).card ∧ (sides G place p i).card ≤ 3
  marked_one_three : 1 ≤ mm G d ∧ mm G d ≤ 3 ∧ 1 ≤ mm G e ∧ mm G e ≤ 3
  marked_sum : mm G d + mm G e ≤ (sides G place p 0).card + (sides G place p 2).card
  /-- section 3, third item -/
  further : ∀ i h, Unpaired G place i h → Further G place h

/-- **A form of `three.py`** (056m).  The centres are `p 0`, `y`, `z`; no base contains two of them. -/
structure ThreeForm (y z : V) : Prop extends Common G place p l where
  shared : ∀ u, IsShared G u ↔ u = p 0 ∨ u = y ∨ u = z
  different : p 0 ≠ y ∧ p 0 ≠ z ∧ y ≠ z
  separate : ∀ t ∈ bases G, ∀ u ∈ t, ∀ v ∈ t, IsShared G u → IsShared G v → u = v
  /-- section 1, from 057c -/
  centre_extra : ∀ v, IsShared G v → 2 ≤ mm G v
  /-- section 2: at most one interior triple, and with one triple some other centre is interior -/
  few_triples : (triples G place).card ≤ 1
  some_interior : (triples G place).card = 1 → ∃ q, place y = Place.inner q ∨ place z = Place.inner q
  sides_two_four : ∀ i, 2 ≤ (sides G place p i).card ∧ (sides G place p i).card ≤ 4
  /-- section 3: no exception in the planes of the two private axes, at most one in the plane of the centre -/
  further : ∀ i h, i ≠ 0 → Unpaired G place i h → Further G place h
  one_exception : ∀ h h', h ≠ h' → Unpaired G place 0 h → Unpaired G place 0 h' → Further G place h ∨ Further G place h'
  exception_private : ∀ h, Unpaired G place 0 h → ¬Further G place h → ¬IsShared G h ∧ ∀ w, Partner G (p 0) w → ¬IsShared G w

/-- **A form of `edge.py`** (056l).  The centres are `p 0`, `p 1` (in the common base `p 0, p 1, p 2`) and `y`, which shares no base with them.  The names
are chosen so that `y` is not at a right angle to `p 1`, and `m(p 0) ≤ m(p 1)` unless `y` is at a right angle to `p 0`. -/
structure EdgeForm (y : V) : Prop extends Common G place p l where
  shared : ∀ u, IsShared G u ↔ u = p 0 ∨ u = p 1 ∨ u = y
  separate : ∀ t ∈ bases G, y ∈ t → p 0 ∉ t ∧ p 1 ∉ t
  naming : ¬G.Adj y (p 1) ∧ (G.Adj y (p 0) ∨ mm G (p 0) ≤ mm G (p 1))
  /-- section 2, item 1 -/
  further : ∀ i h, Unpaired G place i h → Further G place h
  isolated_one : 1 ≤ mm G y
  /-- section 2, item 2 -/
  c_two : (∃ i, G.Adj y (p i)) ∨ mm G (p 2) ≤ 2
  mates_three : ∀ v, v ≠ y → (∃ t ∈ bases G, y ∈ t ∧ v ∈ t) → mm G v ≤ 3
  /-- 042c -/
  extra_35 : 35 ≤ ThreeLoose.numExtra G
  /-- inequality (2) of section 1, with the prices that are proved -/
  budget : (10 : ℤ) ^ 7 ≤ 8715585 + 73990 * ((ThreeLoose.numExtra G : ℤ) - 33) + (price 1 (mm G (p 0)) (qq G (p 0)) + price 1 (mm G (p 1)) (qq G (p 1))
    + price 0 (mm G y) (qq G y)) + 5720 * ((({v | IsShared G v ∧ kk G v ≤ 2} : Finset V).card.choose 2 : ℕ) : ℤ)
    - 88940 * (∑ v with ¬IsShared G v, (2 - mm G v) : ℕ)
  /-- inequality (3), for both bases through `y` -/
  thirty : ∀ v w, ({y, v, w} : Finset V) ∈ bases G → ThreeLoose.numExtra G + 1 + (if Partner G (p 2) v ∨ Partner G (p 2) w then 1 else 0) ≤
    30 + mm G (p 2) + mm G v + mm G w
  /-- the sign test of 056 for the frame `y, v, w` -/
  signs : ∀ v w, ({y, v, w} : Finset V) ∈ bases G → least (kk G y) (kk G v - 1) (kk G w - 1) ≤ (missed G {y, v, w}).card
  /-- section 1: each of the two bases through `y` misses at most `U - g - 6` of the eight others -/
  gaps : ∀ t ∈ bases G, y ∈ t → ThreeLoose.numExtra G + mm G (p 0) + mm G (p 1) + mm G y + (if G.Adj y (p 0) then 1 else 0) + (triples G place).card + 6 +
    ((missed G t).erase (Finset.univ.image p)).card ≤ 51

end

/-- **The search of 056l** (`edge.py`, `edge.hpp`, `edge_search.hpp`; 198 initial graphs). -/
def EdgeSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → TwoThreefold.Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (y : V), ¬EdgeForm G place p l y

/-- **The search of 056m** (`three.py`, `three_star.hpp`, `three_star_search.hpp`; 1,250 initial graphs). -/
def ThreeSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → TwoThreefold.Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (y z : V), ¬ThreeForm G place p l y z

/-- **The search of 056k** (`thirty.py`, `thirty.hpp`, `thirty_search.hpp`; 37 initial graphs). -/
def PathSearch : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → TwoThreefold.Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (d e : V), ¬PathForm G place p l d e

/-- **The earlier computer-assisted results**, each a named hypothesis of its own library. -/
structure Earlier : Prop where
  /-- 057i: nine disjoint bases have at most 30 contacts. -/
  nine : ContactBound 9 30
  /-- 057k: eight disjoint bases in an uncolourable system with at most twelve bases have at most 24 contacts. -/
  eight : LastPattern.EightBound
  /-- 057h, 057g in the forms that `ElevenThrough28` (056p) uses. -/
  seven : ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = 7 →
    (∀ s ∈ R, ∀ t ∈ R, s ≠ t → Disjoint s t) → ElevenThrough28.NoTransverse x R → 2 ≤ Turns.untouched x R
  sevenOne : ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card = 11 → ∀ R ⊆ bases (orthGraph x), R.card = 7 →
    (∀ s ∈ R, ∀ t ∈ R, ∀ s' ∈ R, ∀ t' ∈ R, s ≠ t → s' ≠ t' → ¬Disjoint s t → ¬Disjoint s' t' → ({s, t} : Finset (Finset V)) = {s', t'}) →
    ElevenThrough28.NoTransverse x R → 1 ≤ Turns.untouched x R
  /-- 056f, 056g: the searches for a base of three centres, 30 and 29 rays. -/
  star30 : SevenApart30.StarSearch30
  star29 : SevenApart30.StarSearch29
  /-- 056j: the search for a path and an isolated centre on 29 rays. -/
  last : LastPattern.LastSearch
  /-- 031g, 026g: lines 6 and 7 of the list on 29 rays. -/
  lineSix : LastPattern.LineSixAtMost35
  lineSeven : NoFourTies.FiniteCheckOn CentreDegrees.ProgramRows

end TwelveThroughThirty
