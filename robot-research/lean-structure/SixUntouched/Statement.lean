import TwelveThroughThirty.Statement
import TwoHighStars.Statement
import ForcedOne.Statement
import SixNeighbours.Statement
import SixResidual.Profiles

/-!
# Every direction leaves six bases untouched, at most thirty rays: definitions (math-model 057zg and 057zh)

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a
colouring; `orthGraph x`: the graph of ALL right angles; `allBases x`: ALL its triangles; `untouched x T p`: the bases of the list
`T` without a ray at a right angle to `p` (`QuadrantSwitches`).

For a finite graph `G`: `bases G`: all triangles; `mul G v`: the number `r(v)` of bases through `v`; `load G v`: the number `k(v)`, the sum of
`r(y) - 1` over the mates and of `r(y)` over the extra neighbours `y` of `v`; `free G v`: the bases without a neighbour of `v` (then
without `v`); `extraDeg G v`: the number of extra neighbours; `sharedMates G v`: the number of mates in two or more bases;
`NoSquare G`: no ring of four edges (`TwoThreefold`, `CommonMate`, `TwoHighStars`).

Order: 1. the theorems; 2. the earlier results used; 3. the forms of the search; 4. the search.
-/

open scoped InnerProductSpace
open Classical TriangleRules QuadrantSwitches

namespace SixUntouched

open TwoThreefold (bases mul load free NoSquare)
open CommonMate (extraDeg)
open TwoHighStars (sharedMates Interiors)

/-! ### 1. The theorems -/

/-- **057zh.**  At most thirty rays without a colouring: every direction `p`, whether a ray of the system or not, leaves at least
six bases untouched: none of their three rays is at a right angle to `p`. -/
def EveryPlane : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ p : E, p ≠ 0 → 6 ≤ (untouched x (allBases x) p).card

/-- **057zg, second statement**, and 057zh for the rays: `r(v) + k(v) ≤ T - 6`. -/
def LoadBound : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v,
    mul (orthGraph x) v + load (orthGraph x) v + 6 ≤ (bases (orthGraph x)).card

/-- **057zg, first statement**: `r(v) + r(w) ≤ T - 6` for two different rays. -/
def PairBound : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v w, v ≠ w →
    mul (orthGraph x) v + mul (orthGraph x) w + 6 ≤ (bases (orthGraph x)).card

/-! ### 2. Earlier results -/

/-- **051r** (computer-assisted, not proved here; no library of its own yet): at most 32 rays, `v` cannot be zero, exactly five bases are untouched, on
thirteen different rays, and the two rays that occur twice have no common untouched base: then `v` has at least six neighbours.
(If they have one, this is `SixNeighbours.six_neighbours`, proved.) -/
def SeparatedRepeats : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (v : V), BowTies.IsRays x → Fintype.card V ≤ 32 → CannotBeZero x v →
    (untouched x (allBases x) (x v)).card = 5 → (usedRays x (allBases x) (x v)).card = 13 → ¬SixNeighbours.RepeatedTogether x v →
    6 ≤ (FifthNeighbour.neighbours x v).card

/-- **The earlier computer-assisted results**, each a named hypothesis of its own library except `apart`. -/
structure Earlier : Prop where
  /-- 056x: at least twelve bases -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 030, 030b, 030c, 037, 037b: the searches with at most 17 active rays -/
  active15 : FifteenActive.Enumeration
  active16 : SeventeenActive.OnlyOne16
  active17 : EighteenActive.SelectionAt17
  prescribed17 : ForcedOne.PrescribedAt17
  /-- 047f: at least fifteen rays off the three planes of every frame -/
  interiors : Interiors 15
  /-- 051r -/
  apart : SeparatedRepeats

/-! ### 3. The forms

`G` is a finite graph and `X` a vertex, the pole.  A *horizontal* is a neighbour of `X`; an *active* vertex is neither `X` nor a horizontal
(`CommonMate.Act G X`).  Every vertex `v ≠ X` has a quadrant `Q v` and a number `φ v`, its place in the order of the azimuths modulo 90 degrees;
the numbers `φ` are only compared.  A *group* consists of all vertices with one value of `φ`: a pair of adjacent horizontals or one single
horizontal with all their active neighbours, or one active vertex without a horizontal neighbour.  `c u w` is the inner product of unit vectors
on the two rays.  No field speaks of vectors. -/

section
variable {W : Type} [Fintype W] (G : SimpleGraph W) (X : W) (Q : W → ZMod 4) (φ : W → ℝ) (c : W → W → ℝ)

/-- `u` is active. -/
abbrev Act (u : W) : Prop := CommonMate.Act G X u

/-- A horizontal without a horizontal neighbour. -/
def Single (h : W) : Prop := G.Adj X h ∧ ∀ h', G.Adj X h' → ¬G.Adj h h'

/-- The number of untouched bases through `u` (its occurrences among the fifteen). -/
noncomputable def occ (u : W) : ℕ := {t ∈ free G X | u ∈ t}.card

/-- The occurrences in the groups before that of `v`: the position where the group of `v` starts, counted from 0. -/
noncomputable def start (v : W) : ℕ := ∑ u with Act G X u ∧ φ u < φ v, occ G X u

/-- The weight of the group of `v`: the number of its occurrences. -/
noncomputable def size (v : W) : ℕ := ∑ u with Act G X u ∧ φ u = φ v, occ G X u

/-- Two different quadrants of the same parity do not count: `Q w` is one or three quarters after `Q v`. -/
def Odd4 (i j : ZMod 4) : Prop := j = i + 1 ∨ j = i + 3

/-- **The sign `[a, b]`** of `X · (a × b)`, read from the order. -/
noncomputable def turnSign (a b : W) : SignType :=
  if Q b = Q a then SignType.sign (φ b - φ a) else if Q b = Q a + 1 then 1 else if Q b = Q a + 2 then SignType.sign (φ a - φ b) else -1

/-- **The sign of the inner product of the horizontal projections**, read from the order. -/
noncomputable def flatSign (a b : W) : SignType :=
  if Q b = Q a then 1 else if Q b = Q a + 1 then SignType.sign (φ a - φ b) else if Q b = Q a + 2 then -1 else SignType.sign (φ b - φ a)

/-- **Groups, quadrants and positions** (sections 1 to 3 of 057zg). -/
structure Places : Prop where
  /-- an active vertex is joined to a horizontal if and only if they are in one group and a quarter turn apart -/
  foot : ∀ h u, G.Adj X h → Act G X u → (G.Adj h u ↔ φ u = φ h ∧ Odd4 (Q h) (Q u))
  /-- the same for two horizontals; two horizontals of one group are always joined -/
  mates : ∀ h h', G.Adj X h → G.Adj X h' → (G.Adj h h' ↔ φ h' = φ h ∧ Odd4 (Q h) (Q h'))
  one_pair : ∀ h h', G.Adj X h → G.Adj X h' → φ h = φ h' → h = h' ∨ G.Adj h h'
  /-- a vertex without a horizontal neighbour is alone in its group -/
  alone : ∀ u w, Act G X u → Act G X w → φ u = φ w → (∀ h, G.Adj X h → ¬G.Adj h u) → u = w
  /-- **the occurrence number `i` (from 0 to 14) has the quadrant `i` modulo 4**: in the group of `v` the number of occurrences in the quadrant
  `j` is the number of positions `i` of the group with `i = j` -/
  numbered : ∀ v, v ≠ X → ∀ j : ZMod 4, (∑ u with (Act G X u ∧ φ u = φ v) ∧ Q u = j, occ G X u) =
    ((Finset.range (size G X φ v)).filter fun i => ((start G X φ v + i : ℕ) : ZMod 4) = j).card
  /-- the vector on a horizontal is chosen so that it stands in the first or the second quadrant of its group -/
  oriented : ∀ h, G.Adj X h → Q h = (start G X φ h : ℕ) ∨ Q h = (start G X φ h + 1 : ℕ)
  /-- the count starts at a pair of horizontals of least weight -/
  first : ∃ h h', G.Adj X h ∧ G.Adj X h' ∧ G.Adj h h' ∧ (∀ u, u ≠ X → φ h ≤ φ u) ∧
    ∀ k k', G.Adj X k → G.Adj X k' → G.Adj k k' → size G X φ h ≤ size G X φ k
  /-- an untouched base: three groups in increasing order, each a quarter turn after the one before -/
  triple : ∀ t ∈ free G X, ∃ a b d, t = {a, b, d} ∧ φ a < φ b ∧ φ b < φ d ∧ Q b = Q a + 1 ∧ Q d = Q b + 1

/-- **Inner products and signs** (section 3 of 057zd, section 5 of 057zg).  `c` is the table of the inner products of unit vectors; those of active
rays are turned towards the pole. -/
structure Dots : Prop where
  symm : ∀ u w, c u w = c w u
  unit : ∀ u, c u u = 1
  zero : ∀ u w, u ≠ w → (c u w = 0 ↔ G.Adj u w)
  /-- the squares over a base have the sum 1 -/
  frame : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ∀ u, c u a ^ 2 + c u b ^ 2 + c u d ^ 2 = 1
  pair : ∀ a b, G.Adj a b → ∀ u, c u a ^ 2 + c u b ^ 2 ≤ 1
  /-- the walk of three edges in `squared_intervals.hpp` -/
  walk_sq : ∀ a i j b, G.Adj a i → G.Adj i j → G.Adj j b → c a b ^ 2 = (1 - c a j ^ 2) * (1 - c i b ^ 2)
  /-- the initial signs -/
  active_pos : ∀ u w, Act G X u → Act G X w → flatSign Q φ u w ≠ -1 → 0 < c u w
  horizontal : ∀ h u, G.Adj X h → u ≠ X → SignType.sign (c h u) = flatSign Q φ h u
  /-- the walk of three edges with active vertices in the middle -/
  walk : ∀ a i j b, Act G X i → Act G X j → G.Adj a i → G.Adj i j → G.Adj j b →
    SignType.sign (c a b) = turnSign Q φ a j * turnSign Q φ i b
  /-- three neighbours of an active vertex -/
  neighbours : ∀ i a b d, Act G X i → G.Adj i a → G.Adj i b → G.Adj i d → a ≠ b → ∃ l m : ℝ,
    SignType.sign l = turnSign Q φ d b * turnSign Q φ a b ∧ SignType.sign m = turnSign Q φ a d * turnSign Q φ a b ∧
    ∀ z, c d z = l * c a z + m * c b z

/-- A group *moves* if its weight is not a multiple of four (for weights up to 5: it is 1, 2, 3 or 5). -/
def Moves (v : W) : Prop := size G X φ v % 4 ≠ 0

/-- Going round the circle from the group of `a`, the group of `u` comes before that of `w`. -/
def Before (a u w : W) : Prop :=
  φ a ≤ φ u ∧ (φ u < φ w ∨ φ w < φ a) ∨ φ u < φ a ∧ φ w < φ a ∧ φ u < φ w

/-- **The compulsory chain** (section 4, from 051n): from the moving group of `a` to the next moving group, that of `b`; the vertices between them are split
in any way into a set `S` that contains the group of `a` and the rest, which contains that of `b`.  Some edge goes forward from `S` to the rest, from
the last slot of its first group (quadrant `start + size - 1`) to the first slot of its second group (quadrant `start`). -/
def Chain : Prop :=
  ∀ a b, a ≠ X → b ≠ X → φ a ≠ φ b → Moves G X φ a → Moves G X φ b → (∀ u, u ≠ X → Moves G X φ u → Before φ a a u → ¬Before φ a u b) →
    ∀ S : Set W, (∀ u w, φ u = φ w → u ∈ S → w ∈ S) → a ∈ S → b ∉ S →
      ∃ u w, Act G X u ∧ Act G X w ∧ G.Adj u w ∧ u ∈ S ∧ w ∉ S ∧ Before φ a u w ∧ Before φ a u b ∧ (φ w = φ b ∨ Before φ a w b) ∧
        Q u = (start G X φ u + size G X φ u + 3 : ℕ) ∧ Q w = (start G X φ w : ℕ)

/-- **The reduced system** (section 2 of 057zg): what is left of the sides at the horizontals without a partner. -/
structure Reduced : Prop where
  square : NoSquare G
  five : (free G X).card = 5
  through : 1 ≤ mul G X ∧ mul G X ≤ 5
  covered : ∀ u, ∃ t ∈ bases G, u ∈ t
  /-- a single horizontal is kept only if it has a neighbour `z` in an untouched base; it has just one, this one occurs once, and only bases that miss `z`
  are kept -/
  single : ∀ h, Single G X h → ∃ z, Act G X z ∧ G.Adj h z ∧ occ G X z = 1 ∧ (∀ w, Act G X w → G.Adj h w → occ G X w ≠ 0 → w = z) ∧
    ∀ t ∈ bases G, h ∈ t → z ∉ t
  occ_le : ∀ u, occ G X u ≤ 2
  repeated_le : (Finset.univ.filter fun u => occ G X u = 2).card ≤ 2
  /-- 051p, 051q, 051r -/
  repeated_two : (Finset.univ.filter fun u => occ G X u = 2).card = 2 → 6 ≤ G.degree X
  /-- 046f, section 1, at the horizontals with a partner -/
  extra : ∀ h, G.Adj X h → ¬Single G X h → 1 ≤ extraDeg G h ∨ 2 ≤ mul G h ∧ 2 ≤ sharedMates G h

/-- The largest number of bases that the full system can have: `U = B + 30 - N`. -/
noncomputable def top : ℕ := (bases G).card + 30 - Fintype.card W

/-- **The counts** (sections 2 and 5 of 057zg). -/
structure Counts : Prop where
  rays : 23 ≤ Fintype.card W ∧ Fintype.card W ≤ 30
  twelve : 12 ≤ top G
  pole_degree : G.degree X ≤ 11
  /-- 037 and 027c at the horizontals -/
  degree : ∀ h, G.Adj X h → G.degree h + 19 ≤ Fintype.card W
  times : ∀ h, G.Adj X h → mul G h + 9 ≤ (bases G).card
  /-- 027c and 024d in the full system -/
  members : ∀ v, mul G v + 9 ≤ top G
  touched : ∀ v, mul G v + load G v + 5 ≤ top G
  /-- 047f: `max 3 (degree)` is a lower bound for the degree in the full system -/
  degree_base : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → max 3 (G.degree a) + max 3 (G.degree b) + max 3 (G.degree d) ≤ 18
  degree_pair : ∀ a b, G.Adj a b → max 3 (G.degree a) + max 3 (G.degree b) ≤ 15
  /-- with thirty rays nothing was left out, and 046f holds at the active rays -/
  full_extra : Fintype.card W = 30 → ∀ u, Act G X u → 1 ≤ extraDeg G u ∨ 2 ≤ mul G u ∧ 2 ≤ sharedMates G u

/-- **A form.** -/
structure Form : Prop where
  places : Places G X Q φ
  dots : Dots G X Q φ c
  chain : Chain G X Q φ
  reduced : Reduced G X
  counts : Counts G X
  /-- the blocking rows for `X = 0`: every set without an edge and without `X` misses a base -/
  zero : ∀ s : Set W, (∀ u ∈ s, ∀ w ∈ s, ¬G.Adj u w) → X ∉ s → ∃ t ∈ bases G, ∀ u ∈ t, u ∉ s
  /-- the blocking rows for `X = 1`, used only if no side was left out -/
  one : Fintype.card W = 30 ∨ Fintype.card W = 29 ∧ (∀ h, ¬Single G X h) →
    ∀ s : Set W, (∀ u ∈ s, ∀ w ∈ s, ¬G.Adj u w) → X ∈ s → ∃ t ∈ bases G, ∀ u ∈ t, u ∉ s

end

/-! ### 4. The search -/

/-- **The search of 057zg and 057zh** (`more_orders.py`, `more_sweep.cpp`, `more_intervals.cpp`; `q = mul G X` from 1 to 5): there is no form.
CAUTION: the program as published leaves out 4,139,253 forms at `q = 4, 5` (line 375 of `more_sweep.cpp` compares the number of bases too early; found
in the program check M233).  This statement needs the corrected program; it searched the missing forms too and none is left (530,527,375 forms in
all).  This is the only hypothesis that is not from an earlier text. -/
def SixSearch : Prop :=
  ∀ {W : Type} [Fintype W] (G : SimpleGraph W) (X : W) (Q : W → ZMod 4) (φ : W → ℝ) (c : W → W → ℝ), ¬Form G X Q φ c

/-! ### 5. Section 3 of 057zh -/

section
variable {V : Type} [Fintype V] (x : V → E)

/-- The *sides* of label `i` of the frame `e`: bases without a ray on an axis, with a ray at a right angle to the axis `i`. -/
noncomputable def sidesAt (e : Fin 3 → E) (i : Fin 3) : Finset (Finset V) :=
  {t ∈ SixResidual.residual x (allBases x) e | ∃ v ∈ t, ⟪e i, x v⟫_ℝ = 0}

end

end SixUntouched
