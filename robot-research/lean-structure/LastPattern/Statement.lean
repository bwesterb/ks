import TwoMoreLines.Statement
import SixResidual.Statement

/-!
# The last incidence type of eleven bases on 29 rays: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 056j (`base-types/056j-last-eleven-base-pattern.md`, programs
`last.py`, `last.hpp`, `last_search.hpp`), by another model.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: a Kochen-Specker system: nonzero vectors on different lines without a
colouring; `orthGraph x`: the graph of ALL right angles between the rays; `bases G`: the triangles of `G`, so `bases (orthGraph x)`
are ALL bases of the system; `Partner G v u`: a right angle in no base (an *extra* pair); `TwoMoreLines.Covered11 x`: an uncolourable
system covered by exactly eleven bases; `centreGraph x`: the rays in two bases (*centres*), joined if they lie in a common base;
`SixResidual.InOct q u`: the line of the coordinate vector `u` lies in the open octant `q`: `q = 0` if the three coordinates have
equal signs, `q = 1, 2, 3` if the coordinate number `q` (counted from 1) has the exceptional sign.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines (DisjointBases contacts Covered11 centreGraph)
open SixResidual (InOct)

/-! ### 1. The theorem -/

/-- A path of length two and an isolated point: `0 - 1 - 2` and `3`. -/
def path3 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- **056j**: in an uncolourable system covered by exactly eleven bases the graph of the centres is not a path on three
centres with an isolated centre.  (The number of rays, 29, follows.) -/
def NoPathAndPoint : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Covered11 x → IsEmpty (centreGraph x ≃g path3)

/-- **The same for the incidence list**: no Kochen-Specker system on 29 rays has as its bases exactly the triples of line 4 of
`flat11.txt` (up to names). -/
def NoLineFour : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 →
    ¬FlatFits.IsCopyOf (bases (orthGraph x)) 29 (EndpointCaps.lines.getD 3 [])

/-! ### 2. The first hypothesis: eight disjoint bases (057k) -/

/-- **The bound of 057k**: in an uncolourable system with at most twelve bases, eight pairwise disjoint bases without an
external triangle have at most 24 pairs in contact.  This is false for eight bases alone: 057k describes eight with 25
contacts.  So the system around them belongs to the statement. -/
def EightBound : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases (orthGraph x)).card ≤ 12 →
    ∀ f : Fin 8 → Fin 3 → V, DisjointBases (fun i a => x (f i a)) → contacts (fun i a => x (f i a)) ≤ 24

/-! ### 3. The second hypothesis: the search

A base of the system is the coordinate frame.  Three of the eleven bases meet it (itself, and one more through each of its first
two axes).  Each of the other eight is an *interior* base, three rays with no coordinate 0, or a *side* base: two such
rays and a ray in one of the three coordinate planes.  Its *word* is the set of the octants of its interior rays: three octants, or
two.  A side base with its third ray in the plane `i` (at a right angle to the axis `i`; "label `i`") has one of the two words that
`plane` gives the label `i`. -/

/-- The label of a word of two octants: `{0,1}`, `{2,3}` have label 0, `{0,2}`, `{1,3}` label 1, `{0,3}`, `{1,2}` label 2. -/
def plane (w : Finset (Fin 4)) : Fin 3 := if w = {0, 1} ∨ w = {2, 3} then 0 else if w = {0, 2} ∨ w = {1, 3} then 1 else 2

/-- The bases with a ray in the plane `i`. -/
def sides (w : Fin 8 → Finset (Fin 4)) (i : Fin 3) : Finset (Fin 8) := {k | (w k).card = 2 ∧ plane (w k) = i}

/-- **The twenty forms of the search**, in the order of `last.py`: the label `j` of the plane that contains the isolated
centre (counted from 0) and the eight words.  The first word belongs to the side base through the marked ray, the end of the
path of centres; the second and the third belong to the two bases through the isolated centre. -/
def forms : List (Fin 3 × List (Finset (Fin 4))) :=
  [(0, [{0,2}, {0,1}, {0,1}, {0,1,2}, {0,3}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,1,3}, {0,3}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,2,3}, {0,3}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,3}, {1,2}, {1,2,3}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,3}, {0,3}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,3}, {1,2}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]),
   (0, [{0,2}, {0,1}, {0,1}, {0,3}, {1,2}, {1,3}, {1,3}, {2,3}]),
   (1, [{0,2}, {1,3}, {1,3}, {0,1}, {0,1,2}, {0,3}, {1,2}, {2,3}]),
   (1, [{0,2}, {1,3}, {1,3}, {0,1}, {0,1,3}, {0,3}, {1,2}, {2,3}]),
   (1, [{0,2}, {1,3}, {1,3}, {0,1}, {0,3}, {0,3}, {1,2}, {2,3}]),
   (1, [{0,2}, {1,3}, {1,3}, {0,1}, {0,1}, {0,3}, {1,2}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {0,1,2}, {1,2}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {0,1,3}, {1,2}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {0,2,3}, {1,2}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {1,2}, {1,2,3}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {0,2}, {1,2}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {1,2}, {1,3}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {0,1}, {1,2}, {1,3}, {2,3}]),
   (2, [{0,2}, {0,3}, {0,3}, {0,1}, {1,2}, {1,3}, {2,3}, {2,3}])]

section
variable {V : Type} [Fintype V]

/-- The rays of the base `k`: the interior rays `u k c`, one in each octant `c` of its word, and for a side base the ray `n k`. -/
noncomputable def baseOf (w : Fin 8 → Finset (Fin 4)) (n : Fin 8 → V) (u : Fin 8 → Fin 4 → V) (k : Fin 8) : Finset V :=
  (w k).image (u k) ∪ if (w k).card = 2 then {n k} else ∅

/-- **The position**: different rays whose bases are exactly the eleven of line 4, in coordinates.  `a 0, a 1, a 2` are the
axes; `f i` is a vector on the axis `i` (its direction fixes the sign of the coordinate `i`).  The other base through the axis `a 0`
is `{a 0, p, q}`, that through `a 1` is `{a 1, n 0, e}`.  The isolated centre is `n 1 = n 2`, in the plane `j`. -/
structure Position (x : V → E) (j : Fin 3) (w : Fin 8 → Finset (Fin 4)) (f : Fin 3 → E) (a : Fin 3 → V) (p q e : V)
    (n : Fin 8 → V) (u : Fin 8 → Fin 4 → V) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v v', v ≠ v' → ∀ r : ℝ, x v' ≠ r • x v
  axis : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ f i = r • x (a i)
  /-- The interior ray `u k c` lies in the octant `c`. -/
  octant : ∀ k, ∀ c ∈ w k, InOct c fun i => ⟪f i, x (u k c)⟫_ℝ
  /-- The third ray of a side base with label `i` is at a right angle to the axis `i`. -/
  side : ∀ i, ∀ k ∈ sides w i, (orthGraph x).Adj (a i) (n k)
  /-- **These are all bases**; every right angle counts. -/
  bases_iff : ∀ t, t ∈ bases (orthGraph x) ↔
    t = {a 0, a 1, a 2} ∨ t = {a 0, p, q} ∨ t = {a 1, n 0, e} ∨ ∃ k, t = baseOf w n u k
  isolated : n 1 = n 2
  isolated_sides : 1 ∈ sides w j ∧ 2 ∈ sides w j
  marked_side : 0 ∈ sides w 1
  /-- Apart from `n 1 = n 2` no ray is named twice. -/
  u_inj : ∀ k, ∀ c ∈ w k, ∀ k', ∀ c' ∈ w k', u k c = u k' c' → k = k' ∧ c = c'
  n_inj : ∀ k k', (w k).card = 2 → (w k').card = 2 → n k = n k' → k = k' ∨ (k = 1 ∧ k' = 2) ∨ (k = 2 ∧ k' = 1)
  n_ne : ∀ k, (w k).card = 2 → n k ≠ p ∧ n k ≠ q ∧ n k ≠ e

/-- The two rays of a plane that form a base with the axis: `p, q` in the plane 0, `n 0, e` in the plane 1; none in the plane 2. -/
def Pair (p q e m : V) (i : Fin 3) (r r' : V) : Prop := (i = 0 ∧ r = p ∧ r' = q) ∨ (i = 1 ∧ r = m ∧ r' = e)

/-- **The necessary conditions that the program uses.**  None of them says that there is no colouring. -/
structure Conditions (x : V → E) (w : Fin 8 → Finset (Fin 4)) (p q e : V) (n : Fin 8 → V) (u : Fin 8 → Fin 4 → V) : Prop where
  /-- *Point 2 of section 4*: the plane ray of an unmarked side base has an extra right angle with an interior ray. -/
  near : ∀ k, (w k).card = 2 → k ≠ 0 → ∃ k', ∃ c ∈ w k', Partner (orthGraph x) (n k) (u k' c)
  /-- *Point 3*: so have both rays of each pair; for the marked ray it is clear. -/
  near_pair : ∀ r, r = p ∨ r = q ∨ r = e → ∃ k, ∃ c ∈ w k, (orthGraph x).Adj r (u k c)
  /-- *Point 4, an unpaired ray* in the plane `i`: with `t = 8 - s i` untouched bases, at most `t - 4` further interior rays. -/
  few : ∀ i, ∀ k ∈ sides w i, k ≠ 0 →
    ({z : Fin 8 × Fin 4 | z.2 ∈ w z.1 ∧ Partner (orthGraph x) (n k) (u z.1 z.2)} : Finset (Fin 8 × Fin 4)).card + 4 + (sides w i).card ≤ 8
  /-- *Point 4, a pair* in the plane `i`: of the interior rays at a right angle to `r` or `r'`, without those of the side bases with
  label `i`, at most `t - 3` lie in one octant, -/
  quadrant : ∀ i r r', Pair p q e (n 0) i r r' → ∀ c,
    ({k | k ∉ sides w i ∧ c ∈ w k ∧ ((orthGraph x).Adj r (u k c) ∨ (orthGraph x).Adj r' (u k c))} : Finset (Fin 8)).card + 3
      + (sides w i).card ≤ 8
  /-- and exactly `t - 3` in at most one octant. -/
  quadrant_one : ∀ i r r', Pair p q e (n 0) i r r' → ∀ c c',
    ({k | k ∉ sides w i ∧ c ∈ w k ∧ ((orthGraph x).Adj r (u k c) ∨ (orthGraph x).Adj r' (u k c))} : Finset (Fin 8)).card + 3
      + (sides w i).card = 8 →
    ({k | k ∉ sides w i ∧ c' ∈ w k ∧ ((orthGraph x).Adj r (u k c') ∨ (orthGraph x).Adj r' (u k c'))} : Finset (Fin 8)).card + 3
      + (sides w i).card = 8 → c = c'
  /-- **The blocking rows** (056 section 2, 056e section 4).  The axis `i` gets the value 1.  `S`: interior rays, at most one in each
  base, one in every interior base and in every side base with label `i`.  Then one of these holds: two rays of `S` are at a
  right angle; a ray of `S` is at a right angle to the third ray of a side base that `S` misses; two rays of `S` are at right
  angles to the two rays of a pair in another plane than `i`. -/
  row : ∀ i, ∀ S : Finset (Fin 8 × Fin 4), (∀ z ∈ S, z.2 ∈ w z.1) → (∀ z ∈ S, ∀ z' ∈ S, z.1 = z'.1 → z = z') →
    (∀ k, (w k).card ≠ 2 ∨ k ∈ sides w i → ∃ z ∈ S, z.1 = k) →
    (∃ z ∈ S, ∃ z' ∈ S, (orthGraph x).Adj (u z.1 z.2) (u z'.1 z'.2)) ∨
    (∃ z ∈ S, ∃ k, (w k).card = 2 ∧ (∀ z' ∈ S, z'.1 ≠ k) ∧ (orthGraph x).Adj (u z.1 z.2) (n k)) ∨
    ∃ i' r r', i' ≠ i ∧ Pair p q e (n 0) i' r r' ∧ (∃ z ∈ S, (orthGraph x).Adj (u z.1 z.2) r) ∧ ∃ z ∈ S, (orthGraph x).Adj (u z.1 z.2) r'

end

/-- **The search, the only computer-assisted part of 056j**: none of the twenty forms has a position with the necessary conditions.
In this library it is only ever a hypothesis. -/
def LastSearch : Prop :=
  ∀ F ∈ forms, ∀ {V : Type} [Fintype V] (x : V → E) (f : Fin 3 → E) (a : Fin 3 → V) (p q e : V) (n : Fin 8 → V)
    (u : Fin 8 → Fin 4 → V), Position x F.1 (fun k => F.2.getD k ∅) f a p q e n u →
      ¬Conditions x (fun k => F.2.getD k ∅) p q e n u

end LastPattern
