import FlatTwelve.Statement
import FlatFits.Statement
import TwelveThroughThirty.Statement

/-!
# Which ordinary rays avoid an entirely ordinary basis: definitions (math-model 056av)

Definitions only.  Theorems: `Main.lean` (the theorem and the form behind the search), `Patterns.lean` (the graph of bases and the excluded arrangements);
controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL right
angles.  For a finite graph `G`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `Extra G v w`: joined, but in no common base;
`extraDeg G v`: the number of extra neighbours; `sharedMates G v`: the mates of `v` in two or more bases; `load G v`: `k(v)`, the sum of `r - 1` over the
mates and of `r` over the extra neighbours; `free G v`: the bases without a neighbour of `v` (and without `v`).  `Place`: on the axis `i`, in the coordinate
plane `i` with a sign, or interior in an octant; `Placed`, `Groups`, `weight` (`TwoThreefold`, 056n and 051l), `signed` (`ThreeWings`, 056ad), `needB`
(`TwoHighStars`, 056v): what the geometry of a frame gives.  `FlatFits.baseGraph T`: the graph on the triples of `T`, joined if they share a ray.

A ray is *private* if it is in one base and *ordinary* if it is in two.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate
open TwoHighStars (sharedMates needB)
open ThreeWings (signed)

namespace OrdinaryInteriors

open Place

/-! ### 1. The theorem -/

/-- **The systems of the text**: an uncolourable family of at most thirty rays with exactly twelve bases, *flat*: every ray is in at most two of them.  ALL
right angles and ALL bases of the family count.  Rays in no base are allowed, and the family need not be ray-critical. -/
structure FlatSystem {V : Type} [Fintype V] (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V ≤ 30
  twelve : (bases (orthGraph x)).card = 12
  flat : ∀ v, mul (orthGraph x) v ≤ 2

/-- The ordinary rays that are at a right angle to none of the rays of `t`.  (For a base `t` such a ray is not in `t`.) -/
noncomputable def outside {V : Type} [Fintype V] (G : SimpleGraph V) (t : Finset V) : Finset V :=
  Finset.univ.filter fun v => mul G v = 2 ∧ ∀ u ∈ t, ¬G.Adj u v

/-- **The theorem of 056av, first part**: for every base of three ordinary rays there is another ordinary ray nonorthogonal to all three. -/
def One : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), FlatSystem x → ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, mul (orthGraph x) v = 2) →
    1 ≤ (outside (orthGraph x) t).card

/-- **The theorem of 056av, second part**: through order 29 there are at least three. -/
def Three : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), FlatSystem x → Fintype.card V ≤ 29 → ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, mul (orthGraph x) v = 2) →
    3 ≤ (outside (orthGraph x) t).card

/-! ### 2. The finite problem -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ)

/-- **The rules** of `ordinary_frame.py k N` about a frame `p 0, p 1, p 2` of three ordinary rays, except "no colouring": `N` rays, `k` ordinary interiors
(the `p` of the text).  No field speaks of vectors.  The names are those of `FlatTwelve.Rules`. -/
structure Rules (N k : ℕ) : Prop where
  /-- the frame, the places, no ring of four, the order rules of 047d (056n, sections 3 and 4) -/
  placed : Placed G place p l
  order : Fintype.card V = N
  twelve : (bases G).card = 12
  /-- the three rays of the frame are ordinary -/
  frame : ∀ i, mul G (p i) = 2
  /-- all rays are private or ordinary -/
  others : ∀ v, 1 ≤ mul G v ∧ mul G v ≤ 2
  /-- `k` interior rays are ordinary -/
  repeated : (Finset.univ.filter fun v => mul G v = 2 ∧ ∃ q, place v = inner q).card = k
  /-- 047f: the sum of the degrees on a base is at most `N - 12` -/
  degrees : ∀ t ∈ bases G, ∑ v ∈ t, G.degree v + 12 ≤ N
  /-- 057zh: at least six bases are untouched at every ray -/
  free_six : ∀ v, 6 ≤ (free G v).card
  /-- 051l: the groups in the three planes -/
  groups : ∀ i, Groups G place p i
  /-- 051l: two octant weights of a pair of plane rays differ by at most `t - 4` -/
  spread : ∀ i h h' s s', place h = plane i s → place h' = plane i s' → G.Adj h h' →
    ∀ q q', weight G place (p i) h h' q + 4 ≤ weight G place (p i) h h' q' + (free G (p i)).card
  /-- 051l for the pair of the two other axes: half the cyclic variation of the four numbers of signed sides is at most `t - 4` -/
  axes : ∀ i : Fin 3, ∑ s, ∑ s', |(signed G place p (i + 1) s : ℤ) - signed G place p (i + 2) s'| ≤ 2 * ((free G (p i)).card - 4)
  /-- 056v, section 1: private rays, and ordinary rays with at most one ordinary mate, have an extra neighbour -/
  private_extra : ∀ v, mul G v = 1 → 1 ≤ extraDeg G v
  ordinary_extra : ∀ v, mul G v = 2 → sharedMates G v ≤ 1 → 1 ≤ extraDeg G v
  /-- 057zh: `k(v) ≤ 6 - r(v)` -/
  load_one : ∀ v, load G v + mul G v ≤ 6
  /-- 056n, section 4 -/
  load_two : ∀ v w, Extra G v w → load G v + load G w ≤ 8
  /-- Rule B with its count (056v, section 4) -/
  rule_B : ∀ t ∈ bases G, ∑ v ∈ t, load G v + needB G t ≤ 8 + ∑ v ∈ t, mul G v

/-- **A form**: the rules hold and there is no colouring. -/
structure Form (N k : ℕ) : Prop where
  rules : Rules G place p l N k
  uncolourable : GraphUncolourable G (bases G)

end

/-- There is no form on `N` rays with `k` ordinary interiors. -/
def NoForm (N k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ), ¬Form G place p l N k

/-- **The computer searches of 056av**, one for each row of the table in its section 4 (forms at the start; nodes; no open leaf in any row): statements
about finite graphs with real numbers `l`; these occur only in linear equations and comparisons (047d). -/
structure Searches : Prop where
  /-- `ordinary_frame.py 0 27`: 2; 13,365 -/
  s27 : NoForm 27 0
  /-- `ordinary_frame.py 0 28`: 9; 487,302 -/
  s28 : NoForm 28 0
  /-- `ordinary_frame.py 0 29`: 25; 7,831,252 -/
  s29 : NoForm 29 0
  /-- `ordinary_frame.py 0 30`: 72; 238,875,761 -/
  s30 : NoForm 30 0
  /-- `ordinary_frame.py 1 26`: 16; 3,508 -/
  t26 : NoForm 26 1
  /-- `ordinary_frame.py 1 27`: 134; 174,868 -/
  t27 : NoForm 27 1
  /-- `ordinary_frame.py 1 28`: 557; 4,123,112 -/
  t28 : NoForm 28 1
  /-- `ordinary_frame.py 1 29`: 1,628; 100,083,839 -/
  t29 : NoForm 29 1
  /-- `ordinary_frame.py 2 25`: 152; 2,724 -/
  u25 : NoForm 25 2
  /-- `ordinary_frame.py 2 26`: 1,449; 103,770 -/
  u26 : NoForm 26 2
  /-- `ordinary_frame.py 2 27`: 6,730; 2,228,541 -/
  u27 : NoForm 27 2
  /-- `ordinary_frame.py 2 28`: 20,698; 40,593,360 -/
  u28 : NoForm 28 2
  /-- `ordinary_frame.py 2 29`: 38,088; 466,754,039 -/
  u29 : NoForm 29 2

/-- **The earlier results**, each literally a hypothesis or a theorem of another library; none is proved here. -/
structure Earlier : Prop where
  /-- 056x: at least twelve bases through thirty rays -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 047f: at least fifteen interior rays in every frame -/
  interiors : TwoHighStars.Interiors 15
  /-- 057zh for rays: `r(v) + k(v) ≤ T - 6` -/
  six : SixUntouched.LoadBound

/-! ### 3. The graph of bases -/

section
variable {B : Type} [Fintype B]

/-- The edges that remain when the vertex `a` and its neighbours are deleted. -/
noncomputable def left (H : SimpleGraph B) (a : B) : Finset (Sym2 B) := H.edgeFinset.filter fun e => ∀ b ∈ e, b ≠ a ∧ ¬H.Adj a b

/-- **The condition of the text**, with `m` edges: whenever a vertex of degree three and its three neighbours are deleted, at least `m` edges remain. -/
def Remain (m : ℕ) (H : SimpleGraph B) : Prop := ∀ a, H.degree a = 3 → m ≤ (left H a).card

end

/-- An edge must remain. -/
def OneRemains : Prop := ∀ {V : Type} [Fintype V] (x : V → E), FlatSystem x → Remain 1 (FlatFits.baseGraph (bases (orthGraph x)))

/-- Through order 29 at least three edges remain. -/
def ThreeRemain : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), FlatSystem x → Fintype.card V ≤ 29 → Remain 3 (FlatFits.baseGraph (bases (orthGraph x)))

/-- The bases of the family `x` form the arrangement `L`, a list of triples of numbers: `e` numbers rays of the family, and the bases of the family are exactly
the listed ones. -/
def Arranged {V : Type} [Fintype V] (x : V → E) (n : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∃ e : Fin n ↪ V, bases (orthGraph x) = L.toFinset.map (Finset.mapEmbedding e).toEmbedding

/-- **The 53 lines of `flat12.txt`**, in the order of the file. -/
def flat12 : List (List (Finset (Fin 29))) := [
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {2, 10, 11}, {4, 12, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {2, 10, 11}, {8, 12, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {2, 10, 11}, {10, 12, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {2, 10, 11}, {12, 13, 14}, {12, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {10, 11, 12}, {10, 13, 14}, {11, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 7, 9}, {10, 11, 12}, {10, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 9, 11}, {2, 12, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 9, 11}, {12, 13, 14}, {12, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {2, 11, 12}, {11, 13, 14}, {7, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {2, 11, 12}, {11, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {2, 13, 14}, {7, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {2, 13, 14}, {13, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {2, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {6, 13, 14}, {2, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {6, 13, 14}, {7, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {4, 11, 12}, {6, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {9, 11, 13}, {14, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {2, 13, 14}, {9, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {2, 13, 14}, {11, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {6, 13, 14}, {2, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {6, 13, 14}, {8, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {6, 13, 14}, {11, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {6, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {9, 13, 14}, {11, 15, 16}, {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {9, 13, 14}, {15, 16, 17}, {15, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {7, 11, 12}, {13, 14, 15}, {13, 16, 17}, {14, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {2, 16, 17}, {7, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {2, 16, 17}, {12, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {2, 16, 17}, {18, 19, 20}, {18, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {12, 16, 17}, {14, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {12, 16, 17}, {18, 19, 20}, {18, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {16, 17, 18}, {16, 19, 20}, {7, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {5, 9, 10}, {11, 12, 13}, {11, 14, 15}, {16, 17, 18}, {16, 19, 20}, {21, 22, 23}, {21, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {2, 16, 17}, {4, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {2, 16, 17}, {7, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {2, 16, 17}, {11, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {11, 16, 17}, {5, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {11, 16, 17}, {12, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {11, 16, 17}, {18, 19, 20}, {18, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {12, 16, 17}, {18, 19, 20}, {18, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {10, 14, 15}, {16, 17, 18}, {16, 19, 20}, {17, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {14, 15, 16}, {14, 17, 18}, {2, 19, 20}, {4, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {14, 15, 16}, {14, 17, 18}, {2, 19, 20}, {7, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {14, 15, 16}, {14, 17, 18}, {19, 20, 21}, {19, 22, 23}, {10, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {3, 7, 8}, {9, 10, 11}, {9, 12, 13}, {14, 15, 16}, {14, 17, 18}, {19, 20, 21}, {19, 22, 23}, {24, 25, 26}, {24, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {7, 8, 9}, {7, 10, 11}, {8, 12, 13}, {2, 14, 15}, {9, 16, 17}, {18, 19, 20}, {18, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {7, 8, 9}, {7, 10, 11}, {8, 12, 13}, {14, 15, 16}, {14, 17, 18}, {2, 19, 20}, {3, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {7, 8, 9}, {7, 10, 11}, {8, 12, 13}, {14, 15, 16}, {14, 17, 18}, {2, 19, 20}, {15, 21, 22}, {23, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {7, 8, 9}, {7, 10, 11}, {8, 12, 13}, {14, 15, 16}, {14, 17, 18}, {15, 19, 20}, {21, 22, 23}, {21, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}, {10, 11, 12}, {10, 13, 14}, {1, 15, 16}, {17, 18, 19}, {17, 20, 21}, {2, 22, 23}, {3, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}, {10, 11, 12}, {10, 13, 14}, {1, 15, 16}, {17, 18, 19}, {17, 20, 21}, {2, 22, 23}, {6, 24, 25}, {26, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}, {10, 11, 12}, {10, 13, 14}, {1, 15, 16}, {17, 18, 19}, {17, 20, 21}, {2, 22, 23}, {24, 25, 26}, {24, 27, 28}],
  [{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}, {10, 11, 12}, {10, 13, 14}, {1, 15, 16}, {17, 18, 19}, {17, 20, 21}, {22, 23, 24}, {22, 25, 26}, {6, 27, 28}]]

/-- Line `i` of the file, counted from 1. -/
def line (i : ℕ) : List (Finset (Fin 29)) := flat12.getD (i - 1) []

/-- **The table of the text**: the lines with 0, 1 and 2 remaining edges. -/
def lines0 : List ℕ := [12, 14]
def lines1 : List ℕ := [1, 3, 9, 10, 11, 13, 20]
def lines2 : List ℕ := [2, 4, 7, 15, 18, 19, 27, 28, 29, 34, 42]

/-- **The 33 lines that are left.** -/
def remaining : List ℕ := [5, 6, 8, 16, 17, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 35, 36,
  37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53]

/-- The two tree shapes on 30 rays that the first bound removes (branch sizes (2,1,0) and (1,1,1)). -/
def lines30 : List (List (Finset (Fin 30))) := [
  -- (2, 1, 0)
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {3, 9, 10}, {4, 11, 12}, {5, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}],
  -- (1, 1, 1)
  [{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 7, 8}, {3, 9, 10}, {5, 11, 12}, {7, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}, {24, 25, 26}, {27, 28, 29}]]

/-- **The exclusions of the text**: no uncolourable family of at most 29 rays has the bases of one of the twenty lines (and no others). -/
def TwentyExcluded : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 29 → ∀ i ∈ lines0 ++ lines1 ++ lines2, ¬Arranged x 29 (line i)

/-- **The list is complete** (`flat-data/check.py`, by computer, not proved here): a statement about finite sets only.  Twelve triples on 29 points, every point in one or two of them,
two different triples with at most one common point, and no ring of three or four triples in the graph of bases: then they are a renamed copy of one of the 53 lines. -/
def ListComplete : Prop :=
  ∀ {V : Type} [Fintype V] (T : Finset (Finset V)), Fintype.card V = 29 → T.card = 12 → FlatFits.Linear T →
    (∀ v, 1 ≤ (T.filter fun t => v ∈ t).card ∧ (T.filter fun t => v ∈ t).card ≤ 2) → FlatFits.NoShortRing (FlatFits.baseGraph T) →
      ∃ L ∈ flat12, ∃ e : Fin 29 ↪ V, T = L.toFinset.map (Finset.mapEmbedding e).toEmbedding

/-- **33 patterns are left**: the bases of a ray-critical uncolourable family of 29 rays with exactly twelve bases, every ray in at most two of them, form one of the 33 lines. -/
def OneOf33 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → Fintype.card V = 29 → (∀ v, mul (orthGraph x) v ≤ 2) → ∃ i ∈ remaining, Arranged x 29 (line i)

/-- The same for the two tree shapes on 30 rays. -/
def TwoTreesExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ L ∈ lines30, ¬Arranged x 30 L

/-- **The branch sizes of the text.**  A family with exactly twelve bases, every ray in one or two of them; `N` is 29 or 30.  If no edge remains after deleting the vertex `a` of
degree three and its neighbours, then the graph has no ring of three or four, every edge has exactly one end among the three neighbours of `a`, and these have `1 + bᵢ` edges with
`(b₁, b₂, b₃)` = (2,2,0) or (2,1,1) at 29 rays and (2,1,0) or (1,1,1) at 30 rays, up to order.  (No hypothesis about colourings.) -/
def BranchSizes : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x → (bases (orthGraph x)).card = 12 → (∀ v, 1 ≤ mul (orthGraph x) v ∧ mul (orthGraph x) v ≤ 2) →
    let H := FlatFits.baseGraph (bases (orthGraph x))
    ∀ a, H.degree a = 3 → left H a = ∅ → FlatFits.NoShortRing H ∧ (∀ e ∈ H.edgeFinset, ∃! b, b ∈ e ∧ H.Adj a b) ∧
      ∃ b₁ b₂ b₃, H.neighborFinset a = {b₁, b₂, b₃} ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
        (Fintype.card V = 29 → (H.degree b₁, H.degree b₂, H.degree b₃) = (3, 3, 1) ∨ (H.degree b₁, H.degree b₂, H.degree b₃) = (3, 2, 2)) ∧
        (Fintype.card V = 30 → (H.degree b₁, H.degree b₂, H.degree b₃) = (3, 2, 1) ∨ (H.degree b₁, H.degree b₂, H.degree b₃) = (2, 2, 2))

end OrdinaryInteriors
