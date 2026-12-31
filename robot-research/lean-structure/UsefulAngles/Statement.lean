import HigherCounts.Statement
import AlternatingPaths.Statement

/-!
# Right angles that leave only four or five interior bases: definitions and statements (math-model 086)

Definitions and statements (as `Prop`s) only.  Theorems: `Count.lean` (section 1), `Frame.lean` (section 2), `Lines.lean` (section 3), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: the graph of ALL right angles.  For a graph `G`: `EndPrices.bases G`: ALL triangles;
`NoSquare G`: no ring of four (true for real rays); `Flat G`: every vertex is in one base or in two; `IsShared G v`: `v` is in two bases (*ordinary*; the others are *private*); `Partner G v u`: joined, in no common
base (an *extra pair*); `zz`, `mm`, `qq`: the numbers `z`, `m`, `q` of ordinary mates, extra neighbours, ordinary extra neighbours; `kk = z + m + q`; `numExtra G`: the number `E` of extra pairs, the edges of
`extraGraph G`; `numShared G`: the number `O` of ordinary rays.  `IsFrame a b c`: orthonormal; `OffPlanes a b c v`: `v` is at a right angle to none of the three axes; `interiorBases x T a b c`: the members of `T` whose
rays are all of this kind.  `Arranged x 29 L`: the bases of `x` are exactly those of `L`, renamed; `OrdinaryInteriors.line i`: line `i` of `flat12.txt`.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open EndPrices (bases IsShared zz mm qq kk NoSquare Flat numShared)
open ThreeLoose (numExtra extraGraph)

namespace UsefulAngles

/-! ### 1. The inequality -/

/-- **The table of charges**, for `k ≥ 1`: `charge s o k` is what a ray with `k(x) = k` gives to an extra pair; `s`: the ray itself is ordinary, `o`: the other end is ordinary. -/
def charge : Bool → Bool → ℕ → ℤ
  | false, false, k => if k ≤ 2 then -1 else if k = 3 then 0 else if k ≤ 5 then 1 else 2
  | true, true, k => max (-1) (min ((k : ℤ) - 3) 2)
  | true, false, k => min 2 ((k : ℤ) - 1)
  | false, true, k => max (-2) (min ((k : ℤ) - 5) 2)

/-- The weight of an extra pair: `min(4, (k(x) + k(y) - 6)₊)`. -/
def weight (k l : ℕ) : ℤ := min 4 (max 0 ((k : ℤ) + l - 6))

section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- What `v` gives to the pair `v u`. -/
noncomputable def give (v u : V) : ℤ := charge (decide (IsShared G v)) (decide (IsShared G u)) (kk G v)

/-- The weight of a pair. -/
noncomputable def pairWeight : Sym2 V → ℤ := Sym2.lift ⟨fun v u => weight (kk G v) (kk G u), fun v u => by simp only [weight, add_comm (kk G v : ℤ)]⟩

/-- The sum of the two charges of a pair. -/
noncomputable def pairCharge : Sym2 V → ℤ := Sym2.lift ⟨fun v u => give G v u + give G u v, fun v u => add_comm _ _⟩

/-- `W`: the sum of the weights of the extra pairs. -/
noncomputable def totalWeight : ℤ := ∑ e ∈ (extraGraph G).edgeFinset, pairWeight G e

/-- The signed sum of all charges. -/
noncomputable def totalCharge : ℤ := ∑ e ∈ (extraGraph G).edgeFinset, pairCharge G e

/-- `ℓ`: the number of loose bases, those without an ordinary ray. -/
noncomputable def loose : ℕ := {t ∈ bases G | ∀ v ∈ t, ¬IsShared G v}.card

/-- `δ`: the sum of `(z - 2)₊` over the ordinary rays. -/
noncomputable def delta : ℕ := ∑ v with IsShared G v, (zz G v - 2)

/-- `C`: the number of ordinary rays with `m = q = 1`. -/
noncomputable def corr : ℕ := (Finset.univ.filter fun v => IsShared G v ∧ mm G v = 1 ∧ qq G v = 1).card

/-- The right side of (1): `4E - 15T + 12O - 3ℓ - δ - C`. -/
noncomputable def lower : ℤ := 4 * numExtra G - 15 * (bases G).card + 12 * numShared G - 3 * loose G - delta G - corr G

/-- The bases that miss `v` and contain a neighbour of `v`. -/
noncomputable def near (v : V) : Finset (Finset V) := {t ∈ bases G | v ∉ t ∧ ∃ w ∈ t, G.Adj v w}

/-- The bases without a neighbour of `v` or of `u`. -/
noncomputable def avoid (v u : V) : Finset (Finset V) := {t ∈ bases G | ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w}

end

/-- **The theorem of section 1** and its stronger form with the signed charges: any flat system of real rays with all its right angles, coloured or not. -/
def Inequality : Prop := ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x → Flat (orthGraph x) → lower (orthGraph x) ≤ totalCharge (orthGraph x) ∧ totalCharge (orthGraph x) ≤ totalWeight (orthGraph x)

/-- **The sets behind `k`**: `k(v)` counts the bases that miss `v` and contain a neighbour of `v`; for an extra pair these sets are disjoint and the others are the `T - k(v) - k(u)` bases that avoid all neighbours of both ends;
they contain neither end. -/
def NearSets : Prop := ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x → Flat (orthGraph x) →
  (∀ v, (near (orthGraph x) v).card = kk (orthGraph x) v) ∧ ∀ v u, Partner (orthGraph x) v u → Disjoint (near (orthGraph x) v) (near (orthGraph x) u) ∧
    kk (orthGraph x) v + kk (orthGraph x) u + (avoid (orthGraph x) v u).card = (bases (orthGraph x)).card ∧ ∀ t ∈ avoid (orthGraph x) v u, v ∉ t ∧ u ∉ t

/-! ### 2. The frame -/

/-- `a b c` is a frame with `p` on the first axis and `q` on the second. -/
structure FrameOn (p q a b c : E) : Prop where
  frame : IsFrame a b c
  first : ∃ r : ℝ, r ≠ 0 ∧ p = r • a
  second : ∃ r : ℝ, r ≠ 0 ∧ q = r • b

/-- **Interior bases**: an uncolourable flat system, an extra pair `v u`, a frame on it: no ray is on the third axis; there are at least four interior bases, each avoids all neighbours of both ends, and so `k(v) + k(u) ≤ T - 4`. -/
def FourInterior : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Flat (orthGraph x) → ∀ v u, Partner (orthGraph x) v u → ∀ a b c, FrameOn (x v) (x u) a b c →
  (∀ w, ¬∃ r : ℝ, x w = r • c) ∧ 4 ≤ (AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c).ncard ∧
  AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c ⊆ avoid (orthGraph x) v u ∧ kk (orthGraph x) v + kk (orthGraph x) u + 4 ≤ (bases (orthGraph x)).card

/-- The number of interior bases is four or five in every frame on the pair `v u`. -/
def Useful {V : Type} [Fintype V] (x : V → E) (v u : V) : Prop :=
  Partner (orthGraph x) v u ∧ ∀ a b c, FrameOn (x v) (x u) a b c → (AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c).ncard = 4 ∨ (AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c).ncard = 5

/-- **Twelve bases**: a positive weight is one or two; then there are four or five interior bases.  Weight two: exactly four.  Weight one and exactly four: exactly one more base avoids the neighbours of both ends, and it has a ray
at a right angle to the third axis. -/
def TwelveBases : Prop := ∀ {V : Type} [Fintype V] (x : V → E), HigherCounts.Flat12 x → ∀ v u, Partner (orthGraph x) v u → 0 < weight (kk (orthGraph x) v) (kk (orthGraph x) u) →
  Useful x v u ∧ (weight (kk (orthGraph x) v) (kk (orthGraph x) u) = 1 ∨ weight (kk (orthGraph x) v) (kk (orthGraph x) u) = 2) ∧ ∀ a b c, FrameOn (x v) (x u) a b c →
    (weight (kk (orthGraph x) v) (kk (orthGraph x) u) = 2 → (AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c).ncard = 4) ∧
    (weight (kk (orthGraph x) v) (kk (orthGraph x) u) = 1 → (AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c).ncard = 4 →
      ∃ t, {s | s ∈ avoid (orthGraph x) v u ∧ s ∉ AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c} = {t} ∧ ∃ w ∈ t, ⟪c, x w⟫_ℝ = 0)

/-- **Weight two: the six paths of 056aw are compulsory.**  The four interior bases are `D 0, …, D 3`; `D i` misses the closed octant `i` and has exactly one ray `p i j` in each other octant `j`; for every two of them a path of
right angles joins `p i j` to `p j i`, alternating between the octants `i` and `j`; the lengths satisfy all conclusions of 056aw. -/
def SixPaths : Prop := ∀ {V : Type} [Fintype V] (x : V → E), HigherCounts.Flat12 x → ∀ v u, Partner (orthGraph x) v u → weight (kk (orthGraph x) v) (kk (orthGraph x) u) = 2 → ∀ a b c, FrameOn (x v) (x u) a b c →
  ∃ (D : Fin 4 → Finset V) (p : Fin 4 → Fin 4 → V), Function.Injective D ∧ Set.range D = AlternatingPaths.interiorBases x (bases (orthGraph x)) a b c ∧
    (∀ i, ∀ w ∈ D i, w ∉ AlternatingPaths.selected x a b c i) ∧ (∀ i j, i ≠ j → p i j ∈ D i ∧ ∀ w ∈ D i, w ∈ AlternatingPaths.selected x a b c j ↔ w = p i j) ∧
    (∀ i j, i ≠ j → (AlternatingPaths.pairGraph x a b c i j).Reachable (p i j) (p j i)) ∧ AlternatingPaths.LengthBounds (AlternatingPaths.len x a b c p)

/-- **The systems of the text**: uncolourable, exactly twelve bases, 29 rays, every ray in one base or in two. -/
structure Twelve29 {V : Type} [Fintype V] (x : V → E) : Prop where
  flat12 : HigherCounts.Flat12 x
  order : Fintype.card V = 29

/-- **066i** (computer-assisted, a named hypothesis; library `OrdinaryMatching`, with `Covered` for `Twelve29`): the extra pairs of ordinary rays form a matching; at each of their ends there is one ordinary mate and no other
extra neighbour, or no ordinary mate and just one other extra neighbour, which is private. -/
def OrdinaryPairs : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Twelve29 x →
  (∀ v u w, IsShared (orthGraph x) v → IsShared (orthGraph x) u → IsShared (orthGraph x) w → Partner (orthGraph x) v u → Partner (orthGraph x) v w → u = w) ∧
  ∀ v u, IsShared (orthGraph x) v → IsShared (orthGraph x) u → Partner (orthGraph x) v u →
    zz (orthGraph x) v = 1 ∧ mm (orthGraph x) v = 1 ∧ qq (orthGraph x) v = 1 ∨ zz (orthGraph x) v = 0 ∧ mm (orthGraph x) v = 2 ∧ qq (orthGraph x) v = 1

/-- `v u` has one of the types with total charge one: `P,P` with `k = 3,4` or `3,5`; `O,P` with `2,5`, `3,4` or `4,4`. -/
def OneUnit {V : Type} [Fintype V] (G : SimpleGraph V) (v u : V) : Prop :=
  ¬IsShared G v ∧ ¬IsShared G u ∧ kk G v = 3 ∧ (kk G u = 4 ∨ kk G u = 5) ∨ IsShared G v ∧ ¬IsShared G u ∧ (kk G v = 2 ∧ kk G u = 5 ∨ kk G v = 3 ∧ kk G u = 4 ∨ kk G v = 4 ∧ kk G u = 4)

/-- `v u` has one of the types with total charge two: `P,P` with `4,4`; `O,P` with `3,5`. -/
def TwoUnits {V : Type} [Fintype V] (G : SimpleGraph V) (v u : V) : Prop :=
  ¬IsShared G v ∧ ¬IsShared G u ∧ kk G v = 4 ∧ kk G u = 4 ∨ IsShared G v ∧ ¬IsShared G u ∧ kk G v = 3 ∧ kk G u = 5

/-- One of the seven types, in one of the two orders. -/
def SevenTypes {V : Type} [Fintype V] (G : SimpleGraph V) (v u : V) : Prop := OneUnit G v u ∨ OneUnit G u v ∨ TwoUnits G v u ∨ TwoUnits G u v

/-- **The table of types**: the total charge is one, two, or not positive, and the types are exactly the listed ones. -/
def Types : Prop := ∀ {V : Type} [Fintype V] (x : V → E), Twelve29 x → ∀ v u, Partner (orthGraph x) v u →
  (give (orthGraph x) v u + give (orthGraph x) u v = 1 ↔ OneUnit (orthGraph x) v u ∨ OneUnit (orthGraph x) u v) ∧
  (give (orthGraph x) v u + give (orthGraph x) u v = 2 ↔ TwoUnits (orthGraph x) v u ∨ TwoUnits (orthGraph x) u v) ∧ give (orthGraph x) v u + give (orthGraph x) u v ≤ 2

/-! ### 3. The table -/

/-- The extra pairs of the seven types. -/
noncomputable def typed {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) := {e ∈ (extraGraph G).edgeFinset | ∃ v u, e = s(v, u) ∧ SevenTypes G v u}

/-- The extra pairs with four or five interior bases in every frame on them. -/
noncomputable def useful {V : Type} [Fintype V] (x : V → E) : Finset (Sym2 V) := {e ∈ (extraGraph (orthGraph x)).edgeFinset | ∃ v u, e = s(v, u) ∧ Useful x v u}

/-- **The number of ordinary rays with one ordinary mate**, `c` of the text. -/
noncomputable def oneMate {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := (Finset.univ.filter fun v => IsShared G v ∧ zz G v = 1).card

/-- One line of the table: number, `ℓ`, `δ`, `c`, lower bound for `E`. -/
structure Entry where
  (i l d c e : ℕ)

/-- `B = 4E - 96 - 3ℓ - δ - c`. -/
def Entry.B (r : Entry) : ℤ := 4 * r.e - 96 - 3 * r.l - r.d - r.c

/-- **The table.** -/
def table : List Entry := [⟨31, 2, 0, 4, 27⟩, ⟨32, 2, 0, 2, 27⟩, ⟨33, 1, 0, 2, 28⟩, ⟨39, 2, 0, 2, 27⟩, ⟨40, 2, 0, 4, 27⟩, ⟨41, 2, 0, 6, 28⟩, ⟨43, 2, 1, 1, 27⟩, ⟨44, 1, 0, 4, 28⟩, ⟨45, 0, 0, 2, 29⟩, ⟨46, 2, 0, 0, 27⟩,
  ⟨47, 2, 1, 3, 27⟩, ⟨48, 2, 0, 4, 27⟩, ⟨49, 1, 0, 6, 28⟩, ⟨50, 1, 1, 1, 27⟩, ⟨51, 1, 0, 2, 28⟩, ⟨52, 0, 0, 0, 29⟩, ⟨53, 0, 0, 4, 29⟩]

/-- The columns `B` and "pairs at least". -/
def columns : List (ℤ × ℤ) := [(2, 1), (4, 2), (11, 6), (4, 2), (2, 1), (4, 2), (4, 2), (9, 5), (18, 9), (6, 3), (2, 1), (2, 1), (7, 4), (7, 4), (11, 6), (20, 10), (16, 8)]

/-- The two further lines of the last remark. -/
def further : List Entry := [⟨26, 3, 0, 4, 27⟩, ⟨30, 3, 0, 4, 27⟩]

/-- **What the table says about a line**, if `x` has at least `r.e` extra pairs: at least `B/2` extra pairs of the seven types, at least `B` if none has two units; all are useful; every further extra pair adds four to `B`; and if
no two ordinary rays form an extra pair, `c` can be added. -/
def Says (r : Entry) : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → OrdinaryInteriors.Arranged x 29 (OrdinaryInteriors.line r.i) → ∀ more : ℕ, r.e + more ≤ numExtra (orthGraph x) →
  typed (orthGraph x) ⊆ useful x ∧ r.B + 4 * more ≤ 2 * (typed (orthGraph x)).card ∧
  ((∀ v u, Partner (orthGraph x) v u → ¬TwoUnits (orthGraph x) v u) → r.B + 4 * more ≤ (typed (orthGraph x)).card) ∧
  ((∀ v u, Partner (orthGraph x) v u → IsShared (orthGraph x) v → ¬IsShared (orthGraph x) u) → r.B + r.c + 4 * more ≤ 2 * (typed (orthGraph x)).card)

/-- **The head of the text**: line `i` has at least `n` useful extra pairs. -/
def UsefulPairs (i n : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → OrdinaryInteriors.Arranged x 29 (OrdinaryInteriors.line i) → n ≤ (useful x).card

end UsefulAngles
