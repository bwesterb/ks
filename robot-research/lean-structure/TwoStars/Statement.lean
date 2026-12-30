import NoFourfold.Statement
import NoFourfold.Count

/-!
# Two disjoint stars of three bases: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 020 (`threefold/020-two-stars.md`).
Proofs: `Numbers.lean`, `Count.lean`, `Main.lean`.  Controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`)
(`lean-rules`); `IsRays x` (nonzero, on different lines; `BowTies`); `dir`, the uniform probability
measure on directions (`PatternRule`); and from `NoFourfold` (math-model 019), for a list `T` of bases:
* `through T v`: the listed bases that contain `v`;  `leaves T v`: the other rays of these bases;
* `Extra G T v u`: `v u` is a right angle and no listed base contains both;
* `e G T P Q`: the number of pairs `(a, b)`, `a` in `P`, `b` in `Q`, that are extra;
* `Event G T x v`: the directions at which `v` is the strongest ray of some listed base and is
  beaten by a ray that may beat it (`strength of v` = |cos| of the angle to `v`).

`T` need not contain all bases, and there may be rays in no listed base: these are never counted.
-/

open scoped InnerProductSpace

namespace TwoStars

open Classical TriangleRules
open NoFourfold (through leaves Extra e Event)
open PatternRule (dir)

variable {V : Type}

/-- Eleven bases on exactly 29 rays; each of `v`, `w` lies in three of them, none contains both.
So the bases are two disjoint stars of three bases and five loose bases. -/
structure IsTwoStars (x : V → E) (T : Finset (Finset V)) (v w : V) : Prop where
  rays : BowTies.IsRays x
  base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  eleven : T.card = 11
  cover : (T.biUnion id).card = 29
  three₁ : (through T v).card = 3
  three₂ : (through T w).card = 3
  apart : ∀ t ∈ T, v ∈ t → w ∉ t

/-- The bases that contain neither centre (the loose bases). -/
noncomputable def loose (T : Finset (Finset V)) (v w : V) : Finset (Finset V) :=
  {t ∈ T | v ∉ t ∧ w ∉ t}

/-- The rays of the loose bases. -/
noncomputable def looseRays (T : Finset (Finset V)) (v w : V) : Finset V := (loose T v w).biUnion id

/-- `m`, `t` of the text: the number of loose bases with a ray at a right angle to the centre `c`. -/
noncomputable def touched (x : V → E) (T : Finset (Finset V)) (v w c : V) : ℕ :=
  ((loose T v w).filter fun o => ∃ u ∈ o, Extra (orthGraph x) T c u).card

/-- `j` of the text: the number of right angles between a leaf of `v` and a leaf of `w`. -/
noncomputable def leafPairs (x : V → E) (T : Finset (Finset V)) (v w : V) : ℕ :=
  e (orthGraph x) T (leaves T v) (leaves T w)

/-- The number of right angles between a leaf of the centre `c` and a ray of a loose base. -/
noncomputable def leafLoose (x : V → E) (T : Finset (Finset V)) (v w c : V) : ℕ :=
  e (orthGraph x) T (leaves T c) (looseRays T v w)

/-- The unordered pairs of loose bases with a right angle between them (at most 10). -/
noncomputable def joined (x : V → E) (T : Finset (Finset V)) (v w : V) : Finset (Finset (Finset V)) :=
  ((loose T v w).powersetCard 2).filter fun q =>
    ∃ s ∈ q, ∃ t ∈ q, s ≠ t ∧ ∃ a ∈ s, ∃ b ∈ t, Extra (orthGraph x) T a b

/-- The graph of the extra pairs of covered rays. -/
def extraGraph (x : V → E) (T : Finset (Finset V)) : SimpleGraph V where
  Adj a b := Extra (orthGraph x) T a b ∧ a ∈ T.biUnion id ∧ b ∈ T.biUnion id
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.1.ne rfl⟩

/-- `E` of the text: the number of extra pairs (unordered) of covered rays. -/
noncomputable def numExtra [Fintype V] (x : V → E) (T : Finset (Finset V)) : ℕ :=
  (extraGraph x T).edgeFinset.card

/-- **What remains** when `v` is the centre that meets a leaf of the other star:
* the centres are not at a right angle; `v` is at a right angle to exactly one leaf of `w`; `w` to no
  leaf of `v`;
* `(m, t, j)` is `(1,2,4)`, `(2,2,3)` or `(2,2,4)`, and `E` is 39, or 36, or 36 or 37;
* the *missing* pairs: `E` is `41 - 2m - 2t + j` minus the joins missing between loose bases and
  minus what the leaves of `v` and `w` lack from `15 - 3m` and `15 - 3t` right angles to loose bases;
  nothing is missing in the first two rows, at most one in the third. -/
structure Remains [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V) : Prop where
  centres : ⟪x v, x w⟫_ℝ ≠ 0
  leaf : ∃! u, u ∈ leaves T w ∧ ⟪x v, x u⟫_ℝ = 0
  no_leaf : ∀ u ∈ leaves T v, ⟪x w, x u⟫_ℝ ≠ 0
  row : ∃ miss,
    ((touched x T v w v = 1 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss = 0) ∨
      (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 3 ∧ miss = 0) ∨
      (touched x T v w v = 2 ∧ touched x T v w w = 2 ∧ leafPairs x T v w = 4 ∧ miss ≤ 1)) ∧
    (joined x T v w).card + leafLoose x T v w v + leafLoose x T v w w + miss =
      10 + (15 - 3 * touched x T v w v) + (15 - 3 * touched x T v w w) ∧
    numExtra x T + miss =
      41 + leafPairs x T v w - 2 * touched x T v w v - 2 * touched x T v w w

/-- **Theorem (math-model 020).**  If two disjoint stars and five loose bases have no colouring, then
`Remains` holds for `v, w` or for `w, v`. -/
def TwoStarsTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V), IsTwoStars x T v w →
    GraphUncolourable (orthGraph x) T → Remains x T v w ∨ Remains x T w v

/-- **At least 36 extra pairs, at least nine of the ten pairs of loose bases joined.** -/
def Corollary : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V), IsTwoStars x T v w →
    GraphUncolourable (orthGraph x) T → 36 ≤ numExtra x T ∧ 9 ≤ (joined x T v w).card

/-- The allowance for a ray in one base with `d` extra neighbours: `0.0155524` for each of the first two,
`0.002624` for each further one. -/
noncomputable def allow (d : ℕ) : ℝ := min (0.0155524 * d) (0.0258568 + 0.002624 * d)

/-- **The total with savings.**  Every ray other than `v`, `w` stays within its allowance; and for any
set `S` of such rays, what they save together is at most `0.00583021`. -/
def Savings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (v w : V), IsTwoStars x T v w →
    GraphUncolourable (orthGraph x) T →
    (∀ u ∈ T.biUnion id, u ≠ v → u ≠ w →
      dir.real (Event (orthGraph x) T x u) ≤ allow (e (orthGraph x) T {u} (T.biUnion id))) ∧
    ∀ S ⊆ T.biUnion id, v ∉ S → w ∉ S →
      ∑ u ∈ S, (allow (e (orthGraph x) T {u} (T.biUnion id)) - dir.real (Event (orthGraph x) T x u))
        ≤ 0.00583021

end TwoStars
