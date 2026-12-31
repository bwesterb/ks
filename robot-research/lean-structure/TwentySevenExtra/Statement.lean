import TenAway.Statement
import TwentySevenExtra.Records

/-!
# Twenty-seven extra pairs on 30 rays with twelve flat bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.  Source: math-model 056w (`base-types/056w-twenty-seven-extra-pairs.md`), by another model.

From other libraries: `x : V → E` the rays, vectors of Euclidean 3-space; `G` a graph of right angles; `T` the list of bases; `IsEmbedding G x` (rays not zero, on different lines, joined
ones orthogonal); `GraphUncolourable G T`; `Shared T v` (in two bases: a *centre*), `priv T` (the *private* rays, in one base); `ex G T v` = **m** (extra neighbours), `extraGraph G T` (the
extra pairs), `numExtra G T` = **E**; `surplus G T` = **H** `= ∑ (m - 2)₊` over the private rays; `ones G T t` (private rays of the base `t` with `m = 1`, "deficits"); `codes T` (how many
centres have the code `00, 10, 11, 20, 21, 22`).  `TenAway.Listed x G T`: the systems of the theorem (embedded, twelve bases on 30 rays, each ray in one or two, ray-critical uncolourable).
`TenAway.TwoCases`: such a system with `E = 26` has neither of the code lists `10 20 20 20 21 22` (the tree) and `11 11 11 20 21 21` (the pentagon).
-/

open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules
open NoFourfold (Shared)
open FlatBudget (extraGraph numExtra)
open ReflectedRepairs (ex priv surplus)
open TenAway (Listed)

/-! ### Section 2: the tree -/

/-- **A leaf**: `y` lies in a second base, other than `D`, in which no other ray is shared. -/
def Leaf {V : Type} (T : Finset (Finset V)) (D : Finset V) (y : V) : Prop := ∃ F ∈ T, F ≠ D ∧ y ∈ F ∧ ∀ u ∈ F, u ≠ y → ¬Shared T u

/-- **The middle of the tree**: two bases `{c, a, b}`, `{c, d, e}` of shared rays; `a`, `d`, `e` are leaves.  (`c` is the text's `x`.) -/
structure Hub {V : Type} (T : Finset (Finset V)) (c a b d e : V) : Prop where
  ne : a ≠ b ∧ d ≠ e ∧ c ≠ a ∧ c ≠ b ∧ c ≠ d ∧ c ≠ e
  shared : Shared T c ∧ Shared T a ∧ Shared T b ∧ Shared T d ∧ Shared T e
  one : ({c, a, b} : Finset V) ∈ T
  two : ({c, d, e} : Finset V) ∈ T
  diff : ({c, a, b} : Finset V) ≠ {c, d, e}
  leaf : Leaf T {c, a, b} a ∧ Leaf T {c, d, e} d ∧ Leaf T {c, d, e} e

/-- **The tree does not occur** at 26 extra pairs. -/
def TreeExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), Listed x G T → numExtra G T = 26 →
  BlockedCandidates.codes T ≠ [0, 1, 0, 3, 1, 1]

/-! ### Section 3: the pentagon -/

/-- The twelve core rays in the order `x₀, …, x₄, f₀, …, f₄, u, v` of the text (`y` for the text's `x`, `w` for its `v`). -/
def ray {V : Type} (y f : Fin 5 → V) (u w : V) : Fin 12 → V := ![y 0, y 1, y 2, y 3, y 4, f 0, f 1, f 2, f 3, f 4, u, w]

/-- **The pentagon with one leaf**: the twelve bases are `{yᵢ, yᵢ₊₁, fᵢ}` (`i` modulo 5), `{f₀, u, w}` and six loose ones, `L 0, …, L 5`; the twelve core rays are different and in no loose
base, the loose bases are disjoint. -/
structure Core {V : Type} (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (L : Fin 6 → Finset V) : Prop where
  ring : ∀ i, ({y i, y (i + 1), f i} : Finset V) ∈ T
  leaf : ({f 0, u, w} : Finset V) ∈ T
  loose : ∀ j, L j ∈ T
  all : ∀ t ∈ T, (∃ i, t = {y i, y (i + 1), f i}) ∨ t = {f 0, u, w} ∨ ∃ j, t = L j
  inj : Function.Injective (ray y f u w)
  apart : ∀ j k, ray y f u w k ∉ L j
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)

section
variable {V : Type} [Fintype V]

/-- `δ(z)`. -/
noncomputable def low (G : SimpleGraph V) (T : Finset (Finset V)) (z : V) : ℕ := if ex G T z = 1 then 1 else 0

/-- **The record** `[H, m(x₀), …, m(x₄), m(f₀), δ(f₁), …, δ(f₄), δ(u) + δ(v), n₁, n₂, n₃]` of a labelled system. -/
noncomputable def recordOf (G : SimpleGraph V) (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (L : Fin 6 → Finset V) : List ℕ :=
  [surplus G T, ex G T (y 0), ex G T (y 1), ex G T (y 2), ex G T (y 3), ex G T (y 4), ex G T (f 0), low G T (f 1), low G T (f 2), low G T (f 3), low G T (f 4),
    low G T u + low G T w, ({j | BlockedCandidates.ones G T (L j) = 1} : Finset (Fin 6)).card, ({j | BlockedCandidates.ones G T (L j) = 2} : Finset (Fin 6)).card, ({j | BlockedCandidates.ones G T (L j) = 3} : Finset (Fin 6)).card]

/-- The square of the cosine of the angle between two rays. -/
noncomputable def csq (x : V → E) (a b : V) : ℝ := ⟪x a, x b⟫_ℝ ^ 2 / (‖x a‖ ^ 2 * ‖x b‖ ^ 2)

/-- The number of loose rays at a right angle to `a`: the *capacity* `c_a` of a core ray. -/
noncomputable def cross (G : SimpleGraph V) (L : Fin 6 → Finset V) (a : V) : ℕ := {v ∈ Finset.univ.biUnion L | G.Adj a v}.card

/-- A choice of core rays (by their numbers) that meets each of the six core bases once and contains no extra pair. -/
def Choice (G : SimpleGraph V) (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (S : Finset (Fin 12)) : Prop :=
  (∀ A ∈ ({{0, 1, 5}, {1, 2, 6}, {2, 3, 7}, {3, 4, 8}, {4, 0, 9}, {5, 10, 11}} : Finset (Finset (Fin 12))), (S ∩ A).card = 1) ∧
    ∀ i ∈ S, ∀ j ∈ S, ¬(extraGraph G T).Adj (ray y f u w i) (ray y f u w j)
end

/-- **The angle calculation of section 3** (`pentagon_cells.cpp`, on the inequalities (1) of 056t and (5) of 056t; named hypothesis): every labelled pentagon with 26 extra pairs has one of the
844 records, and one of the 83 if `p + q + 3 p q ≤ 1`, where `p`, `q` are the squares of the cosines between `f₀` and `x₄`, `x₂`. -/
def AngleRecords : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), Listed x G T → numExtra G T = 26 →
  ∀ (y f : Fin 5 → V) (u w : V) (L : Fin 6 → Finset V), Core T y f u w L → recordOf G T y f u w L ∈ records ∧
    (csq x (f 0) (y 4) + csq x (f 0) (y 2) + 3 * (csq x (f 0) (y 4) * csq x (f 0) (y 2)) ≤ 1 → recordOf G T y f u w L ∈ tripleRecords)

/-! ### Sections 4 and 5 -/

/-- The internal extra pairs of the core are those of type `k`: `0` none, `1` only `f₂, u`, `2` only `x₃, u`. -/
def Internal {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (k : Fin 3) : Prop :=
  ∀ i j : Fin 12, (extraGraph G T).Adj (ray y f u w i) (ray y f u w j) ↔ (k = 1 ∧ ((i = 7 ∧ j = 10) ∨ (i = 10 ∧ j = 7))) ∨ (k = 2 ∧ ((i = 3 ∧ j = 10) ∨ (i = 10 ∧ j = 3)))

/-- **What the crossing search of section 5 is given**: an embedded uncolourable system with the bases of the pentagon, 26 extra pairs, one at least at every private ray, one of the records,
one of the three types, condition (2) for every choice, and `x₂, x₄, f₀` block all of one loose base only if the record is one of the 83. -/
structure Crossing {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (L : Fin 6 → Finset V) (k : Fin 3) : Prop where
  emb : IsEmbedding G x
  tri : ∀ t ∈ T, G.IsNClique 3 t
  core : Core T y f u w L
  unc : GraphUncolourable G T
  pairs : numExtra G T = 26
  pos : ∀ v ∈ priv T, 1 ≤ ex G T v
  record : recordOf G T y f u w L ∈ records
  type : Internal G T y f u w k
  caps : ∀ S, Choice G T y f u w S → 3 ≤ ∑ i ∈ S, cross G L (ray y f u w i) ∧ 2 ≤ {i ∈ S | 0 < cross G L (ray y f u w i)}.card
  block : (∃ j, ∀ v ∈ L j, G.Adj (y 2) v ∨ G.Adj (y 4) v ∨ G.Adj (f 0) v) → recordOf G T y f u w L ∈ tripleRecords

/-- **The crossing search of section 5** (`pentagon_loose.hpp`, `pentagon_crossings.cpp`, `squared_intervals.hpp`; named hypothesis): there is no such system. -/
def CrossingsRefuted : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) (y f : Fin 5 → V) (u w : V) (L : Fin 6 → Finset V) (k : Fin 3),
  ¬Crossing x G T y f u w L k

/-- **The pentagon does not occur** at 26 extra pairs. -/
def PentagonExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), Listed x G T → numExtra G T = 26 →
  BlockedCandidates.codes T ≠ [0, 0, 3, 1, 2, 0]

/-- **What is assumed for 056w**: the lemma on three winners of 056r, section 3, and the two calculations. -/
structure Calculations : Prop where
  winners : BlockedCandidates.ThreeWinners BlockedCandidates.jText
  angles : AngleRecords
  crossings : CrossingsRefuted

end TwentySevenExtra
