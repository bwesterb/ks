import OneFailure.Statement
import IslandField.Statement
import ForcedCosts.Main
import NineTransfer.Statement
import ForcedOne.Statement
import TenDetermine.Statement

/-!
# How many rays can one selection fail to reconstruct?  Definitions (math-model 064c)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From earlier libraries: `E` (Euclidean 3-space); `OneCut.RayCritical x` (the vectors `x v` are nonzero, on different lines, have no colouring, and have one as soon as
any one ray is deleted); `orthGraph x` (all right angles; its triangles are the bases); `Cutting.bases x` (all bases); `OneFailure.IsOneFailure G S F` (`S` is
independent and meets every base except `F`); `SevenPairs.reached x S` (**the closure** of `S`); `IslandField.Positive x S` (the rays of `S` can be oriented with all
mutual inner products positive, as on an island).

In the text `R = reached x S` and `O = outside x S`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace UnreachedComponent

variable {V : Type}

/-- **`O`**, the rays that `S` does not reach. -/
def outside (x : V → E) (S : Set V) : Set V := (SevenPairs.reached x S)ᶜ

/-- `c` is **a colouring of the rays in `Y`** (the set of the 1s): a part of `Y`, no right angle inside, a member in every base that consists of rays of `Y`. -/
structure ColoursOn (G : SimpleGraph V) (Y c : Set V) : Prop where
  sub : c ⊆ Y
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b
  meets : ∀ a ∈ Y, ∀ b ∈ Y, ∀ d ∈ Y, OneFailure.Base G a b d → a ∈ c ∨ b ∈ c ∨ d ∈ c

/-- `Y` **forces `u` to one**. -/
def ForcesOne (G : SimpleGraph V) (Y : Set V) (u : V) : Prop := ∀ c, ColoursOn G Y c → u ∈ c

/-! ### The graph on `O` with its matching (sections 1 and 2), without geometry -/

/-- The graph on the set `O`, with the missed base `A` and the partner map `μ` (`μ v = v`: no partner; only for members of `A`).  A *pair* is `v`, `μ v`. -/
structure Outer (G : SimpleGraph V) (O A : Set V) (μ : V → V) : Prop where
  axes : A ⊆ O
  base : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b
  /-- the only triangle in `O` is `A` -/
  tri : ∀ a ∈ O, ∀ b ∈ O, ∀ c ∈ O, G.Adj a b → G.Adj a c → G.Adj b c → a ∈ A
  square : ∀ a ∈ O, ∀ b ∈ O, ∀ c ∈ O, ∀ d ∈ O, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a
  maps : ∀ v ∈ O, μ v ∈ O
  inv : ∀ v ∈ O, μ (μ v) = v
  adj : ∀ v ∈ O, μ v ≠ v → G.Adj v (μ v)
  /-- the pairs cover every vertex outside `A`, and never consist of two axes -/
  mate : ∀ v ∈ O, v ∉ A → μ v ≠ v
  axis : ∀ a ∈ A, μ a ∈ A → μ a = a
  /-- two neighbours in `O` -/
  degree : ∀ v ∈ O, ∀ n, ∃ u ∈ O, u ≠ n ∧ G.Adj v u

/-- The axis `a` is **not available**: no independent part of `O` contains `a` and a member of every pair. -/
def Shut (G : SimpleGraph V) (O : Set V) (μ : V → V) (a : V) : Prop :=
  ∀ T ⊆ O, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) → a ∈ T → ∃ v ∈ O, μ v ≠ v ∧ v ∉ T ∧ μ v ∉ T

/-- **An unsuccessful word**: `U` is the set of the vertices whose label is one.  No independent part of `O` avoids `U`, meets `A`, and contains a member of every
pair outside `U`. -/
def Unsuccessful (G : SimpleGraph V) (O A : Set V) (μ : V → V) (U : Set V) : Prop :=
  ∀ T ⊆ O, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) → (∀ v ∈ T, v ∉ U) → (∃ a ∈ A, a ∈ T) → ∃ v ∈ O, μ v ≠ v ∧ v ∉ U ∧ v ∉ T ∧ μ v ∉ T

/-- The label of `v` **can be one**: it is one in some unsuccessful word (`U` contains with each vertex its partner) in which not all axis labels are one.  In the text: `v` is not in
the output of the type test. -/
def CanBeOne (G : SimpleGraph V) (O A : Set V) (μ : V → V) (v : V) : Prop :=
  ∃ U ⊆ O, (∀ w ∈ U, μ w ∈ U) ∧ v ∈ U ∧ (∃ a ∈ A, a ∉ U) ∧ Unsuccessful G O A μ U

/-! ### The graphs that remain

A list of edges on the numbers `0, 1, ...`: `0`, `1`, `2` are the axes (their three edges are included). -/

/-- `L` occurs in `G` on the set `O`: the numbers below `m` name the members of `O`, each once, `0`, `1`, `2` are the axes, and all edges of `L` are right angles.  (There may be more.) -/
def Occurs (G : SimpleGraph V) (O A : Set V) (m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∃ φ : ℕ → V, Set.BijOn φ {i | i < m} O ∧ φ '' {i | i < 3} = A ∧ ∀ e ∈ L, G.Adj (φ e.1) (φ e.2)

/-- The same with **exactly** these edges. -/
def Exactly (G : SimpleGraph V) (O A : Set V) (m : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  ∃ φ : ℕ → V, Set.BijOn φ {i | i < m} O ∧ φ '' {i | i < 3} = A ∧ ∀ i < m, ∀ j < m, (G.Adj (φ i) (φ j) ↔ (i, j) ∈ L ∨ (j, i) ∈ L)

/-- `m = 7`: `A` with a pentagon `0, 4, 3, 5, 6` at the axis `0`. -/
def pentagon : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 4), (3, 4), (3, 5), (0, 6), (5, 6)]

/-- `m = 10` (the graph of the text; `a b c d e f g h i j` = 6 4 2 9 7 3 1 8 5 0). -/
def graph10 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (3, 4), (2, 5), (4, 5), (1, 6), (5, 7), (6, 7), (4, 8), (6, 8), (0, 9), (8, 9)]

/-- `m = 11` (the graph of the text; `a b c d e f g h i j k` = 8 9 1 4 6 10 2 0 7 3 5). -/
def graph11 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2), (2, 4), (3, 4), (1, 5), (3, 6), (5, 6), (4, 7), (0, 8), (6, 8), (7, 8), (5, 9), (7, 9), (3, 10), (9, 10)]

/-- `m = 12` (the graph of the text; `a b c d e f g h i j k l` = 3 11 7 4 5 9 0 6 8 2 10 1). -/
def graph12 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 6), (2, 7), (6, 7), (3, 8), (5, 8), (1, 9), (8, 9), (4, 10), (5, 10), (0, 11), (10, 11)]

/-- `m = 12`: a second graph, which only the positive products exclude. -/
def graph12' : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (4, 7), (5, 7), (6, 7), (1, 8), (6, 8), (3, 9), (5, 9), (8, 9), (2, 10), (6, 10), (3, 11), (4, 11), (10, 11)]

/-! ### The computer searches used: only ever hypotheses -/

/-- **Everything that is not proved here.**  The first four are those of 064 (`OneFailure.recover`: `S` with one ray of `F` generates); then 037b, 056bk (ten bases that force a one: 24 rays),
056bm and 056bl (a forced zero on at most 21 rays needs eleven bases). -/
structure Searches : Prop where
  zeroRule : LinearRelations.ForcedZeroRule
  placement : SevenPairs.NoPlacement
  eight : EightPairs.NoSigns 14
  nine : TenDetermine.NineSearch
  one : ForcedOne.OneNeeds 23
  ten : ForcedCosts.TenRays
  external : NineTransfer.ExternalNine
  zero : ForcedCosts.ZeroBases 21 11

end UnreachedComponent
