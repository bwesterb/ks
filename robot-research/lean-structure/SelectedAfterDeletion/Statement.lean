import SelectionCode.Twelve

/-!
# Which rays can be 1 after one deletion (math-model 068 and 068b): definitions

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.  From other libraries: `IsKS x` (different rays, no colouring), `orthGraph x` (all right angles), `bases G` (all triangles),
`GraphUncolourable G T`, `OneCut.RayCritical x` (`IsKS x`, and without any one ray there is a colouring).
-/

open scoped InnerProductSpace

namespace SelectedAfterDeletion

open Classical TriangleRules
open TwoThreefold (bases)

noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- **A row of `D_v`**: `S` is the set of selected rays of a colouring of all rays but `v`: no two joined, one in every base that misses `v`. -/
structure Row (v : V) (S : Set V) : Prop where
  off : v ∉ S
  ind : ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b
  hit : ∀ t ∈ bases G, v ∉ t → ∃ a ∈ t, a ∈ S

/-- **`H(u)`**: the deletions after which `u` can be 1. -/
def H (u : V) : Finset V := {v | ∃ S, Row G v S ∧ u ∈ S}

/-- `M(S)`: the bases without a selected ray. -/
def missed (S : Set V) : Finset (Finset V) := {t ∈ bases G | ∀ a ∈ t, a ∉ S}

/-- The bases that miss `u`; `k` is their number. -/
def avoid (u : V) : Finset (Finset V) := {t ∈ bases G | u ∉ t}

/-- The bases through `u`; `r` is their number. -/
def through (u : V) : Finset (Finset V) := {t ∈ bases G | u ∈ t}

/-- The neighbours of `u` (all right angles); `d` is their number. -/
def nbr (u : V) : Finset V := {a | G.Adj u a}

/-- Two different rays have at most one common neighbour (in space: their common perpendicular). -/
def OneCommon {V : Type} (G : SimpleGraph V) : Prop := ∀ a b, a ≠ b → ∀ w w', G.Adj w a → G.Adj w b → G.Adj w' a → G.Adj w' b → w = w'

/-- **The table of 068b**: the number of deletions guaranteed when `k` bases avoid the ray, for at most `n` rays. -/
def guaranteed (n k : ℕ) : ℕ :=
  match k with
  | 9 => 13
  | 10 => 12
  | 11 => 10
  | 12 => 9
  | 13 => 7
  | 14 => 5
  | 15 => 3
  | 16 => if n ≤ 30 then 3 else 1
  | _ => 0

end

end SelectedAfterDeletion
