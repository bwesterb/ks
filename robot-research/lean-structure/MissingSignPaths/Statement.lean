import EveryDeletion.Main
import TwoThreefold.Statement

/-!
# A missing sign forces alternating paths (math-model 107p): statements

From other libraries: `RayCritical x`: nonzero vectors on different lines in Euclidean 3-space without a colouring, and without any single ray there is a colouring; `orthGraph x`: the graph of
ALL right angles; `Base G a b c`: three pairwise joined rays; `bases G`: the set of all of them, `mul G v`: their number at `v`; `IsOneFailure G S F`: `F 0, F 1, F 2` is a base, `S` is
independent, contains no `F i`, and meets every other base; `reached x S`: the rays found from `S` by common perpendiculars; `cosField x`: the field `K` of the squared cosines of all rays;
`partField x S`: the field `L` of those of the rays of `S`. -/

open scoped InnerProductSpace Classical
open TriangleRules OneFailure
open TwoThreefold (bases mul)

namespace MissingSignPaths

variable {V : Type}

/-- The interiors: no coordinate in `F` is zero. -/
def Interior (x : V → E) (F : Fin 3 → V) (v : V) : Prop := ∀ i, ⟪x (F i), x v⟫_ℝ ≠ 0

/-- **The graph of the text**: two interiors are joined if they form a base with a member of `S`. -/
def sideGraph (x : V → E) (S : Set V) (F : Fin 3 → V) : SimpleGraph {v // Interior x F v} where
  Adj y z := ∃ s ∈ S, Base (orthGraph x) s y.1 z.1
  symm := ⟨fun _ _ ⟨s, hs, h⟩ => ⟨s, hs, h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => h.2.2.ne rfl⟩

/-- The hypotheses: every member of `S` lies in a coordinate plane (so it is at a right angle to an axis), `S` generates, and the fields are different. -/
structure Loss [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop where
  crit : OneCut.RayCritical x
  fail : IsOneFailure (orthGraph x) S F
  generates : SevenPairs.reached x S = Set.univ
  planes : ∀ s ∈ S, ∃ i, (orthGraph x).Adj (F i) s
  fields : CosineField.cosField x ≠ LinearRelations.partField x S

/-- **The graph is a union of induced paths with labels that alternate between two planes.** -/
structure IsPaths [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V) : Prop where
  acyclic : (sideGraph x S F).IsAcyclic
  degree : ∀ y, (sideGraph x S F).degree y ≤ 2
  /-- two interiors of one path are at a right angle only if they are on a side -/
  induced : ∀ y z, (sideGraph x S F).Reachable y z → (orthGraph x).Adj y.1 z.1 → (sideGraph x S F).Adj y z
  /-- the two sides at an interior have blockers in different planes -/
  alternate : ∀ y z z' : {v // Interior x F v}, ∀ s ∈ S, ∀ s' ∈ S, Base (orthGraph x) s y.1 z.1 → Base (orthGraph x) s' y.1 z'.1 → z ≠ z' → ∀ i, ¬((orthGraph x).Adj (F i) s ∧ (orthGraph x).Adj (F i) s')
  /-- a path with at least two sides has no blocker in one of the planes -/
  twoLabels : ∀ y z z', (sideGraph x S F).Adj y z → (sideGraph x S F).Adj y z' → z ≠ z' → ∃ m, ∀ w w' : {v // Interior x F v}, (sideGraph x S F).Reachable y w → ∀ s ∈ S, Base (orthGraph x) s w.1 w'.1 →
    ¬(orthGraph x).Adj (F m) s

/-- The number of paths. -/
noncomputable def numPaths [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V) : ℕ := Fintype.card (sideGraph x S F).ConnectedComponent

/-- **The theorem of 107p**, for at least seven rays in `S` and any number of rays. -/
def Theorem107p : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), Loss x S F → 7 ≤ S.ncard → IsPaths x S F ∧
  numPaths x S F + (2 + S.ncard + (bases (orthGraph x)).card) = Fintype.card V ∧ 3 ≤ numPaths x S F ∧
  (4 ≤ numPaths x S F ∨ ∃ i j, i ≠ j ∧ 2 ≤ mul (orthGraph x) (F i) ∧ 2 ≤ mul (orthGraph x) (F j)) ∧ S.ncard + (bases (orthGraph x)).card + 5 ≤ Fintype.card V

end MissingSignPaths
