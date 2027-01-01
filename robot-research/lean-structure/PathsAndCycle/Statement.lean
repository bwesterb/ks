import LooseFull.Statement
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Three paths and at most one cycle after removing pendant bases: statements (094c)

From `LooseFull` (094, 094b): `Flat x`: 29 different rays without a colouring, exactly thirteen bases,
every ray in one or two of them; `bg G`: the graph of the bases, joined if they share a ray; `Full G t`:
every ray of `t` is in two bases; `NoRoot p L`: the run with a full root of greatest profile `p`.
-/

open Classical Finset TriangleRules
open TwoThreefold (bases)
namespace PathsAndCycle
open LooseFull

section graph
variable {W : Type} [Fintype W] (Γ : SimpleGraph W)

/-- `g` chooses for every vertex of degree three a neighbour of degree one. -/
def Pendant (g : W → W) : Prop := ∀ v, Γ.degree v = 3 → Γ.Adj v (g v) ∧ Γ.degree (g v) = 1

/-- What is left when the chosen neighbours are deleted. -/
def Rest (g : W → W) : Set W := {w | ¬∃ v, Γ.degree v = 3 ∧ g v = w}

/-- The graph that is left. -/
abbrev rest (g : W → W) : SimpleGraph (Rest Γ g) := Γ.induce (Rest Γ g)

/-- A component that is a path; one vertex is allowed. -/
def IsPathPart {U : Type} {Δ : SimpleGraph U} (c : Δ.ConnectedComponent) : Prop :=
  ∃ m, Nonempty (c.toSimpleGraph ≃g SimpleGraph.pathGraph (m + 1))

/-- **The shape** in the theorem of 094c. -/
structure Shape (g : W → W) : Prop where
  /-- exactly three components are paths -/
  three_paths : Nat.card {c : (rest Γ g).ConnectedComponent // IsPathPart c} = 3
  /-- every other component is a cycle of length five through nine -/
  cycle : ∀ c : (rest Γ g).ConnectedComponent, ¬IsPathPart c →
    ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph k)
  /-- there is at most one other component -/
  one_cycle : ∀ c c' : (rest Γ g).ConnectedComponent, ¬IsPathPart c → ¬IsPathPart c' → c = c'
  /-- at most two paths have only one vertex -/
  singles : Nat.card {c : (rest Γ g).ConnectedComponent // Nat.card c.supp = 1} ≤ 2
  /-- the places where a neighbour was deleted are vertices of degree two of the rest -/
  attach : ∀ v, Γ.degree v = 3 → ∃ h : v ∈ Rest Γ g, (rest Γ g).degree ⟨v, h⟩ = 2
  /-- no two of these places are joined -/
  apart : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w
  /-- there are at most three of them, and as many deleted vertices -/
  at_most : (univ.filter fun v => Γ.degree v = 3).card ≤ 3
  different : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → g v = g w → v = w

end graph

/-- **094c, first part**: every full base has a neighbour that shares a ray with no other base. -/
def FullHasPendant : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ F : Bas (orthGraph x),
  Full (orthGraph x) F.1 → ∃ B, (bg (orthGraph x)).Adj F B ∧ (bg (orthGraph x)).degree B = 1

/-- **094c, second part**: for every choice of one such neighbour for each full base (and there is a
choice), the rest has the shape. -/
def ThreePathsOneCycle : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x →
  (∃ g, Pendant (bg (orthGraph x)) g) ∧ ∀ g, Pendant (bg (orthGraph x)) g → Shape (bg (orthGraph x)) g

/-- **The run of 094c §1**: root of profile 111, a greatest one, at most two loose bases; no record
survives.  (That the records cover all such families is part of this hypothesis.) -/
def Run094c : Prop := NoRoot [1,1,1] (· < 3)

end PathsAndCycle
