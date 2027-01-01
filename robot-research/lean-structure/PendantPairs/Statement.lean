import PathsAndCycle.Statement
import SlidingBasis.Statement

/-! # Two pendant neighbours at every full base (math-model 094e): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bg G`: the graph of the bases, joined if they share a
ray; `NoRoot p L`: the run with a full root of greatest profile `p` and a number of loose bases in `L`; `IsPathPart c`: the component `c` is a path, one vertex allowed;
`SlidingBasis.TwoPendants`: the theorem, in the form in which 097g uses it. -/

open Classical Finset TriangleRules
open TwoThreefold (bases)
open LooseFull PathsAndCycle

namespace PendantPairs

/-- **The three runs of 094e**: a root of profile 011, a greatest one, and exactly `j` loose bases; nothing is left. -/
def Runs094e : Prop := ∀ j ≤ 2, NoRoot [0,1,1] (· = j)

section graph
variable {W : Type} [Fintype W] (Γ : SimpleGraph W)

/-- `g`, `g'` choose two different neighbours of degree one for every vertex of degree three. -/
structure Pair (g g' : W → W) : Prop where
  one : Pendant Γ g
  two : Pendant Γ g'
  ne : ∀ v, Γ.degree v = 3 → g v ≠ g' v

/-- What is left when both are deleted. -/
def Rest2 (g g' : W → W) : Set W := {w | ¬∃ v, Γ.degree v = 3 ∧ (g v = w ∨ g' v = w)}

/-- The graph that is left. -/
abbrev rest2 (g g' : W → W) : SimpleGraph (Rest2 Γ g g') := Γ.induce (Rest2 Γ g g')

variable {Γ} in
/-- **The pair `(n, a)`** of a component: its order, and how many of its vertices had degree three. -/
noncomputable def code {g g' : W → W} (c : (rest2 Γ g g').ConnectedComponent) : ℕ × ℕ := (Fintype.card c, (univ.filter fun v : c => Γ.degree v.1.1 = 3).card)

/-- **The conditions of section 2** on three pairs `P` and a cycle length `c` (0: no cycle). -/
structure Code (P : Multiset (ℕ × ℕ)) (c : ℕ) : Prop where
  three : P.card = 3
  pairs : ∀ p ∈ P, 1 ≤ p.1 ∧ p.2 ≤ min 2 (p.1 - 1)
  cycle : c = 0 ∨ 5 ≤ c ∧ c ≤ 9
  total : (P.map fun p => p.1 + 2 * p.2).sum + c = 13
  singles : P.count (1, 0) ≤ 2

/-- **The shape of what is left**: three paths and at most one cycle; the former full vertices are ends of paths, no two are joined; the numbers satisfy the conditions of section 2. -/
structure Shape2 (g g' : W → W) : Prop where
  three_paths : Nat.card {c : (rest2 Γ g g').ConnectedComponent // IsPathPart c} = 3
  cycle : ∀ c : (rest2 Γ g g').ConnectedComponent, ¬IsPathPart c → ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ Nonempty (c.toSimpleGraph ≃g SimpleGraph.cycleGraph k)
  one_cycle : ∀ c c' : (rest2 Γ g g').ConnectedComponent, ¬IsPathPart c → ¬IsPathPart c' → c = c'
  ends : ∀ v, Γ.degree v = 3 → ∃ h : v ∈ Rest2 Γ g g', (rest2 Γ g g').degree ⟨v, h⟩ = 1 ∧ IsPathPart ((rest2 Γ g g').connectedComponentMk ⟨v, h⟩)
  apart : ∀ v w, Γ.degree v = 3 → Γ.degree w = 3 → ¬Γ.Adj v w
  code : Code ((univ.filter fun c : (rest2 Γ g g').ConnectedComponent => IsPathPart c).val.map code)
    (∑ c ∈ univ.filter (fun c : (rest2 Γ g g').ConnectedComponent => ¬IsPathPart c), Fintype.card c)

end graph

/-- **The second statement of 094e**: there is a choice of two pendant neighbours for each full base, and for every choice the rest has the shape. -/
def Shapes : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → (∃ g g', Pair (bg (orthGraph x)) g g') ∧ ∀ g g', Pair (bg (orthGraph x)) g g' → Shape2 (bg (orthGraph x)) g g'

end PendantPairs
