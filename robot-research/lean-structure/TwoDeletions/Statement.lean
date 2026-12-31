import Smallest.Reduction
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# One or two deletions before a proper three-colouring (math-model 049zzm): definitions

Definitions only.  Theorems for every graph: `Graph.lean`; the five integer systems: `Main.lean` (searches: `Search.lean`, `Check.lean`; data: `Data.lean`); axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x`: ALL right angles between the rays `x v`; `IsKS x`: nonzero vectors on different lines, without a KS colouring (all orthogonal triples count);
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T`; `Critical G`: the same for ALL triangles of `G`, and `G - v` has a KS colouring for every vertex `v`.
A *base* is a triangle.  (The name `TwoHoles` was already in use for 052d.)
-/

open TriangleRules

namespace TwoDeletions

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- **`D` is a deletion set**: without `D` there is a proper three-colouring. -/
def Deletes (D : Finset V) : Prop := (G.induce {v | v ∉ D}).Colorable 3

/-- **An obstruction**: the graph induced on `S` has no proper three-colouring. -/
def Obstruction (S : Finset V) : Prop := ¬(G.induce {v | v ∈ S}).Colorable 3

/-- An obstruction that is minimal for inclusion. -/
def CriticalObstruction (S : Finset V) : Prop := Obstruction G S ∧ ∀ v ∈ S, ¬Obstruction G (S.erase v)

open Classical in
/-- The bases. -/
noncomputable def bases : Finset (Finset V) := G.cliqueFinset 3

/-- The number of bases through `v`, in the whole graph. -/
noncomputable def through (v : V) : ℕ := ((bases G).filter fun t => v ∈ t).card

/-- The weight of a deleted set. -/
noncomputable def weight (D : Finset V) : ℕ := ∑ v ∈ D, through G v

/-- **`d`**: the least number of deleted vertices. -/
def MinDeletions (d : ℕ) : Prop := IsLeast {k | ∃ D, Deletes G D ∧ D.card = k} d

/-- **`w`**: the least weight of a deletion set. -/
def MinWeight (w : ℕ) : Prop := IsLeast {k | ∃ D, Deletes G D ∧ weight G D = k} w

/-- **The graph `H`**: `x` and `y` are joined if the pair is a deletion set. -/
def pairGraph : SimpleGraph V where
  Adj x y := x ≠ y ∧ Deletes G {x, y}
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end

/-- **A row of the table**: `n` rays with exactly `T` bases, KS-uncolourable, ray-critical, with these `d` and `w`. -/
structure Row {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (n T d w : ℕ) : Prop where
  rays : Fintype.card V = n
  ks : IsKS x
  critical : Critical (orthGraph x)
  bases : (bases (orthGraph x)).card = T
  deletions : MinDeletions (orthGraph x) d
  weight : MinWeight (orthGraph x) w

end TwoDeletions
