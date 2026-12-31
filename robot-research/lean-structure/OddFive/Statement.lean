import SplitSlots.Statement
import OneFullTriple.Statement

/-!
# An odd incidence cycle with three full triples: definitions (math-model 056an)

Nearly everything is defined elsewhere:
* `SevenStarts.perpGraph ℝ v`: the graph of ALL right angles between different rays of `v : V → H`;
* `SplitSlots.miss`, `nbr`, `ctx`: the bases of the list `T` that miss `x`, the neighbours of `x`, the contexts (bases that miss `x`, without the neighbours of `x`);
* `SplitSlots.Full`, `fulls`: a base without a neighbour of `x`; the full contexts, each triple counted once (they are sets of vertices);
* `SplitSlots.Ring E k c r`: a simple cycle of the incidence graph through `k` contexts and `k` rays;
* `SplitSlots.ColouringAt G T x S`: `S` contains `x`, no two members of `S` are joined, exactly one member in every listed base;
* `SplitSlots.SlotChoice`: independent choices at the slots, only contacts between disjoint bases forbidden;
* `OneFullTriple.IsSelection s`: a selection of rays of the whole space, no two orthogonal rays selected.
-/

namespace OddFive

open SplitSlots

/-- **The binary contexts**: the different bases of the list that miss `x` and contain a neighbour of `x`.  (Two eligible members are left.) -/
def binaries {ι V : Type*} (G : SimpleGraph V) (T : ι → Finset V) (x : V) : Set (Finset V) := {t | x ∉ t ∧ ¬Full G x t ∧ ∃ i, T i = t}

end OddFive
