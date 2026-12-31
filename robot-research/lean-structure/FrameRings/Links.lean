import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Graphs with slots at the points and bijections on the links: definitions (math-model 060, section 3)

Definitions only.  `H` is a graph (finite or not), `S` the type of slots, the same at every point; in the text
`S = Fin 3`.  Theorems: `GraphLemma.lean`.
-/

namespace FrameRings

variable {W S : Type*}

/-- A bijection of the slots for each orientation of each link of `H`, inverse to each other. -/
structure Links (H : SimpleGraph W) (S : Type*) where
  /-- the bijection from the slots at the first point to the slots at the second -/
  map : W → W → Equiv.Perm S
  inv : ∀ a b, H.Adj a b → map b a = (map a b)⁻¹

/-- The transport along a walk: the bijections of its links, one after the other. -/
def Links.along {H : SimpleGraph W} (σ : Links H S) : ∀ {a b : W}, H.Walk a b → Equiv.Perm S
  | _, _, .nil => 1
  | a, _, .cons (v := w) _ p => σ.along p * σ.map a w

/-- The permutation moves every slot.  For three slots: it is a three-cycle (`movesAll_iff`). -/
def MovesAll (π : Equiv.Perm S) : Prop := ∀ i, π i ≠ i

/-- One slot `s a` at every point `a`, and every link takes the chosen slot to the chosen slot. -/
def Consistent {H : SimpleGraph W} (σ : Links H S) (s : W → S) : Prop :=
  ∀ a b, H.Adj a b → σ.map a b (s a) = s b

/-- Deleting any one point leaves any two others joined by a walk. -/
def NoCut (H : SimpleGraph W) : Prop :=
  ∀ v, (H.comap (Subtype.val : {w // w ≠ v} → W)).Preconnected

end FrameRings
