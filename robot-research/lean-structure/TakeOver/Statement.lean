import PatternRule.Main

/-!
# The take-over theorem: definitions

Definitions only, no proofs.  Main theorems: `Main.lean`.  General forms: `General.lean`.
Bounds per base from the numbers of neighbours: `Degrees.lean`.  Controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `GraphUncolourable G T`
(`lean-rules`); `Near p v`: the lines of `p` and `v` are less than 45 degrees apart (`StarBases`);
from `PatternRule`: `Indep G D` (no two joined vertices in `D`), `Misses t D` (no vertex of `t` in
`D`: "the base `t` fails"), `outside G t` (the vertices outside `t` joined to a vertex of `t`), and
`dir`, the uniform probability measure on directions.

`G` is a graph (joined = at a right angle; it need not contain all right angles of the rays), `T` a
finite list of bases.  In the theorems on graphs the bases may be any finite sets of vertices.
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace TakeOver

open TriangleRules StarBases PatternRule

/-! ### 1. Neighbours that count -/

section Graph
variable {V : Type}

/-- `u` is private to `v`: every base through `u` contains `v`. -/
def Private (T : Finset (Finset V)) (u v : V) : Prop := ∀ s ∈ T, u ∈ s → v ∈ s

/-- `u` is a neighbour of `v` that counts for the base `t`: joined to `v`, outside `t`, and not
private to `v`.  (A neighbour that lies in no base is private to everybody and never counts.) -/
def Counts (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) (v u : V) : Prop :=
  G.Adj v u ∧ u ∉ t ∧ ¬Private T u v

/-- `d_t(v)`: the number of neighbours of `v` that count for `t`. -/
noncomputable def deg [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V)
    (v : V) : ℕ := Fintype.card {u // Counts G T t v u}

end Graph

/-! ### 2. The event of a base -/

section Space
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `x_v = ⟪p, v⟫² / ‖v‖²`; for a unit vector `p` the squared cosine of the angle between the
lines of `p` and `v`. -/
noncomputable def share (p v : H) : ℝ := ⟪p, v⟫_ℝ ^ 2 / ‖v‖ ^ 2

/-- `x` is a position of the graph `G`: nonzero vectors, joined vertices orthogonal.  Different
vertices may lie on the same line.  (`PatternRule.IsPosition` for any space.) -/
structure Position (G : SimpleGraph V) (x : V → H) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

/-- **The event `E_t`** of the base `t`: the directions `p` that are at least 45 degrees from every
ray `v` of `t` (`p` is in the gap of `t`), and such that every ray `v` of `t` has a neighbour that
counts for `t` and is nearer to `p` than `v`. -/
def Event (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (t : Finset V) : Set H :=
  {p | ∀ v ∈ t, 2 * share p (x v) ≤ ‖p‖ ^ 2 ∧ ∃ u, Counts G T t v u ∧ share p (x v) < share p (x u)}

end Space

/-! ### 3. Three numbers and a graph -/

section Weights
variable {V : Type}

/-- Weights of one base: a constant `a`, a weight `b v` for a neighbour, `c v w` for a pair. -/
@[ext] structure Weights (V : Type) where
  a : ℝ
  b : V → ℝ
  c : V → V → ℝ

/-- No weight is negative. -/
def Weights.NonNeg (w : Weights V) : Prop := 0 ≤ w.a ∧ (∀ v, 0 ≤ w.b v) ∧ ∀ v u, 0 ≤ w.c v u

variable [Fintype V]

/-- The outside neighbours of `t`. -/
noncomputable def nbrs (G : SimpleGraph V) (t : Finset V) : Finset V := {v | v ∈ outside G t}

/-- The (ordered) pairs of different, unjoined outside neighbours at different rays of `t`. -/
noncomputable def pairs (G : SimpleGraph V) (t : Finset V) : Finset (V × V) :=
  {q | q.1 ∉ t ∧ q.2 ∉ t ∧ q.1 ≠ q.2 ∧ ¬G.Adj q.1 q.2 ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ G.Adj a q.1 ∧ G.Adj b q.2}

/-- `φ_t(D) = a + sum of b v over v in D + sum of c v w over v, w in D`. -/
noncomputable def pay (G : SimpleGraph V) (t : Finset V) (w : Weights V) (D : Set V) : ℝ :=
  w.a + ∑ v ∈ nbrs G t with v ∈ D, w.b v + ∑ q ∈ pairs G t with q.1 ∈ D ∧ q.2 ∈ D, w.c q.1 q.2

/-- The cost `g a + k (sum of b) + h (sum of c)` of the weights of the base `t`. -/
noncomputable def cost (g k h : ℝ) (G : SimpleGraph V) (t : Finset V) (w : Weights V) : ℝ :=
  g * w.a + k * ∑ v ∈ nbrs G t, w.b v + h * ∑ q ∈ pairs G t, w.c q.1 q.2

/-- The bases that fail for `D`. -/
noncomputable def failing (T : Finset (Finset V)) (D : Set V) : Finset (Finset V) :=
  {t ∈ T | Misses t D}

/-- Condition (∗): no negative weight, and for every set `D` without two joined vertices the
failing bases together pay at least 1. -/
def Valid (G : SimpleGraph V) (T : Finset (Finset V)) (w : Finset V → Weights V) : Prop :=
  (∀ t ∈ T, (w t).NonNeg) ∧ ∀ D : Set V, Indep G D → 1 ≤ ∑ t ∈ failing T D, pay G t (w t) D

/-- The weights `w` pay for the sets that fail only at `t`: for each of them, `t` pays 1. -/
def PaysAlone (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) (w : Weights V) : Prop :=
  w.NonNeg ∧ ∀ D : Set V, Indep G D → failing T D = {t} → 1 ≤ pay G t w D

/-- The weights `1/2 + (1/2) w`. -/
noncomputable def Weights.half (w : Weights V) : Weights V :=
  ⟨1 / 2 + 1 / 2 * w.a, fun v => 1 / 2 * w.b v, fun v u => 1 / 2 * w.c v u⟩

/-- `VALUE`: the least cost of weights with (∗). -/
noncomputable def value (g k h : ℝ) (G : SimpleGraph V) (T : Finset (Finset V)) : ℝ :=
  sInf {r | ∃ w, Valid G T w ∧ r = ∑ t ∈ T, cost g k h G t (w t)}

/-- `L_t`: the least cost of weights of `t` that pay for the sets that fail only at `t`. -/
noncomputable def least (g k h : ℝ) (G : SimpleGraph V) (T : Finset (Finset V)) (t : Finset V) :
    ℝ := sInf {r | ∃ w, PaysAlone G T t w ∧ r = cost g k h G t w}

end Weights

end TakeOver
