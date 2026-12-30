import NoFourfold.Statement
import Smallest.System
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Seven starting rays beyond any base: definitions and statements

Only definitions and statements (as `Prop`s).  Source: math-model 034
(`skeleton-general/034-seven-starting-rays.md`) and the part "Getting rid of the planes" of 033, by
another model.  Proofs: `Closure.lean` (the graph lemma, interior starts), `Listed.lean` (what
criticality gives), `Table.lean`, `Blocks.lean` (bases and right angles per step), `Charge.lean` (the
inequality from areas), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`), `Critical`,
`IsSmallestKS` (`lean-rules`); `BowTies.IsRays x` (nonzero vectors on different lines); `NoSquare G` (no
ring of four; `NoFourfold`).
-/

open scoped InnerProductSpace

namespace SevenStarts

open TriangleRules

/-! ### 1. Building rays from known ones -/

section Graph
variable {V : Type*}

/-- `Built G K v`: the vertex `v` is obtained from the set `K` by repeating one step: *a vertex joined to
two different vertices that we have is added*.  For `G = orthGraph x` in 3-space the step is "take the
common perpendicular of two rays" (`common_perpendicular` in `Main.lean`: it is the only one). -/
inductive Built (G : SimpleGraph V) (K : Set V) : V → Prop
  | known {v} : v ∈ K → Built G K v
  | step {a b v} : Built G K a → Built G K b → a ≠ b → G.Adj v a → G.Adj v b → Built G K v

/-- The hypotheses of the graph lemma: connected, every vertex in a triangle, every vertex with at least
three neighbours. -/
structure Rich (G : SimpleGraph V) : Prop where
  connected : G.Connected
  in_triangle : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  three : ∀ v a b, ∃ w, G.Adj v w ∧ w ≠ a ∧ w ≠ b

/-- `v` is interior for the base `B`: not in `B` and joined to no member of `B`.  For the graph of right
angles: no coordinate of the ray `v` in the frame `B` is zero (`interior_iff` in `Main.lean`). -/
def Interior (G : SimpleGraph V) (B : Finset V) (v : V) : Prop := v ∉ B ∧ ∀ b ∈ B, ¬G.Adj v b

/-- **A list of required bases that is ray-critical**: `T` is a list of triangles of `H`; no set of
vertices without two joined ones meets all of them; and for every vertex `q` there is such a set without
`q` that meets all those that do not contain `q`.  `H` and `T` need not contain all right angles and
all bases.  With `T` = all triangles this is `Critical H` (`listed_of_critical`). -/
structure RayCritical (H : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  tri : ∀ t ∈ T, H.IsNClique 3 t
  uncol : ∀ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬H.Adj v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c
  needed : ∀ q, ∃ c : Set V, q ∉ c ∧ (∀ v ∈ c, ∀ w ∈ c, ¬H.Adj v w) ∧
    ∀ t ∈ T, q ∉ t → ∃ v ∈ t, v ∈ c

end Graph

/-! ### 2. Statements -/

/-- **The graph lemma.**  `G` as in `Rich`, `K` any nonempty set of known vertices.  Some set `D` of further
starts gives everything, and `3 |D|` is at most the number of vertices that `K` alone does not give.
Real or complex, any dimension: only the graph is used. -/
def GraphLemma : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Rich G → ∀ K : Set V, K.Nonempty →
    ∃ D : Finset V, (∀ v ∈ D, ¬Built G K v) ∧ (∀ v, Built G (K ∪ D) v) ∧
      3 * D.card + {v | Built G K v}.ncard ≤ Fintype.card V

/-- **Interior starts.**  `G` as in `Rich` without a ring of four, `B` a triangle: at most `(n-3)/3`
further starts, all interior. -/
def InteriorStarts : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Rich G → NoFourfold.NoSquare G →
    ∀ B : Finset V, G.IsNClique 3 B → ∃ D : Finset V, (∀ v ∈ D, Interior G B v) ∧
      (∀ v, Built G (B ∪ D : Set V) v) ∧ 3 * D.card + 3 ≤ Fintype.card V

/-- **The theorem (math-model 034).**  `x` a finite set of at most 30 rays of real 3-space, `H` a list
of right angles among them and `T` a list of bases that is ray-critical, `B` any base (listed or not).
Then at most seven further rays, none with a zero coordinate in the frame `B`, give together with `B`
all rays by repeated common perpendiculars. -/
def SevenTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V ≤ 30 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 7 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

/-- The sharper form that the proof gives, to 34 rays: `3 |D| + 7 ≤ n` for `n ≤ 32` (so at most six
for `n = 27`, seven for 28 to 30, eight for 31 and 32), and at most nine for `n = 33, 34`. -/
def SharperTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V ≤ 34 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 9 ∧
      (Fintype.card V ≤ 32 → 3 * D.card + 7 ≤ Fintype.card V) ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

/-- **What the known rays determine.**  Two sets of rays `x`, `y` with the same names, where every right
angle of `x` is one of `y`: if they agree (as lines) on a set `K` that builds everything, they agree. -/
def Determined : Prop :=
  ∀ {V : Type} (x y : V → E), BowTies.IsRays x → BowTies.IsRays y → orthGraph x ≤ orthGraph y →
    ∀ K : Set V, (∀ v, Built (orthGraph x) K v) → (∀ v ∈ K, ∃ r : ℝ, y v = r • x v) →
      ∀ v, ∃ r : ℝ, y v = r • x v

end SevenStarts
