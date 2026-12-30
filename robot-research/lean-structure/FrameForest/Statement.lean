import FlatBudget.Statement
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A base as a coordinate frame, and the forest it leaves: definitions

Only definitions.  Source: math-model 033 and 033b (`frame-skeleton/`), by another model.
Proofs: `Forest.lean` (the forest), `Counts.lean` (reconstruction and counts), `Peel.lean`,
`Test.lean` (the colouring test), `Average.lean` and `Few.lean` (033b), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x` (different rays, orthogonal),
`Critical G` (no colouring, and one after deleting any vertex; bases = all triangles), `Needed`
(`lean-rules`); `BowTies.IsRays x` (nonzero vectors on different lines).
-/

open scoped InnerProductSpace
open TriangleRules

namespace FrameForest

/-! ### Vectors: any real or complex inner product space, any orthonormal family as axes -/

section Space
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {ι : Type*}

/-- `u` is interior for the axes `e`: no coordinate is zero. -/
def Interior (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ι : Type*} (e : ι → H) (u : H) : Prop := ∀ i, ⟪e i, u⟫_𝕜 ≠ 0

/-- **A side edge with label `i`**: `u`, `w` are interior, at a right angle, and some nonzero vector
`h` with `i`-th coordinate zero is orthogonal to both (in 3-space `u, w, h` is a base). -/
def Side (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ι : Type*} (e : ι → H) (i : ι) (u w : H) : Prop :=
  Interior 𝕜 e u ∧ Interior 𝕜 e w ∧ ⟪u, w⟫_𝕜 = 0 ∧
    ∃ h : H, h ≠ 0 ∧ ⟪h, u⟫_𝕜 = 0 ∧ ⟪h, w⟫_𝕜 = 0 ∧ ⟪h, e i⟫_𝕜 = 0

/-- The form used in all dimensions: `w` is orthogonal to `u` and lies in the span of `u` and the
axis `e i`.  In dimension three this is the same as `Side` (`side_iff_flip`). -/
def Flip (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ι : Type*} (e : ι → H) (i : ι) (u w : H) : Prop :=
  Interior 𝕜 e u ∧ Interior 𝕜 e w ∧ ⟪u, w⟫_𝕜 = 0 ∧ ∃ a b : 𝕜, w = a • u + b • e i

/-- The share of the `i`-th coordinate: `|⟨e i, u⟩|² / |u|²`. -/
noncomputable def part (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι : Type*} (e : ι → H) (u : H) (i : ι) : ℝ :=
  ‖⟪e i, u⟫_𝕜‖ ^ 2 / ‖u‖ ^ 2

/-- `P²`: the square of the product of the coordinates of the unit vector on the ray of `u`. -/
noncomputable def height (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {ι : Type*} [Fintype ι] (e : ι → H) (u : H) : ℝ := ∏ i, part 𝕜 e u i

/-- Different indices give different lines. -/
def OnDifferentLines (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {V : Type*} (x : V → H) : Prop :=
  ∀ v w, v ≠ w → ∀ r : 𝕜, x w ≠ r • x v

/-- **The side graph** of the rays `x`: joined when there is a side edge between them, in the form
`Flip`.  An edge needs only that its third ray `h` exists as a line, not that it is one of the `x v`. -/
def sideGraph (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ι V : Type*} (e : ι → H) (x : V → H) : SimpleGraph V where
  Adj v w := v ≠ w ∧ ((∃ i, Flip 𝕜 e i (x v) (x w)) ∨ ∃ i, Flip 𝕜 e i (x w) (x v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Space

/-! ### Graphs: a base `b 0, b 1, b 2` as axes

`G` is the graph of all right angles (`orthGraph x`); its bases are its triangles. -/

section Graph
open Classical
variable {V : Type} (G : SimpleGraph V) (b : Fin 3 → V)

/-- No ring of four: two different rays have at most one common perpendicular. -/
def NoSquare : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → False

/-- The rays `b 0, b 1, b 2` form a base. -/
def IsFrame : Prop := ∀ i j, i ≠ j → G.Adj (b i) (b j)

/-- `v` is interior: no axis, and at a right angle to no axis (`inner_iff`: no coordinate is 0). -/
def Inner (v : V) : Prop := ∀ i, v ≠ b i ∧ ¬G.Adj (b i) v

/-- **The side graph inside the system**: two interior rays are joined if they form a base with a
ray of the system that is not interior. -/
def sideEdges : SimpleGraph V where
  Adj v w := Inner G b v ∧ Inner G b w ∧ G.Adj v w ∧ ∃ h, ¬Inner G b h ∧ G.Adj v h ∧ G.Adj w h
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.imp fun _ q => ⟨q.1, q.2.2, q.2.1⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.2.2.1⟩

/-- **Reconstruction**: `Gen G S v` if `v` is obtained from rays in `S` by repeatedly taking the common
perpendicular of two different rays that are already there. -/
inductive Gen (S : Set V) : V → Prop
  | start {v : V} : v ∈ S → Gen S v
  | perp {v u w : V} : Gen S u → Gen S w → u ≠ w → G.Adj v u → G.Adj v w → Gen S v

variable [Fintype V]

/-- The interior rays; their number is `r`. -/
noncomputable def inner : Finset V := {v | Inner G b v}

/-- The bases; their number is `T`. -/
noncomputable def bases : Finset (Finset V) := G.cliqueFinset 3

/-- `k v`: the number of bases through `v`. -/
noncomputable def k (v : V) : ℕ := {t ∈ bases G | v ∈ t}.card

/-- The extra neighbours of `v`: at a right angle, in no common base. -/
noncomputable def extra (v : V) : Finset V := {u | G.Adj v u ∧ ∀ w, ¬(G.Adj v w ∧ G.Adj u w)}

/-- `m v`: the number of extra neighbours. -/
noncomputable def m (v : V) : ℕ := (extra G v).card

/-- The bases without an axis; their number is `b` in the text. -/
noncomputable def residual : Finset (Finset V) := {t ∈ bases G | ∀ i, b i ∉ t}

/-- `D(B)`: the sum over the rays of the base of `m + k - 1`. -/
noncomputable def D (t : Finset V) : ℕ := ∑ v ∈ t, (m G v + (k G v - 1))

/-- Peeling is stuck at the nonempty set `C` of bases without an axis: every interior ray of a member
lies in a second member. -/
structure Stuck (C : Finset (Finset V)) : Prop where
  sub : C ⊆ residual G b
  ne : C.Nonempty
  twice : ∀ t ∈ C, ∀ v ∈ t, Inner G b v → ∃ s ∈ C, s ≠ t ∧ v ∈ s

end Graph

end FrameForest
