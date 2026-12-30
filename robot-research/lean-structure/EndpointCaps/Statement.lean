import EndPrices.Statement
import FlatBudget.Statement

/-!
# Caps on extra right angles with three kinds of rays: definitions and statements

Only definitions and statements (as `Prop`s).  Sources: math-model 031
(`flat-continuation/031-endpoint-capacities.md`) and math-model 029b
(`lower-extras/029b-unequal-bases.md`), by another model.  Proofs: `Count.lean`,
`Certificate.lean`, `Centres.lean`, `Rows.lean`, `MainA.lean`, `Lines.lean` (031); `Arcs.lean`, `Three.lean`,
`Unequal.lean` (029b); `Main.lean`.

`G` is a graph (joined = at a right angle); it need not contain all right angles of the rays.

*Part A (031).*  The bases are the triangles of `G`.  From `EndPrices.Statement`: `bases G`,
`IsShared G v` (in at least two bases; "centre" in the text), `Flat G` (every ray in one base or two),
`partners G v`, `mates G v`, `zz G v` (`z`), `mm G v` (`m`), `qq G v` (`q`); `ThreeLoose.numExtra G`: the
number of extra pairs, those in no base; `IsEmbedding G x`: nonzero vectors of 3-space, different vertices
on different lines, joined vertices orthogonal; `GraphUncolourable G T`: every set of vertices without two
joined ones misses some `t ∈ T`.

*Part B (029b).*  `T` is a finite list of triangles of `G`; from `FlatBudget.Statement`: `Flat T`, `Linear T`,
`numExtra G T` (`E`), `numPairs T` (`W`), `numShared T` (`w`), `sharedIn T t` (the shared rays of `t`).
-/

namespace EndpointCaps

open Classical TriangleRules
open EndPrices
open ThreeLoose (numExtra)

section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The number of bases with exactly `i` shared rays.  `numWith G 0` is `ℓ`, the number of loose bases. -/
noncomputable def numWith (i : ℕ) : ℕ := {t ∈ bases G | ({u ∈ t | IsShared G u} : Finset V).card = i}.card

/-- No extra pair joins two shared rays. -/
def NoCentrePair : Prop := ∀ v u, Partner G v u → IsShared G v → ¬IsShared G u

end Graph

/-! ### Part A: 11 bases on 29 rays (math-model 031) -/

/-- The assumptions of 031: a graph with an embedding in 3-space, no colouring, every ray in one base or
two, 29 rays and 11 bases (= triangles). -/
structure Eleven {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E) : Prop where
  emb : IsEmbedding G x
  uncol : GraphUncolourable G (bases G)
  flat : EndPrices.Flat G
  rays : Fintype.card V = 29
  card : (bases G).card = 11

/-- **The possible structures**, by the numbers of bases with 0, 1, 2, 3 shared rays: line 1, 2, 3, 4 or 5,
6, 7 of `flat11.txt`. -/
def ProfileTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Eleven G x →
    (numWith G 0, numWith G 1, numWith G 2, numWith G 3) ∈
      ({(6, 3, 1, 1), (5, 5, 0, 1), (6, 2, 3, 0), (5, 4, 2, 0), (4, 6, 1, 0), (3, 8, 0, 0)} :
        Finset (ℕ × ℕ × ℕ × ℕ))

/-- **At most 39 extra pairs** (031). -/
def CapTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Eleven G x → numExtra G ≤ 39

/-- **At most 38 on line 6** (exactly one base with two shared rays, none with three). -/
def LineSixTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Eleven G x →
    numWith G 2 = 1 → numWith G 3 = 0 → numExtra G ≤ 38

/-- **At most 38 on lines 4 and 5** (two bases with two shared rays, none with three) if no extra pair joins
two shared rays. -/
def LineFourFiveTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Eleven G x →
    numWith G 2 = 2 → numWith G 3 = 0 → NoCentrePair G → numExtra G ≤ 38

/-! ### Part B: unequal degrees (math-model 029b) -/

/-- `D`: the sum of `|q(B) - q(C)|` over the pairs of bases `{B, C}` with a common ray, `q(B)` the number of
shared rays of `B`.  Written as half the sum over ordered pairs. -/
noncomputable def imbalance {V : Type} (T : Finset (Finset V)) : ℕ :=
  (∑ s ∈ T, ∑ t ∈ T, if s ≠ t ∧ (s ∩ t).Nonempty then
    Nat.dist (FlatBudget.sharedIn T s).card (FlatBudget.sharedIn T t).card else 0) / 2

/-- **029b**: `311048 E + 231628 W + 158840 w - 39710 D ≥ 10⁷`, for any number of bases. -/
def UnequalTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x → (∀ t ∈ T, G.IsNClique 3 t) → FlatBudget.Linear T → FlatBudget.Flat T →
    GraphUncolourable G T →
    10 ^ 7 + 39710 * imbalance T ≤
      311048 * FlatBudget.numExtra G T + 231628 * FlatBudget.numPairs T + 158840 * FlatBudget.numShared T

end EndpointCaps
