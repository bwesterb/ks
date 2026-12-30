import NoFourfold.Statement

/-!
# A budget of extra right angles for flat systems.  Definitions and statements

Only definitions and statements (as `Prop`s).  Sources: math-model 013 (`flat/013-flat-pair-budget.md`)
and math-model 015 (`stability/015-winner-stability.md`), by another model; both build on 011 and on the
selection rule of Kirchweger, Peitl and Szeider.  Proofs: `Share.lean` (shares of the sphere),
`Cover.lean` (who beats whom), `Budget.lean` (013), `Match.lean` (ten vertices of degree three),
`Stability.lean` (015), `Main.lean`.

`G` is a graph (joined = at a right angle; it need not contain all right angles of the rays), `T` a
finite list of bases: triangles of `G`.  From other libraries: `IsEmbedding G x` (nonzero vectors of
3-space, different vertices on different lines, joined vertices orthogonal), `GraphUncolourable G T`
(every set of vertices without two joined ones misses some `t ∈ T`), `TakeOver.Position G x` (as
`IsEmbedding`, but different vertices may lie on one line), `TakeOver.deg G T t v`; from `NoFourfold`:
`Covered T v` (in a base), `Shared T v` (in two or more), `through T v` (the bases through `v`),
`Extra G T v u` (joined, in no common base).
-/

open scoped InnerProductSpace

namespace FlatBudget

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)

section Graph
variable {V : Type} [Fintype V]

/-- Any two bases have at most one ray in common.  (Automatic for bases of different rays in 3-space:
`linear_of_embedding`.) -/
def Linear (T : Finset (Finset V)) : Prop := ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (s ∩ t).card ≤ 1

/-- Flat: every ray lies in at most two bases. -/
def Flat (T : Finset (Finset V)) : Prop := ∀ v, (through T v).card ≤ 2

/-- The extra pairs, as a graph: both rays lie in bases, but in no common one. -/
def extraGraph (G : SimpleGraph V) (T : Finset (Finset V)) : SimpleGraph V where
  Adj v u := Extra G T v u ∧ Covered T v ∧ Covered T u
  symm := ⟨fun _ _ h => ⟨⟨h.1.1.symm, fun t ht hu hv => h.1.2 t ht hv hu⟩, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1.1⟩

/-- `E`: the number of extra pairs (right angles outside the bases, between rays that lie in bases). -/
noncomputable def numExtra (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  (extraGraph G T).edgeFinset.card

/-- The shared rays of the base `t`; their number is `d(t)`. -/
noncomputable def sharedIn (T : Finset (Finset V)) (t : Finset V) : Finset V := {v ∈ t | Shared T v}

/-- `W`: the number of pairs of shared rays in a common base, `∑ d(t) (d(t) - 1) / 2`. -/
noncomputable def numPairs (T : Finset (Finset V)) : ℕ := ∑ t ∈ T, (sharedIn T t).card.choose 2

/-- `w`: the number of shared rays. -/
noncomputable def numShared (T : Finset (Finset V)) : ℕ := (Finset.univ.filter (Shared T)).card

end Graph

/-- **The budget (math-model 013).**  Bases pairwise with at most one common ray, every ray in at most
two of them, no colouring: `311048 E + 231628 W + 158840 w ≥ 10⁷`.  Any number of bases; `G` need not
contain all right angles. -/
def BudgetTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → Flat T → GraphUncolourable G T →
    10 ^ 7 ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T

/-- **The table (math-model 013)** for a flat set of `n` rays in `T` bases without a colouring.
`W ≥ 2w - T` always, and `E` is at least the number in the table, for `W = 2w - T + j`, `j = 0, …, 4`.
(Stated as `W ≤ …`, which is the same since the numbers decrease.) -/
def TableTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    ((T.biUnion id).card = 29 → T.card = 12 → 2 ≤ numPairs T ∧ (numPairs T = 2 → 28 ≤ numExtra G T) ∧
      (numPairs T ≤ 3 → 27 ≤ numExtra G T) ∧ (numPairs T ≤ 4 → 26 ≤ numExtra G T) ∧
      (numPairs T ≤ 6 → 25 ≤ numExtra G T)) ∧
    ((T.biUnion id).card = 29 → T.card = 13 → 7 ≤ numPairs T ∧ (numPairs T ≤ 8 → 22 ≤ numExtra G T) ∧
      (numPairs T ≤ 9 → 21 ≤ numExtra G T) ∧ (numPairs T ≤ 10 → 20 ≤ numExtra G T) ∧
      (numPairs T ≤ 11 → 19 ≤ numExtra G T)) ∧
    ((T.biUnion id).card = 30 → T.card = 12 → (numPairs T = 0 → 30 ≤ numExtra G T) ∧
      (numPairs T ≤ 1 → 29 ≤ numExtra G T) ∧ (numPairs T ≤ 2 → 28 ≤ numExtra G T) ∧
      (numPairs T ≤ 4 → 27 ≤ numExtra G T)) ∧
    ((T.biUnion id).card = 30 → T.card = 13 → 5 ≤ numPairs T ∧ (numPairs T ≤ 6 → 24 ≤ numExtra G T) ∧
      (numPairs T ≤ 7 → 23 ≤ numExtra G T) ∧ (numPairs T ≤ 8 → 22 ≤ numExtra G T) ∧
      (numPairs T ≤ 9 → 21 ≤ numExtra G T))

/-- **Eleven bases, at most two counting neighbours (math-model 015).**  `T` eleven bases of different
rays without a colouring, such that every ray `v` of every base `t` has at most two neighbours that count
for `t` (outside `t`, and in a base that misses `v`).  Then no ray is shared, or exactly one ray is, and
it lies in exactly two bases; so there are at least 32 rays. -/
def StabilityTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    IsEmbedding G x → T.card = 11 → (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T →
    (∀ t ∈ T, ∀ v ∈ t, TakeOver.deg G T t v ≤ 2) →
    ((∀ v, ¬Shared T v) ∨ ∃ v, (through T v).card = 2 ∧ ∀ u, Shared T u → u = v) ∧
      32 ≤ (T.biUnion id).card

end FlatBudget
