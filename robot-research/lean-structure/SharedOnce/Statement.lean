import OddCycles.Statement
import OneException.Statement
import FlatBudget.Statement

/-!
# Counting each shared ray once: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 045c (`threshold/045c-counting-shared-rays-once.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x`,
`IsEmbedding G x` (nonzero vectors on different lines, joined ones orthogonal), `GraphUncolourable G T`: every set of
vertices without two joined ones misses a member of `T` (`lean-rules`); `BowTies.IsRays x`: nonzero vectors on different
lines; `NoFourfold.Covered T v`, `Shared T v`: `v` lies in a member of `T`, in two or more of them; `through T v`: the members
through `v`.  From `FlatBudget`: `Flat T` (every ray in at most two members), `extraGraph G T` (joined in `G`, both covered,
in no common member of `T`), `numExtra G T` = **E**, `sharedIn T t` (the shared rays of `t`), `numPairs T` = **W** (pairs of
shared rays in a common base).  `TwoAverages.numContacts x T` = **N**: pairs of disjoint members of `T` with a right angle
between them.  `OddCycles.oddCycles T`: the cycles of the incidence graph through an odd number of bases; their number
is **o**.  `OneException.Bipartite T`: the graph of bases (joined = a common ray) has two sides.

`T` is the list of bases; `n` is `(T.biUnion id).card`, the number of rays in the bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (extraGraph sharedIn Flat)

namespace SharedOnce

/-! ### 1. The quantities -/

section Graph
variable {V : Type} [Fintype V]

/-- `m`: the number of extra neighbours of `v`. -/
noncomputable def ends (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ := (extraGraph G T).degree v

/-- **M**: the ends of extra pairs on shared rays. -/
noncomputable def numEnds (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ := ∑ v with Shared T v, ends G T v

/-- **B**: the extra pairs of two shared rays. -/
noncomputable def numInner (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  {e ∈ (extraGraph G T).edgeFinset | ∀ v ∈ e, Shared T v}.card

omit [Fintype V] in
/-- `b`: the larger number of other shared rays in a base of `v`. -/
noncomputable def most (T : Finset (Finset V)) (v : V) : ℕ := (through T v).sup fun t => (sharedIn T t).card - 1

/-- **L** `= ∑ (2 - b)` over the shared rays. -/
noncomputable def room (T : Finset (Finset V)) : ℕ := ∑ v with Shared T v, (2 - most T v)

/-- **P** `= ∑ (m - 2)₊` over the private rays. -/
noncomputable def crowd (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  ∑ v with Covered T v ∧ ¬Shared T v, (ends G T v - 2)

end Graph

/-! ### 2. The candidate charge (section 3), without geometry -/

section Charge
variable {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V)

/-- `v` is the only candidate of some base. -/
def Marked (v : V) : Prop := ∃ A ∈ T, v ∈ A ∧ ∀ w ∈ A, w ∈ C → w = v

/-- `v` shares a base with another shared candidate. -/
def Joined (v : V) : Prop := ∃ A ∈ T, v ∈ A ∧ ∃ w ∈ A, w ∈ C ∧ w ≠ v ∧ Shared T w

/-- `r`: the number of extra neighbours of `v` that are candidates. -/
noncomputable def rivals (v : V) : ℕ := {w ∈ C | (extraGraph G T).Adj v w}.card

/-- **Twice the charge** of the table in section 3, for a candidate `v`. -/
noncomputable def twiceCharge (v : V) : ℕ :=
  if Shared T v then rivals G T C v + if Marked T C v ∧ Joined T C v then 1 else 0
  else if Marked T C v then rivals G T C v else rivals G T C v - 1

/-- **Section 3**, for any graph `G` and any list `T` of cliques of any size: pairwise at most one common ray, every ray in at
most two of them.  `C` (the candidates) has one or two members in each, and no odd cycle of bases has all its rays in `C`.  If
there is no colouring, the charges of the covered candidates sum to at least 1. -/
def ChargeTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V),
    (∀ t ∈ T, G.IsClique t) → FlatBudget.Linear T → Flat T → (∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) →
    (∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C) → GraphUncolourable G T →
      2 ≤ ∑ v ∈ C with Covered T v, twiceCharge G T C v

end Charge

/-! ### 3. The inequalities -/

/-- **Identity (1)**: `N = E + W + M + B`. -/
def Identity : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → TwoAverages.numContacts x T = FlatBudget.numExtra (orthGraph x) T + FlatBudget.numPairs T +
      numEnds (orthGraph x) T + numInner (orthGraph x) T

/-- **Inequality (2)**, winners.  `G` need not contain all right angles. -/
def WinnerInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    10 ^ 7 + 129284 * crowd G T ≤ 311048 * (FlatBudget.numExtra G T + FlatBudget.numPairs T) + 79420 * min (numEnds G T) (room T)

/-- **Inequality (3)**, winners and candidates. -/
def CandidateInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    10 ^ 7 + 2540 * crowd G T ≤ 290900 * FlatBudget.numExtra G T + 290210 * FlatBudget.numPairs T + 103213 * numEnds G T +
      54006 * min (numEnds G T) (room T) + 48530 * (OddCycles.oddCycles T).card

/-- (3) with the number that is proved: sets of rays of odd cycles, and `46429` instead of `48530`. -/
def CandidateInequalitySharper : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    10 ^ 7 + 2540 * crowd G T ≤ 290900 * FlatBudget.numExtra G T + 290210 * FlatBudget.numPairs T + 103213 * numEnds G T +
      54006 * min (numEnds G T) (room T) + 46429 * (OddCycles.oddRings T).card

/-! ### 4. The theorems -/

/-- **At least 36 contacts**: at most 30 rays, every ray in at most two bases, the graph of bases bipartite, no colouring.  Any
number of bases. -/
def ThirtySix : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → GraphUncolourable (orthGraph x) T → (T.biUnion id).card ≤ 30 → OneException.Bipartite T →
    36 ≤ TwoAverages.numContacts x T

/-- **At least 35 contacts**: at most 31 rays, every ray in at most two bases, `3|T| - n ≤ 13`, no colouring. -/
def ThirtyFive : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → GraphUncolourable (orthGraph x) T → (T.biUnion id).card ≤ 31 → 3 * T.card ≤ (T.biUnion id).card + 13 →
    35 ≤ TwoAverages.numContacts x T

/-- **Kochen-Specker systems** with at most 14 bases that cover 29, 30 or 31 rays, no ray in three bases: 35 contacts. -/
def SystemsThirtyFive : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    let T := (orthGraph x).cliqueFinset 3
    Flat T → T.card ≤ 14 → 29 ≤ (T.biUnion id).card → (T.biUnion id).card ≤ 31 → 35 ≤ TwoAverages.numContacts x T

/-- **At most four odd rings** (the text: at most five): if no two shared rays form an extra pair, the shared rays have
at most two ends of extra pairs, at most 13 rays are shared and there are at most 17 bases, then five odd rings give a
colouring. -/
def FourRings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → GraphUncolourable (orthGraph x) T → FlatBudget.numShared T ≤ 13 → T.card ≤ 17 → numEnds (orthGraph x) T ≤ 2 →
    numInner (orthGraph x) T = 0 → (OddCycles.oddRings T).card ≤ 4

/-- **Without a bound on the rays**: at most 13 shared rays, at most 17 bases, some extra pair at a shared ray: 35 contacts. -/
def ThirtyFiveGeneral : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → GraphUncolourable (orthGraph x) T → FlatBudget.numShared T ≤ 13 → T.card ≤ 17 → 1 ≤ numEnds (orthGraph x) T →
    35 ≤ TwoAverages.numContacts x T

end SharedOnce
