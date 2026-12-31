import BlockedCandidates.Statement

/-!
# Twenty-five extra right angles at twelve bases on 29 rays: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 056t (`base-types/056t-twenty-five-extra-pairs.md`), by another model.

From `BlockedCandidates` (056r): `x : V → E` the rays, `G` a graph of right angles, `T` the list of bases; `IsEmbedding G x`, `GraphUncolourable G T`, `RayCritical G T`,
`Flat T` (each ray in at most two bases), `numExtra G T` = **E** (right angles outside the bases), `ex G T v` = **m**, `surplus G T` = **H**, `oddRings T` (the sets of rays of the
simple odd cycles of bases), `codes T` (how many shared rays have the code `00, 10, 11, 20, 21, 22`), `FiveRing T` (lines 1 and 2 of `flat12.txt`: five bases in a ring, two more
attached), `ThreeWinners jText` (the lemma of section 3 of 056r), `PairedMarks B` (inequality (3) of 056r).  `dir`: the uniform probability on directions.
-/

open scoped InnerProductSpace

namespace TwentyFiveExtra

open Classical TriangleRules
open NoFourfold (Shared)
open FlatBudget (Flat numExtra)
open ReflectedRepairs (ex priv OfType surplus RayCritical)
open OddCycles (oddRings)
open PatternRule (dir)
open BlockedCandidates (price saving capped FiveRing codes)

/-! ### Section 4 -/

/-- **Section 4**: five rays, each at a right angle to the next and the last to the first, are all within `arccos (1/√3)` of a random line with probability at most `0.00805`.
The rays need not be different. -/
def FiveInCap : Prop :=
  ∀ x : Fin 5 → E, (∀ i, x i ≠ 0) → (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) → dir.real {p | ∀ i, ‖p‖ ^ 2 * ‖x i‖ ^ 2 < 3 * ⟪p, x i⟫_ℝ ^ 2} ≤ 0.00805

/-- **Inequality (2) of 056r with the new cost of a ring of five rays**: `8 * 80500` in place of `25 * 46429` for each odd ring with five rays. -/
def SecondWithRings (rebate : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    (∀ v ∈ priv T, 1 ≤ ex G T v) → (∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v) →
    25 * 10 ^ 7 + 63500 * surplus G T + 17 * ∑ t ∈ T, saving true G T t + 8 * rebate * capped G T ≤
      25 * 145450 * ∑ v ∈ priv T, ex G T v + 17 * ∑ v with Shared T v, price (a v) (b v) (ex G T v) +
        8 * ∑ v with Shared T v, (446582 * ex G T v + 122963 * (a v + b v)) +
        8 * 80500 * {R ∈ oddRings T | R.card = 5}.card + 25 * 46429 * {R ∈ oddRings T | R.card ≠ 5}.card

/-! ### The theorem -/

section
variable {V : Type} [Fintype V]

/-- `(M, H)`: the number `M = ∑ m` of ends of extra pairs at the shared rays, and `H = ∑ (m - 2)₊` over the others. -/
noncomputable def ends (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ × ℕ := (∑ v with Shared T v, ex G T v, surplus G T)

/-- All right angles of `G` between rays of the list. -/
noncomputable def numRight (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ := {e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ T.biUnion id}.card
end

/-- What (1), (2), (5) of 056r leave of `(M, H)` at `E = 24` on line 1 of `flat12.txt`. -/
def rows1 : List (ℕ × ℕ) := [(3, 1), (4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1), (7, 0), (8, 0)]
/-- The same on line 2. -/
def rows2 : List (ℕ × ℕ) := [(4, 0), (5, 0), (6, 0)]

/-- The rows that are left. -/
def LastRow {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  FiveRing T ∧ ((codes T = [0, 0, 2, 2, 2, 1] ∧ ends G T ∈ rows1) ∨ (codes T = [0, 0, 1, 2, 4, 0] ∧ ends G T ∈ rows2))

/-- The systems of the theorem. -/
structure System {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  emb : IsEmbedding G x
  tri : ∀ t ∈ T, G.IsNClique 3 t
  flat : Flat T
  unc : GraphUncolourable G T
  crit : RayCritical G T
  twelve : T.card = 12
  rays : (T.biUnion id).card = 29

/-- **The part of 056t that is assumed** (its inequalities (1), (2), (5), that is sections 1 to 3 and the computation of section 5): no system with 24 extra right angles
has one of the rows `LastRow`. -/
def RowsExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T → numExtra G T = 24 → ¬LastRow G T

/-- **The theorem of 056t**: at least 25 extra right angles, at least 61 in all. -/
def TwentyFive : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T → 25 ≤ numExtra G T ∧ 61 ≤ numRight G T

/-- What is left without `RowsExcluded`. -/
def TwentyFiveOrRow : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T →
  25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧ LastRow G T)

/-- What is left without any hypothesis: four more rows, all with `M = 7`, `H = 0`. -/
def Unconditional : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T →
  25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧ (LastRow G T ∨ (ends G T = (7, 0) ∧
    ((FiveRing T ∧ codes T = [0, 0, 1, 2, 4, 0]) ∨ codes T = [0, 1, 3, 0, 3, 0] ∨ codes T = [0, 0, 4, 1, 2, 0] ∨ codes T = [0, 0, 0, 5, 0, 2]))))

end TwentyFiveExtra
