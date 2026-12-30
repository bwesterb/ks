import SinksCandidates.Statement
import WeightedWinners.Local

/-!
# Savings from rings of six bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046c (`winner-backup/046c-six-cycle-savings.md`), by another model.

The setting and the words are those of `SinksCandidates.Statement` (046b): `x : V → E` the rays, `G` a graph (joined = at a right angle), `T`
a finite list of bases (triangles of `G`), every ray in at most two of them (`Flat T`); a *centre* is a ray in two bases (`Shared T v`), a
*mate* of `v` another ray of a base of `v`, a *centre mate* a mate that is a centre; `ex G T v` = **m**; `OfType T v a b`: a centre with `a` and `b`
centre mates in its two bases; `numExtra` = **E**, `numPairs` = **W**, `numShared` = **w**, `numEnds` = **M**, `room` = **L**, `priv T` the private
rays, `|priv T|` = **p**, `oddRings T` the sets of rays of the odd cycles of bases.  Units: `10⁻⁷` of the sphere; `A = 155524`, `K = 60000`, `C = 39710`.
-/

open scoped InnerProductSpace

namespace SixCycles

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (Flat numExtra numPairs numShared sharedIn)
open SharedOnce (numEnds room)
open ReflectedRepairs (ex priv OfType pOne surplus uplus vv RayCritical)
open WeightedWinners (Fd)

/-! ### 1. The turn at a centre -/

section
variable {V : Type}

/-- `y` and `z` are mates of `v` in different bases. -/
def Opp (T : Finset (Finset V)) (v y z : V) : Prop :=
  ∃ s ∈ through T v, ∃ t ∈ through T v, s ≠ t ∧ y ∈ s ∧ y ≠ v ∧ z ∈ t ∧ z ≠ v

/-- **`F_v`** `= (1 - 2 cos² β)²`, `β` the angle between two mates of `v` from different bases; `Fd` is this number for two rays.  Which
mates are taken does not matter (`TurnWellDefined`). -/
noncomputable def turn (T : Finset (Finset V)) (x : V → E) (v : V) : ℝ :=
  if h : ∃ q : V × V, Opp T v q.1 q.2 then Fd (x h.choose.1) (x h.choose.2) else 0

/-- **`U′`** for a centre of type `a b` (`b ≤ a`) with `m` extra neighbours and turn `F`: `(m + a + b) A - (a + b) K F`, for type `1 1` with `2 C m` more. -/
noncomputable def uprime (a b m : ℕ) (F : ℝ) : ℝ :=
  155524 * (m + a + b) - 60000 * (a + b) * F + if a = 1 then 79420 * (m : ℝ) else 0

/-- The centres where `U′` may be used: type `2 j`, and type `1 1` with at most one extra neighbour. -/
def Elig (a b m : ℕ) : Prop := a = 2 ∨ (a = 1 ∧ b = 1 ∧ m ≤ 1)

/-- `u` is a table of costs for the centres: at each of them `U⁺` of 046, or `U′` where this is allowed; any choice. -/
def CentreCosts [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (a b : V → ℕ) (u : V → ℝ) : Prop :=
  ∀ v, Shared T v → u v = uplus (a v) (b v) (ex G T v) ∨ (Elig (a v) (b v) (ex G T v) ∧ u v = uprime (a v) (b v) (ex G T v) (turn T x v))

/-- What the cost `u v` is below `A (m + a + b) + 2 C (2 - a)`; the sum of the latter is `A M + 311048 W + 79420 L`. -/
noncomputable def slack [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (a b : V → ℕ) (u : V → ℝ) (v : V) : ℝ :=
  155524 * (ex G T v + a v + b v) + 79420 * (2 - a v) - u v
end

def TurnWellDefined : Prop :=
  ∀ {V : Type} (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    ∀ v y z, Opp T v y z → turn T x v = Fd (x y) (x z)

/-! ### 2. The two inequalities with the new costs -/

/-- **Section 1 of 046c**: `U′` in place of `U⁺` at any centres where it is allowed, in (2) of 046 and in (2) of 046b.  In the second one
sets of rays of odd cycles and `46429`, as proved in `SinksCandidates`; the text has odd cycles and `48530`. -/
def LocalSavings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) → ∀ u : V → ℝ, CentreCosts G T x a b u →
    (10 ^ 7 + 71000 * (pOne G T : ℝ) ≤ ∑ v ∈ priv T, (vv (ex G T v) : ℝ) + ∑ v with Shared T v, u v) ∧
    25 * 10 ^ 7 + 25 * 145450 * (numEnds G T : ℝ) + 25 * 2540 * surplus G T + 25 * 48280 * pOne G T ≤
      25 * 145450 * (2 * numExtra G T) +
      ∑ v with Shared T v, (17 * u v + 8 * (446582 * ex G T v + 122963 * (a v + b v))) + 25 * 46429 * (OddCycles.oddRings T).card

/-- The bound for the total saving from (2) of 046. -/
noncomputable def capX {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : ℝ :=
  453048 * numExtra G T - 142000 * (priv T).card - 71000 * numEnds G T + 311048 * numPairs T + 79420 * room T - 10 ^ 7

/-- The bound for 17 times the total saving from (2) of 046b. -/
noncomputable def capY {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : ℝ :=
  9686500 * numExtra G T - 2414000 * (priv T).card + 1373314 * numEnds G T + 17 * (311048 * numPairs T + 79420 * room T) +
    16 * 122963 * numPairs T + 25 * 46429 * (OddCycles.oddRings T).card - 25 * 10 ^ 7

/-- **Inequality (1)**: if every private ray has an extra neighbour, the total saving `Δ` has `Δ ≤ X` and `17 Δ ≤ Y`. -/
def SavingBounds : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → (∀ v ∈ priv T, 1 ≤ ex G T v) →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) → ∀ u : V → ℝ, CentreCosts G T x a b u →
    ∑ v with Shared T v, slack G T a b u v ≤ capX G T ∧ 17 * ∑ v with Shared T v, slack G T a b u v ≤ capY G T

/-! ### 3. Rings of six bases -/

/-- **The ring of six rays** (031d): six rays, each orthogonal to the next, those at distance two on different lines.  The sum of the six numbers
`F` is at least `0.920` (the smallest value is about `0.934`). -/
def Hexagon : Prop :=
  ∀ r : ZMod 6 → E, (∀ i, r i ≠ 0) → (∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0) → (∀ i, ∀ c : ℝ, r (i + 2) ≠ c • r i) →
    0.92 ≤ ∑ i, Fd (r (i - 1)) (r (i + 1))

/-- Six different bases in a ring; the centre `r i` lies in `B i` and `B (i + 1)`. -/
structure Ring6 {V : Type} (T : Finset (Finset V)) (B : ZMod 6 → Finset V) (r : ZMod 6 → V) : Prop where
  mem : ∀ i, B i ∈ T
  inj : Function.Injective B
  left : ∀ i, r i ∈ B i
  right : ∀ i, r i ∈ B (i + 1)

/-- **The six-cycle rule** (section 2): rings of six bases with weights `c k ≥ 0`, through centres where `U′` is allowed; at each centre the
weights of the rings through it are at most its number of centre mates.  The total saving is at least `55200` times the total weight; and a
centre of type `1 1` with `m ≠ 1` saves `79420` more. -/
def SixCycleRule : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → (∀ v ∈ priv T, 1 ≤ ex G T v) →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    ∀ {ι : Type} [Fintype ι] (c : ι → ℝ) (B : ι → ZMod 6 → Finset V) (r : ι → ZMod 6 → V), (∀ k, 0 ≤ c k) → (∀ k, Ring6 T (B k) (r k)) →
    (∀ k i, Elig (a (r k i)) (b (r k i)) (ex G T (r k i))) →
    (∀ v, ∑ k with v ∈ Set.range (r k), c k ≤ a v + b v) →
    let s := 55200 * ∑ k, c k + 79420 * ((Finset.univ.filter fun v => OfType T v 1 1 ∧ ex G T v ≠ 1).card : ℝ)
    s ≤ capX G T ∧ 17 * s ≤ capY G T

/-! ### 4. The theorem -/

/-- **The theorem of 046c.**  `n` different rays covered by 14 bases, each ray in one or two of them, no colouring, and every private ray in an
extra pair.  Then there are at least 14 extra pairs for `n = 29` and at least 16 for `n = 30`. -/
def TheTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → (∀ v ∈ priv T, 1 ≤ ex G T v) → T.card = 14 →
    ((T.biUnion id).card = 29 → 14 ≤ numExtra G T) ∧ ((T.biUnion id).card = 30 → 16 ≤ numExtra G T)

/-- The same for ray-critical systems. -/
def TheTheoremCritical : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → RayCritical G T → T.card = 14 →
    ((T.biUnion id).card = 29 → 14 ≤ numExtra G T) ∧ ((T.biUnion id).card = 30 → 16 ≤ numExtra G T)

/-! ### 5. The four graphs of section 5 -/

/-- The four graphs of bases: vertices `0, …, 9`, the first six of degree three, the last four of degree two.  First the five edges between the vertices of
degree three, then the two edges at each of `6, 7, 8, 9`. -/
def fourGraphs : Fin 4 → List (ℕ × ℕ) := ![
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 6), (3, 6), (2, 7), (5, 7), (0, 8), (4, 8), (1, 9), (5, 9)],
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 6), (3, 6), (2, 7), (5, 7), (0, 8), (5, 8), (1, 9), (4, 9)],
  [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (2, 6), (5, 6), (3, 7), (4, 7), (1, 8), (3, 8), (1, 9), (5, 9)],
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (4, 6), (2, 7), (5, 7), (3, 8), (4, 8), (3, 9), (5, 9)]]

/-- `i` and `j` are joined in the graph `g`. -/
def Joined (g : Fin 4) (i j : Fin 10) : Prop := (i.1, j.1) ∈ fourGraphs g ∨ (j.1, i.1) ∈ fourGraphs g

/-- **The classification of section 5**, for use in 046d and 046e.  14 bases of different rays of space, every ray in at most two of them, 13
centres (29 rays), and at least four bases without a centre.  Then exactly ten bases contain centres, and they can be numbered so that
two of them have a common ray exactly if they are joined in one of the four graphs. -/
def Classification : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    T.card = 14 → numShared T = 13 → 4 ≤ (T.filter fun t => (sharedIn T t).card = 0).card →
    ∃ (g : Fin 4) (B : Fin 10 → Finset V), Function.Injective B ∧ (∀ t, (∃ i, B i = t) ↔ t ∈ T ∧ (sharedIn T t).card ≠ 0) ∧
      ∀ i j, i ≠ j → ((B i ∩ B j).Nonempty ↔ Joined g i j)

end SixCycles
