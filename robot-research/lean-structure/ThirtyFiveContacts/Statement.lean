import TwoWinners.Main
import OddCycleMean.Sphere

/-!
# Thirty-five contacts: definitions and statements (math-model 063b)

Definitions and statements (as `Prop`s) only.  Main theorems: `Main.lean`; controls: `Examples.lean`.
Source: `math-model/winner-contact/063b-thirty-five-contacts.md` and `frame.cpp`, by another model.

From other libraries: `E` (Euclidean 3-space); `orthGraph x` (joined: different members, orthogonal);
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T`;
`BowTies.IsRays x`: nonzero vectors on different lines; `Turns.Bases x T`: the members of `T` are sets of three rays,
orthogonal two by two; `Polygon.Frame a b c`: orthonormal; `PatternRule.dir`: the uniform probability measure on
directions (the unit ball, divided by its volume); `TwoWinners.Winner f t v`: `v` is in `t` and has a higher score `f` than every
other member; `TwoWinners.Separate`; `TwoWinners.numContacts x T`: the number of sets of two disjoint members of `T` with a right
angle between them; `TwoWinners.contacts x T`: the same as a list of `((A, B), a, b)`, every contact twice;
`TwoWinners.turn x A a b = cos² 2α`, `α` the angle between `b` and a mate of `a` in `A` (the same for both mates).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtyFiveContacts

open TwoWinners (Winner Separate numContacts contacts turn)
open PatternRule (dir)
open Polygon (Frame)

/-! ### 1. The average over a random ranking, for any graph -/

section Graph
variable {V : Type}

/-- The pairs of disjoint members of `T` with an edge between them.  (For rays its size is `numContacts`.) -/
noncomputable def pairs (G : SimpleGraph V) (T : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  (T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- The pair `P` clashes for the scores `f`: the winners of its two members are joined. -/
def Clash (G : SimpleGraph V) (f : V → ℝ) (P : Finset (Finset V)) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, ∃ a b, Disjoint A B ∧ Winner f A a ∧ Winner f B b ∧ G.Adj a b

/-- **The average over a random ranking.**  Any probability space, any random scores (not even measurable) that almost surely
give different values to joined vertices.  If `T` has no colouring, the chances of a clash over all pairs of disjoint
members with an edge between them have sum at least 1. -/
def AverageTheorem : Prop :=
  ∀ {V Ω : Type} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : Ω → V → ℝ), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (∀ᵐ ω ∂μ, ∀ v u, G.Adj v u → f ω v ≠ f ω u) → GraphUncolourable G T →
      1 ≤ ∑ P ∈ pairs G T, μ.real {ω | Clash G (f ω) P}

/-- If every chance is at most `c`, there are at least `1/c` contacts. -/
def AverageCount : Prop :=
  ∀ {V Ω : Type} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : Ω → V → ℝ) (c : ℝ), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (∀ᵐ ω ∂μ, ∀ v u, G.Adj v u → f ω v ≠ f ω u) → GraphUncolourable G T →
    (∀ P ∈ pairs G T, μ.real {ω | Clash G (f ω) P} ≤ c) → 1 ≤ c * (pairs G T).card

end Graph

/-! ### 2. The random frame and the score -/

/-- The part of `u` orthogonal to `p`. -/
noncomputable def perp (p u : E) : E := u - (⟪p, u⟫_ℝ / ‖p‖ ^ 2) • p

/-- `ε = 0.081`. -/
noncomputable def ε : ℝ := 81 / 1000

/-- **The score of 063b**, `|p·x| + 0.081 cos 6φ`, for the ray of `u`.  The frame is given by its pole `p` and a second vector
`q`, from which longitudes `φ` are measured: `φ` is the angle between the parts of `u` and `q` orthogonal to `p`
(`cos 6φ` does not depend on the sign of `φ`, so no orientation is needed).  The lengths of `p`, `q`, `u` do not matter. -/
noncomputable def score (p q u : E) : ℝ :=
  |⟪p, u⟫_ℝ| / (‖p‖ * ‖u‖) + ε * Real.cos (6 * InnerProductGeometry.angle (perp p u) (perp p q))

/-- **The uniform random frame**: the pole and the second vector are two independent uniform directions.
(Its law does not change under any linear isometry: `frames_invariant`.) -/
noncomputable def frames : Measure (E × E) := dir.prod dir

/-- `a` and `b` both win, in the bases `a, m, n` and `b, m', n'`. -/
def BothWin (a m n b m' n' : E) : Set (E × E) :=
  {f | (score f.1 f.2 m < score f.1 f.2 a ∧ score f.1 f.2 n < score f.1 f.2 a) ∧
    (score f.1 f.2 m' < score f.1 f.2 b ∧ score f.1 f.2 n' < score f.1 f.2 b)}

/-! ### 3. The three scalar parameters (section 1 of the text) -/

/-- `v(t, r) = atan2 (sin r, t cos r)`. -/
noncomputable def v (t r : ℝ) : ℝ := Complex.arg ⟨t * Real.cos r, Real.sin r⟩

/-- `r mod π/2`, in `[0, π/2)`. -/
noncomputable def red (r : ℝ) : ℝ := toIcoMod (half_pos Real.pi_pos) 0 r

/-- **The test (2)**: the ray at height `t` and spin `ψ` scores more than its two mates, at the relative angles `r` and
`r - π/2`. -/
def Test (t ψ r : ℝ) : Prop :=
  √(1 - t ^ 2) * Real.cos r + ε * Real.cos (ψ + 6 * v t r) < t + ε * Real.cos ψ ∧
    √(1 - t ^ 2) * Real.sin r + ε * Real.cos (ψ - 6 * v t (Real.pi / 2 - r)) < t + ε * Real.cos ψ

/-- Both tests at the pole `(t, L cos s, L sin s)`, `L = √(1-t²)`, with the shared spin: for `x` the test at `(t, ψ, ρ)`, for `y`
the test at `(Y, ψ', σ)`; `ρ = a - s`, `σ = b - atan2 (Z, t)`, both mod `π/2`, `ψ' = 6 v(t,s) - ψ`. -/
def Tests (a b t s ψ : ℝ) : Prop :=
  Test t ψ (red (a - s)) ∧
    Test (√(1 - t ^ 2) * Real.cos s) (6 * v t s - ψ) (red (b - Complex.arg ⟨t, √(1 - t ^ 2) * Real.sin s⟩))

/-- The volume of the `(t, s, ψ)` in `(0,1) × (0,π/2) × (0,2π)` that pass both tests. -/
noncomputable def vol3 (a b : ℝ) : ℝ :=
  (volume : Measure (ℝ × ℝ × ℝ)).real
    {w | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ioo (0:ℝ) (Real.pi / 2) ∧ w.2.2 ∈ Ioo 0 (2 * Real.pi) ∧ Tests a b w.1 w.2.1 w.2.2}

/-- **The scalar form of the clash probability** at the contact angles `α`, `β`: `t`, `s`, `ψ` uniform (the box has volume `π²`),
and the mean over the four signs `±α`, `±β`. -/
noncomputable def prob (α β : ℝ) : ℝ := (vol3 α β + vol3 α (-β) + vol3 (-α) β + vol3 (-α) (-β)) / (4 * Real.pi ^ 2)

/-- `θ` lies in the open bin number `i` of `frame.cpp`: `4096` equal bins on `(0, π/2)`. -/
def InBin (i : ℕ) (θ : ℝ) : Prop := i * (Real.pi / 8192) < θ ∧ θ < (i + 1) * (Real.pi / 8192)

/-- **HYPOTHESIS 1, inequality (1) of 063b**, as `frame.cpp` calculates it: for the bins `j ≤ i < 2048` (so `0 < α, β < π/4`, and no
angle on the border of a bin), the mean over the two orders of the bases is at most `c`.  Only numbers occur, no rays. -/
def ClashBound (c : ℝ) : Prop :=
  ∀ i j : ℕ, j ≤ i → i < 2048 → ∀ α β, InBin i α → InBin j β → (prob α β + prob β α) / 2 ≤ c

/-- The number printed by `frame.cpp`: `4032782986 / 2^37`. -/
noncomputable def cMax : ℝ := 4032782986 / 137438953472

/-- `d(θ) = max (0, cos² 2θ - 0.15)`. -/
noncomputable def dd (θ : ℝ) : ℝ := max 0 (Real.cos (2 * θ) ^ 2 - 15 / 100)

/-- **HYPOTHESIS 2, section 4 of 063b**: the price of a contact at smaller angles, in the same bins, with the constants `A = 0.02935`,
`K = 0.012`. -/
def PriceBound (A K : ℝ) : Prop :=
  ∀ i j : ℕ, j ≤ i → i < 2048 → ∀ α β, InBin i α → InBin j β →
    (prob α β + prob β α) / 2 ≤ A - K * (dd α ^ 2 + dd β ^ 2)

/-! ### 4. The statements -/

/-- **Section 1 of the text**: two bases `x, m, n` and `y, m', n'` with `x ⟂ y`, and any `α, β` with `cos² α = ⟪y, m⟫²`,
`cos² β = ⟪x, m'⟫²` (so also the angles in `[0, π/4]` to the nearer mates, with the names of the mates chosen so): the
probability that `x` and `y` both win is `prob α β`. -/
def ReductionTheorem : Prop :=
  ∀ x m n y m' n' : E, Frame x m n → Frame y m' n' → ⟪x, y⟫_ℝ = 0 → ∀ α β : ℝ,
    Real.cos α ^ 2 = ⟪y, m⟫_ℝ ^ 2 → Real.cos β ^ 2 = ⟪x, m'⟫_ℝ ^ 2 → frames.real (BothWin x m n y m' n') = prob α β

/-- From open bins to all contact angles, borders included. -/
def AllAngles (c : ℝ) : Prop :=
  ClashBound c → ∀ x m n y m' n' : E, Frame x m n → Frame y m' n' → ⟪x, y⟫_ℝ = 0 →
    frames.real (BothWin x m n y m' n') ≤ c

section Rays

/-- **The count, for any constant**: `N` contacts, `1 ≤ c N`. -/
def CountTheorem (c : ℝ) : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → 1 ≤ c * numContacts x T

/-- **At least 35 contacts**: any finite list of bases from distinct real rays without a colouring. -/
def ThirtyFive : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → 35 ≤ numContacts x T

/-- The sum of `d²` over the ends of all contacts (`contacts x T` lists each contact twice, once for each end). -/
noncomputable def dSum {V : Type} (x : V → E) (T : Finset (Finset V)) : ℝ :=
  ∑ q ∈ contacts x T, max 0 (turn x q.1.1 q.2.1 q.2.2 - 15 / 100) ^ 2

/-- **The price** (section 4): `1 ≤ A N - K ∑ d²`. -/
def PriceTheorem (A K : ℝ) : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → 1 ≤ A * numContacts x T - K * dSum x T

/-- At least 35 contacts, and with exactly 35 the sum of `d²` over the 70 ends is at most `109/48`. -/
def ThirtyFivePrice : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → 35 ≤ numContacts x T ∧ (numContacts x T = 35 → dSum x T ≤ 109 / 48)

end Rays

end ThirtyFiveContacts
