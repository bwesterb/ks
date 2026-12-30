import TwoAverages.Statement

/-!
# Thirty-five contacts through ten repeated occurrences: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 045b (`threshold/045b-odd-cycles.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x`,
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T` (`lean-rules`);
`BowTies.IsRays x`: nonzero vectors on different lines; `Turns.Bases x T`: the members of `T` are sets of
three rays that are orthogonal two by two; `PatternRule.dir`: the uniform probability measure on directions;
`TwoAverages.numContacts x T`: the number `N` of sets of two disjoint bases of `T` with a right angle between them;
`TwoAverages.partners x T A v`: the bases in contact with `A` at its ray `v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

/-! ### 1. The exceptional directions -/

/-- An odd ring of rays: unit vectors `x 0, …, x (k-1)`, `k` odd, consecutive ones (also the last and the first)
orthogonal.  Repetitions are allowed. -/
structure OddRing (k : ℕ) (x : ZMod k → E) : Prop where
  odd : Odd k
  unit : ∀ i, ‖x i‖ = 1
  orth : ∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0

/-- The directions `p` with `|p·xᵢ| > 1/√3` for all `i` (`p` of length 1; the condition does not depend on the length). -/
def holding {k : ℕ} (x : ZMod k → E) : Set E := {p | ∀ i, ‖p‖ ^ 2 < 3 * ⟪p, x i⟫_ℝ ^ 2}

/-- **The diameter bound**: two such directions have an angle `δ`, up to antipodes, with `cos δ > 2√2/3`, so `δ < 19.48°`. -/
def Diameter : Prop :=
  ∀ (k : ℕ) (x : ZMod k → E), OddRing k x → ∀ p ∈ holding x, ∀ q ∈ holding x, ‖p‖ = 1 → ‖q‖ = 1 → 2 * √2 / 3 < |⟪p, q⟫_ℝ|

/-- **Bound (1) of 045b** for the share of the sphere. -/
def ShareBound : Prop :=
  ∀ (k : ℕ) (x : ZMod k → E), OddRing k x → PatternRule.dir.real (holding x) ≤ (3 * √2 - 4) / 16

/-- What is proved: a little less, `(1 - √(2√2/3))/2 = 0.014508…`. -/
def ShareBoundSharper : Prop :=
  ∀ (k : ℕ) (x : ZMod k → E), OddRing k x → PatternRule.dir.real (holding x) ≤ (1 - √(2 * √2 / 3)) / 2

/-! ### 2. Odd cycles of the incidence graph -/

section Graph
variable {V : Type}

/-- A cycle of the incidence graph through `k` bases, `k > 1` odd: different `B 0, …, B (k-1)` in `T`, different
`v 0, …, v (k-1)`, with `v i` and `v (i+1)` in `B i`, `i` counted modulo `k`. -/
structure IsOddCycle (T : Finset (Finset V)) (k : ℕ) (B : ZMod k → Finset V) (v : ZMod k → V) : Prop where
  one_lt : 1 < k
  odd : Odd k
  bases_inj : Function.Injective B
  rays_inj : Function.Injective v
  mem : ∀ i, B i ∈ T
  left : ∀ i, v i ∈ B i
  right : ∀ i, v (i + 1) ∈ B i

/-- The odd cycles, each as the set of its edges `(B, v)`, so without a starting point or an orientation. -/
noncomputable def oddCycles (T : Finset (Finset V)) : Finset (Finset (Finset V × V)) :=
  {C ∈ (T ×ˢ T.biUnion id).powerset | ∃ k B v, IsOddCycle T k B v ∧
    ∀ e, e ∈ C ↔ ∃ i, e = (B i, v i) ∨ e = (B i, v (i + 1))}

/-- The sets of rays on odd cycles.  There are at most as many of them as odd cycles. -/
noncomputable def oddRings (T : Finset (Finset V)) : Finset (Finset V) :=
  {R ∈ (T.biUnion id).powerset | ∃ k B v, IsOddCycle T k B v ∧ ∀ u, u ∈ R ↔ ∃ i, u = v i}

end Graph

/-! ### 3. The theorems -/

section Rays
variable {V : Type}

/-- `h = ∑ (m - 2)₊` over the occurrences `(A, v)`; `m` is the number of contacts of `A` at `v`. -/
noncomputable def heavy (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ∑ A ∈ T, ∑ v ∈ A, ((TwoAverages.partners x T A v).card - 2)

/-- **Inequality (2) of 045b**, for every uncolourable list of bases. -/
def CycleInequality : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    1000000 + 254 * heavy x T ≤ 29090 * TwoAverages.numContacts x T + 4854 * (oddCycles T).card

/-- The form that is proved: sets of rays instead of cycles, and `4643` instead of `4854`. -/
def CycleInequalitySharper : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    1000000 + 254 * heavy x T ≤ 29090 * TwoAverages.numContacts x T + 4643 * (oddRings T).card

/-- At most two odd cycles: 35 contacts.  At most eight: 34. -/
def FewCycles : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    ((oddCycles T).card ≤ 2 → 35 ≤ TwoAverages.numContacts x T) ∧ ((oddCycles T).card ≤ 8 → 34 ≤ TwoAverages.numContacts x T)

/-- **The theorem of 045b.**  `T` a list of bases that cover `n` rays, `3|T| - n ≤ 10`.  If there is no colouring, at
least 35 pairs of disjoint bases are in contact.  `V` may contain further rays. -/
def TenRepeats : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    3 * T.card ≤ (T.biUnion id).card + 10 → GraphUncolourable (orthGraph x) T → 35 ≤ TwoAverages.numContacts x T

/-- **Kochen-Specker systems** with at most 13 bases that cover at least 29 rays, and with at most 12 that cover at
least 26 rays, have at least 35 contacts. -/
def SystemsThirtyFive : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    let T := (orthGraph x).cliqueFinset 3
    (T.card ≤ 13 ∧ 29 ≤ (T.biUnion id).card) ∨ (T.card ≤ 12 ∧ 26 ≤ (T.biUnion id).card) → 35 ≤ TwoAverages.numContacts x T

end Rays

end OddCycles
