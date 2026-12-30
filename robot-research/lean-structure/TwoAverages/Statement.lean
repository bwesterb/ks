import TenRequired.Statement
import Turns.Statement

/-!
# At least 35 contacts from two spherical averages: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 045 (`threshold/045-two-averages.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x`,
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T` (`lean-rules`);
`BowTies.IsRays x`: nonzero vectors on different lines; `Turns.Bases x T`: the members of `T` are sets of
three rays that are orthogonal two by two; `PatternRule.dir`: the uniform probability measure on directions;
`Polygon.Frame a b c`: orthonormal; `Mates.at' b c θ = cos θ • b + sin θ • c`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoAverages

/-! ### 1. Representatives -/

section Graph
variable {V : Type}

/-- A vertex outside a member of `T` is joined to at most one vertex of it.  (For distinct real rays in 3-space
this is always true: `separate_of_rays`.) -/
def Separate (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, ∀ y, y ∉ t → ∀ x ∈ t, ∀ z ∈ t, G.Adj y x → G.Adj y z → x = z

/-- The incidence graph of `T` (vertices and members of `T`, joined when `v ∈ B`) has no cycle that runs through an
odd number of members of `T`: there are no odd `k > 1`, different `B 0, …, B (k-1)` in `T` and different
`v 0, …, v (k-1)` with `v i` and `v (i+1)` in `B i`, `i` counted modulo `k`. -/
def NoOddCycle (T : Finset (Finset V)) : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → ∀ (B : ZMod k → Finset V) (v : ZMod k → V), Function.Injective B →
    Function.Injective v → (∀ i, B i ∈ T) → ¬∀ i, v i ∈ B i ∧ v (i + 1) ∈ B i

/-- **No choice of representatives avoids the contacts**: whenever a vertex `f A` is chosen in every member `A` of
`T`, two disjoint members have joined representatives. -/
def NoChoice (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ f : {A // A ∈ T} → V, (∀ A, f A ∈ A.1) → ∃ A B, Disjoint A.1 B.1 ∧ G.Adj (f A) (f B)

/-- **Section 1 of 045**, for any graph and any finite list of non-empty sets of pairwise joined vertices with
`Separate`: without odd cycles, there is a colouring if and only if some choice of representatives avoids the
contacts.  (`NoChoice → GraphUncolourable` holds always.) -/
def Representatives : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) →
    Separate G T → NoOddCycle T → (GraphUncolourable G T ↔ NoChoice G T)

end Graph

/-! ### 2. The second experiment -/

section Charge
variable {ι V : Type} [Fintype ι]

/-- The number of contacts of the occurrence `a = (i, v)` with a candidate at the other end.  `S i` is the set of
the candidates of the base `i`, `C` the relation "in contact" between occurrences. -/
noncomputable def load (S : ι → Finset V) (C : ι × V → ι × V → Prop) (a : ι × V) : ℕ :=
  ∑ j, ((S j).filter fun w => C a (j, w)).card

/-- Twice the charge of the text: `n` if `v` is the only candidate of `i`, else `(n - 1)₊`. -/
noncomputable def twiceCharge (S : ι → Finset V) (C : ι × V → ι × V → Prop) (a : ι × V) : ℕ :=
  if (S a.1).card = 1 then load S C a else load S C a - 1

/-- **The charge is at least 1 at every direction** (section 2 of 045), a statement without geometry.  Finitely many
sets `S i` of one or two candidates, `C` a symmetric relation between occurrences in different sets.  If
every choice of candidates chooses both ends of some contact, the charges sum to at least 1. -/
def ChargeTheorem : Prop :=
  ∀ {ι V : Type} [Fintype ι] (S : ι → Finset V) (C : ι × V → ι × V → Prop),
    (∀ i, (S i).card = 1 ∨ (S i).card = 2) → (∀ a b, C a b → C b a) → (∀ a b, C a b → a.1 ≠ b.1) →
    (∀ f : ι → V, (∀ i, f i ∈ S i) → ∃ i j, C (i, f i) (j, f j)) →
      2 ≤ ∑ i, ∑ v ∈ S i, twiceCharge S C (i, v)

end Charge

/-! ### 3. The local bound -/

/-- The ray `a` is a candidate for the direction `p` (`a` a unit vector): `|p·a| > 1/√3` for `p` of length 1. -/
def Cand (p a : E) : Prop := ‖p‖ ^ 2 < 3 * ⟪p, a⟫_ℝ ^ 2

/-- `a` is the strongest ray of the base `a, b, c`, and some ray of the set `Y` is stronger. -/
def Beaten (a b c : E) (Y : Finset E) : Set E :=
  {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ∃ y ∈ Y, ⟪p, a⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2}

/-- `a`, one of its mates `b`, `c`, and some ray of `Y` are candidates. -/
def Both (a b c : E) (Y : Finset E) : Set E :=
  {p | Cand p a ∧ (Cand p b ∨ Cand p c) ∧ ∃ y ∈ Y, Cand p y}

/-- `h₀ = (2 - √3)/3`: the probability that two given orthogonal rays are both candidates. -/
noncomputable def h0 : ℝ := (2 - √3) / 3

/-- The right side of (3) of the text, in units of `10⁻⁵`: `r` different marks, `m` contacts. -/
def allowed (m r : ℕ) : ℝ := 1463 * min 2 r + 1341 * (r - 2 : ℕ) + 1276 * ((m : ℝ) - r)

/-- **The local bound (3) of 045.**  `a, b, c` orthonormal, `Y` a set of unit vectors orthogonal to `a`, on different
lines, none orthogonal to `b` or `c`; `m ≥ |Y|` the number of contacts.  With `W` the probability of
`Beaten` and `2C = m h₀ - Pr[Both]`: `5W + 2C ≤ 7 · allowed`. -/
def LocalBound : Prop :=
  ∀ (a b c : E) (Y : Finset E) (m : ℕ), Polygon.Frame a b c → Y.card ≤ m →
    (∀ y ∈ Y, ‖y‖ = 1 ∧ ⟪a, y⟫_ℝ = 0 ∧ ⟪b, y⟫_ℝ ≠ 0 ∧ ⟪c, y⟫_ℝ ≠ 0) →
    (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → y ≠ -z) →
      5 * PatternRule.dir.real (Beaten a b c Y) + (m * h0 - PatternRule.dir.real (Both a b c Y)) ≤
        7 * (allowed m Y.card / 10 ^ 5)

/-! ### 4. The count of contacts -/

section Rays
variable {V : Type}

/-- `N`: the number of sets of two bases of `T` in contact (disjoint, some right angle between them). -/
noncomputable def numContacts (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ((T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B,
    (orthGraph x).Adj a b).card

/-- The bases in contact with `A` at its ray `v`; `m` is their number. -/
noncomputable def partners (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Finset (Finset V) :=
  {B ∈ T | Disjoint A B ∧ ∃ y ∈ B, (orthGraph x).Adj v y}

/-- The opposite rays in these contacts; `r` is their number. -/
noncomputable def marks (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Finset V :=
  {y ∈ T.biUnion id | (orthGraph x).Adj v y ∧ ∃ B ∈ T, Disjoint A B ∧ y ∈ B}

/-- `D = ∑ (m - r)` over the occurrences `(A, v)`. -/
noncomputable def repeats (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ∑ A ∈ T, ∑ v ∈ A, ((partners x T A v).card - (marks x T A v).card)

/-- `H = ∑ (r - 2)₊` over the occurrences `(A, v)`. -/
noncomputable def crowds (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ∑ A ∈ T, ∑ v ∈ A, ((marks x T A v).card - 2)

/-- **Inequality (1) of 045**, for every list of bases in which no choice of representatives avoids the contacts. -/
def ContactInequality : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → NoChoice (orthGraph x) T →
    100000 + 187 * repeats x T + 122 * crowds x T ≤ 2926 * numContacts x T

/-- **At least 35 contacts** in an uncolourable list of bases, if no cycle of the incidence graph uses an odd number of
bases.  Any number of bases; `V` may contain further rays. -/
def ThirtyFive : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → NoOddCycle T →
    GraphUncolourable (orthGraph x) T → 35 ≤ numContacts x T

/-- **At least 35 contacts for eleven bases on at least 29 rays.** -/
def ElevenBases : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → T.card = 11 →
    29 ≤ (T.biUnion id).card → GraphUncolourable (orthGraph x) T → 35 ≤ numContacts x T

/-- The extra right angles: the pairs of orthogonal rays of the list that lie in no common base of the list. -/
noncomputable def extraAngles (x : V → E) (T : Finset (Finset V)) : Finset (Sym2 V) :=
  {e ∈ (T.biUnion id).sym2 | e ∈ (orthGraph x).edgeSet ∧ ∀ A ∈ T, ¬∀ v ∈ e, v ∈ A}

/-- **Pairwise disjoint bases need 35 extra right angles**, whatever their number. -/
def DisjointBases : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    (∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) → GraphUncolourable (orthGraph x) T → 35 ≤ (extraAngles x T).card

/-- **Kochen-Specker systems with exactly eleven bases, which cover at least 29 rays**, have at least 35 contacts. -/
def ElevenKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ((orthGraph x).cliqueFinset 3).card = 11 →
    29 ≤ (((orthGraph x).cliqueFinset 3).biUnion id).card → 35 ≤ numContacts x ((orthGraph x).cliqueFinset 3)

end Rays

end TwoAverages
