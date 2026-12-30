import WeightedWinners.Statement
import Turns.Statement

/-!
# Two winners are necessary: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 044 (`winner-contact/044-simultaneous-winners.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `IsKS x`,
`GraphUncolourable G T`: every set of vertices without two joined ones misses a member of `T` (`lean-rules`);
`BowTies.IsRays x`: nonzero vectors on different lines; `Turns.Bases x T`: the members of `T` are sets of
three rays that are orthogonal two by two; `Turns.cosTwoSq x u v = (1 - 2 cos² θ)² = cos² 2θ` for the angle
`θ` between the rays `u`, `v`; `PatternRule.dir`: the uniform probability measure on directions;
`TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`; `Polygon.Frame a b c`: orthonormal.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoWinners

open Polygon (Frame)
open TakeOver (share)

/-! ### 1. The combinatorial theorem -/

section Graph
variable {V : Type}

/-- `v` is the winner of the base `t` for the strength `f`: it is in `t` and stronger than the others. -/
def Winner {α : Type*} [LT α] (f : V → α) (t : Finset V) (v : V) : Prop := v ∈ t ∧ ∀ w ∈ t, w ≠ v → f w < f v

/-- A vertex outside a member of `T` is joined to at most one vertex of it.  (For distinct real rays in
3-space this is always true, `separate_of_rays`; for sets of three joined vertices it follows from "no
4-cycle", `separate_of_no_square`.) -/
def Separate (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, ∀ y, y ∉ t → ∀ x ∈ t, ∀ z ∈ t, G.Adj y x → G.Adj y z → x = z

/-- **The combinatorial theorem of 044.**  Any finite graph, any list `T` of non-empty sets of pairwise
joined vertices with `Separate`; any strength `f` without ties between joined vertices.  If there is no
colouring, two disjoint members of `T` have joined winners. -/
def SelectionTheorem : Prop :=
  ∀ {V α : Type} [Finite V] [LinearOrder α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α),
    (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T → (∀ v u, G.Adj v u → f v ≠ f u) →
    GraphUncolourable G T →
      ∃ A ∈ T, ∃ B ∈ T, ∃ a b, Disjoint A B ∧ Winner f A a ∧ Winner f B b ∧ G.Adj a b

/-- **With the converse**: there is no colouring if and only if every order of the vertices gives two disjoint
members of `T` with joined winners. -/
def SelectionIff : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset (Finset V)),
    (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (GraphUncolourable G T ↔ ∀ f : V → ℕ, Function.Injective f →
      ∃ A ∈ T, ∃ B ∈ T, ∃ a b, Disjoint A B ∧ Winner f A a ∧ Winner f B b ∧ G.Adj a b)

/-- `a` is the strongest vertex of `t` among those not joined to `v`. -/
def WinnerAway {α : Type*} [LT α] (G : SimpleGraph V) (v : V) (f : V → α) (t : Finset V) (a : V) : Prop :=
  a ∈ t ∧ ¬G.Adj v a ∧ ∀ w ∈ t, ¬G.Adj v w → w ≠ a → f w < f a

/-- **The version with a ray fixed to 1.**  If no colouring gives `v` the value 1, then two disjoint members
of `T` that do not contain `v` have joined winners; the neighbours of `v` cannot win. -/
def FixedOne : Prop :=
  ∀ {V α : Type} [Finite V] [LinearOrder α] (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) (f : V → α),
    (∀ t ∈ T, 2 ≤ t.card ∧ G.IsClique t) → Separate G T → (∀ v u, G.Adj v u → f v ≠ f u) →
    (∀ c : Set V, v ∈ c → (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) → ∃ t ∈ T, ∀ a ∈ t, a ∉ c) →
      ∃ A ∈ T, ∃ B ∈ T, ∃ a b, v ∉ A ∧ v ∉ B ∧ Disjoint A B ∧ WinnerAway G v f A a ∧ WinnerAway G v f B b ∧
        G.Adj a b

end Graph

/-! ### 2. The angular theorem -/

/-- The gap function of the text. -/
noncomputable def gapF (t : ℝ) : ℝ := 2 * Real.arcsin (Real.sin (t / 2) / √2) / Real.pi

/-- `A₀ = 2 f(π/4) - f(π/2) = 0.01555…`: one ray wins and one given blocker is stronger, at the worst angle. -/
noncomputable def A0 : ℝ := 2 * gapF (Real.pi / 4) - gapF (Real.pi / 2)

/-- `u = tan (π/8)`. -/
noncomputable def uu : ℝ := √2 - 1

/-- `g = -f''(π/4)`. -/
noncomputable def gg : ℝ :=
  Real.sin (Real.pi / 8) / (2 * Real.pi * √(1 + Real.cos (Real.pi / 8) ^ 2) ^ 3)

/-- `K = (g + c² u / (π (2 + u²)^(3/2))) / 4 = 0.0095683…` with `c = (1 + u²)/2`. -/
noncomputable def KK : ℝ :=
  (gg + ((1 + uu ^ 2) / 2) ^ 2 * uu / (Real.pi * √(2 + uu ^ 2) ^ 3)) / 4

/-- The directions nearer to `a` than to `m` and `n` (unit vectors): `a` wins the base `a, m, n`. -/
def Win (a m n : E) : Set E := {p | ⟪p, m⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, n⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2}

/-- The price of a contact with the constants `A` and `K`: two bases `a, m, n` and `b, m', n'` with `a ⟂ b`.
Both `a` and `b` win for at most the share `2A - K (cos² 2α + cos² 2β)` of the directions; `α` is the angle
between `b` and `m` (`cos² 2α` is the same for `n`), `β` the angle between `a` and `m'`. -/
def ContactPrice (A K : ℝ) : Prop :=
  ∀ a m n b m' n' : E, Frame a m n → Frame b m' n' → ⟪a, b⟫_ℝ = 0 →
    PatternRule.dir.real (Win a m n ∩ Win b m' n') ≤
      2 * A - K * ((1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2 + (1 - 2 * ⟪a, m'⟫_ℝ ^ 2) ^ 2)

/-- **The angular theorem (1) of 044.** -/
def AngularTheorem : Prop := ContactPrice A0 KK

/-- **Both constants are sharp** (044, "sharp in order"): no smaller `A`, whatever `K` is; and with `A = A₀`
no larger `K`. -/
def SharpTheorem : Prop := (∀ A K, ContactPrice A K → A0 ≤ A) ∧ ∀ K, ContactPrice A0 K → K ≤ KK

/-! ### 3. The count of contacts -/

section Rays
variable {V : Type}

/-- The contacts of the list `T`: `(A, B, a, b)` with `A`, `B` disjoint members of `T` and rays `a` in `A`, `b`
in `B` at a right angle.  Every contact is listed twice, also as `(B, A, b, a)`. -/
noncomputable def contacts (x : V → E) (T : Finset (Finset V)) :
    Finset ((Finset V × Finset V) × V × V) :=
  {q ∈ (T ×ˢ T) ×ˢ (T.biUnion id ×ˢ T.biUnion id) |
    Disjoint q.1.1 q.1.2 ∧ q.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.2 ∧ (orthGraph x).Adj q.2.1 q.2.2}

/-- `N`: the number of sets of two bases of `T` in contact (disjoint, some right angle between them). -/
noncomputable def numContacts (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ((T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B,
    (orthGraph x).Adj a b).card

/-- `cos² 2α` at one end of a contact: `α` is the angle between `b` and a mate of `a` in `A`.  (Written as the
mean over the two mates, which give the same number: `turn_eq`.) -/
noncomputable def turn (x : V → E) (A : Finset V) (a b : V) : ℝ :=
  (∑ u ∈ A.erase a, Turns.cosTwoSq x b u) / 2

/-- `D`: the sum of `cos² 2α + cos² 2β` over the contacts. -/
noncomputable def turnSum (x : V → E) (T : Finset (Finset V)) : ℝ :=
  ∑ q ∈ contacts x T, turn x q.1.1 q.2.1 q.2.2

/-- **Inequality (2) of 044** with the constants `A`, `K`. -/
def CountTheorem (A K : ℝ) : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → 1 ≤ 2 * A * numContacts x T - K * turnSum x T

/-- **At least 33 contacts**, and with exactly 33 the turns are small. -/
def ThirtyThree : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T →
      33 ≤ numContacts x T ∧ (numContacts x T = 33 → turnSum x T < 2.766)

/-- The same for a Kochen-Specker system and all its bases. -/
def ThirtyThreeKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    33 ≤ numContacts x ((orthGraph x).cliqueFinset 3) ∧
      (numContacts x ((orthGraph x).cliqueFinset 3) = 33 → turnSum x ((orthGraph x).cliqueFinset 3) < 2.766)

end Rays

end TwoWinners
