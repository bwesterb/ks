import TwoMoreLines.Statement

/-!
# Three more bases after seven bases with all contacts: definitions and statements (math-model 056bp24)

Definitions and statements (as `Prop`s) only.  Theorems: `Repair.lean` (section 2, the general repair), `Fail.lean` (section 2, when a colour fails), `Main.lean`; controls: `Examples.lean`; axioms:
`Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `IsKS x`: nonzero vectors on different lines without a colouring;
`EndPrices.bases G`: all triangles of `G`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SevenAndThree

/-! ### Section 2: selections and choices -/

section
variable {V : Type*}

/-- No two rays of `S` are at a right angle. -/
def Independent (G : SimpleGraph V) (S : Set V) : Prop := ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w

/-- **No four-cycle**: two different rays have at most one common ray at right angles. -/
def NoSquare (G : SimpleGraph V) : Prop := ∀ u v w z, u ≠ v → G.Adj u w → G.Adj v w → G.Adj u z → G.Adj v z → w = z

/-- `a` is **available** for the selection `c`: no selected ray is at a right angle to it. -/
def Available (G : SimpleGraph V) (c : Set V) (a : V) : Prop := ∀ o ∈ c, ¬G.Adj a o

/-- One available ray in each new base; choices at disjoint new bases are not at a right angle. -/
structure Choice {ι : Type*} (G : SimpleGraph V) (F : ι → Finset V) (c : Set V) (x : ι → V) : Prop where
  mem : ∀ i, x i ∈ F i
  free : ∀ i, Available G c (x i)
  apart : ∀ i j, Disjoint (F i) (F j) → ¬G.Adj (x i) (x j)

/-- `a` is the only available ray of `T`. -/
def Only (G : SimpleGraph V) (c : Set V) (T : Finset V) (a : V) : Prop := a ∈ T ∧ Available G c a ∧ ∀ b ∈ T, Available G c b → b = a

/-- `a` is the only available ray of `T`, and not selected. -/
def Forced (G : SimpleGraph V) (c : Set V) (T : Finset V) (a : V) : Prop := Only G c T a ∧ a ∉ c

end

/-! ### The seven bases -/

/-- Nonzero vectors on different lines. -/
def RealRays {V : Type} (x : V → E) : Prop := (∀ v, x v ≠ 0) ∧ ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- **Seven disjoint bases with all 21 contacts**; `e i 0, e i 1, e i 2` are the rays of the base `i`.  Triangles across three bases are allowed. -/
structure SevenContacts {V : Type} (x : V → E) (e : Fin 7 → Fin 3 → V) : Prop where
  base : ∀ i a b, a ≠ b → ⟪x (e i a), x (e i b)⟫_ℝ = 0
  disjoint : ∀ i j a b, e i a = e j b → i = j ∧ a = b
  contact : ∀ i j, i ≠ j → ∃ a b, ⟪x (e i a), x (e j b)⟫_ℝ = 0

/-- The table of 056bp23, section 2: the slot in base `i` of the contact with base `j` (no meaning for `i = j`). -/
def slot : Fin 7 → Fin 7 → Fin 3 :=
  ![![0, 0, 0, 0, 1, 1, 2],
    ![0, 0, 0, 1, 1, 1, 2],
    ![0, 0, 0, 1, 1, 2, 2],
    ![0, 1, 2, 0, 2, 1, 0],
    ![0, 1, 2, 2, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0, 2],
    ![0, 1, 1, 2, 0, 2, 0]]

/-- The contacts are those of the table. -/
def AsShown {V : Type} (x : V → E) (e : Fin 7 → Fin 3 → V) : Prop := ∀ i j, i ≠ j → ⟪x (e i (slot i j)), x (e j (slot j i))⟫_ℝ = 0

/-- **The search of 056bp23** (`complete_seven.cpp`, `complete_seven.py`), the only hypothesis: up to the order of the bases and of the rays in each base there is one table of contacts. -/
def OnePattern : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e →
  ∃ (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)), AsShown x fun i a => e (σ i) (τ i a)

/-! ### The statements -/

/-- **A colouring of the seven bases and of the bases in `N`**: a selection `S` without right angles that has a ray in each of the seven bases, in each triangle of their 21 rays (so in the transverse triples),
and in each base of `N`. -/
structure Colours {V : Type} (x : V → E) (e : Fin 7 → Fin 3 → V) (N : Finset (Finset V)) (S : Set V) : Prop where
  independent : Independent (orthGraph x) S
  triangle : ∀ i j k a b c, (orthGraph x).Adj (e i a) (e j b) → (orthGraph x).Adj (e i a) (e k c) → (orthGraph x).Adj (e j b) (e k c) → e i a ∈ S ∨ e j b ∈ S ∨ e k c ∈ S
  new : ∀ T ∈ N, ∃ v ∈ T, v ∈ S

/-- **056bp24**: with any three further bases there are at least four colourings, with different selections on the 21 old rays. -/
def FourColourings : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e → ∀ N : Finset (Finset V), N.card ≤ 3 → (∀ T ∈ N, (orthGraph x).IsNClique 3 T) →
  ∃ S : Fin 4 → Set V, (∀ m, Colours x e N (S m)) ∧ ∀ m n, m ≠ n → ∃ i a, ¬(e i a ∈ S m ↔ e i a ∈ S n)

/-- **The consequence for fourteen bases**: rays without a colouring with at most 14 bases in all do not contain seven disjoint bases with all contacts. -/
def FourteenBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → (EndPrices.bases (orthGraph x)).card ≤ 14 → ¬∃ e, SevenContacts x e

/-- **A prescribed ray**: for every ray `v` there are at least four colourings of the 11 old bases that select no ray at a right angle to `v`. -/
def FourWithPole : Prop := ∀ (V : Type) (x : V → E) (e : Fin 7 → Fin 3 → V), RealRays x → SevenContacts x e → ∀ v,
  ∃ S : Fin 4 → Set V, (∀ m, Colours x e ∅ (S m) ∧ Available (orthGraph x) (S m) v) ∧ ∀ m n, m ≠ n → ∃ i a, ¬(e i a ∈ S m ↔ e i a ∈ S n)

end SevenAndThree
