import TriangleRules.Statement

/-!
# Seven bases with all possible contacts: definitions (math-model 057e, sections 1 to 3)

Only definitions.  `E` is Euclidean 3-space (`lean-rules`).  A ray is given by a nonzero vector; two vectors give the same
ray if each is a multiple of the other.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SevenFrames

/-- Three nonzero, pairwise orthogonal vectors: the rays of a base. -/
structure IsBase (B : Fin 3 → E) : Prop where
  ne_zero : ∀ a, B a ≠ 0
  orth : ∀ a b, a ≠ b → ⟪B a, B b⟫_ℝ = 0

/-- `u` and `v` lie on one line (used for nonzero vectors: the same ray). -/
def OnRay (u v : E) : Prop := ∃ r : ℝ, u = r • v

/-- The bases have no ray in common. -/
def Apart (A B : Fin 3 → E) : Prop := ∀ a b, ¬OnRay (A a) (B b)

/-- Some ray of the first base is orthogonal to some ray of the second. -/
def InContact (A B : Fin 3 → E) : Prop := ∃ a b, ⟪A a, B b⟫_ℝ = 0

/-- The two bases consist of the same three rays. -/
def SameBase (A B : Fin 3 → E) : Prop := ∀ a, ∃ b, OnRay (A a) (B b)

/-- **No mixed triple**: no three pairwise disjoint bases supply one ray each forming another orthogonal triple. -/
def NoMixedTriple {ι : Type*} (B : ι → Fin 3 → E) : Prop :=
  ∀ i j k, Apart (B i) (B j) → Apart (B i) (B k) → Apart (B j) (B k) →
    ∀ a b c, ¬(⟪B i a, B j b⟫_ℝ = 0 ∧ ⟪B i a, B k c⟫_ℝ = 0 ∧ ⟪B j b, B k c⟫_ℝ = 0)

/-- **The displayed pattern**: the entry `i, j` is the slot in base `i` of the contact with base `j`; the entries on the
diagonal have no meaning, and the entries `5, 6` and `6, 5` are the slot of the shared ray. -/
def shown : Fin 7 → Fin 7 → Fin 3 :=
  ![![0, 0, 0, 0, 1, 1, 1],
    ![0, 0, 1, 1, 0, 2, 2],
    ![0, 1, 0, 2, 0, 2, 2],
    ![0, 1, 2, 0, 2, 0, 1],
    ![0, 1, 2, 0, 0, 2, 1],
    ![0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0]]

/-- The bases `B`, put in another order `σ` and with the rays of each base in another order `τ`, are in contact as displayed:
bases number 5 and 6 share the rays in slot 0, and for every other pair the rays in the displayed slots are orthogonal. -/
def Displayed (B : Fin 7 → Fin 3 → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 7)) (τ : Fin 7 → Equiv.Perm (Fin 3)),
    OnRay (B (σ 5) (τ 5 0)) (B (σ 6) (τ 6 0)) ∧
      ∀ i j, i ≠ j → ¬(i = 5 ∧ j = 6) → ¬(i = 6 ∧ j = 5) →
        ⟪B (σ i) (τ i (shown i j)), B (σ j) (τ j (shown j i))⟫_ℝ = 0

/-- **The seven-base theorem, all bases disjoint.** -/
def SevenApartTheorem : Prop :=
  ∀ B : Fin 7 → Fin 3 → E, (∀ i, IsBase (B i)) → (∀ i j, i ≠ j → Apart (B i) (B j)) →
    (∀ i j, i ≠ j → InContact (B i) (B j)) → ¬NoMixedTriple B

/-- **The seven-base theorem, one sharing pair** `i₀, j₀`. -/
def SevenOnePairTheorem : Prop :=
  ∀ (B : Fin 7 → Fin 3 → E) (i₀ j₀ : Fin 7), (∀ i, IsBase (B i)) → i₀ ≠ j₀ → ¬Apart (B i₀) (B j₀) →
    ¬SameBase (B i₀) (B j₀) →
    (∀ i j, i ≠ j → ¬(i = i₀ ∧ j = j₀) → ¬(i = j₀ ∧ j = i₀) → Apart (B i) (B j) ∧ InContact (B i) (B j)) →
    NoMixedTriple B → Displayed B

end SevenFrames
