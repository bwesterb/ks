import TwoMoreLines.Statement
import SevenFrames.Statement

/-!
# Disjoint bases with almost all contacts (math-model 057f and 057i): definitions and statements

Only definitions and statements (as `Prop`s).  From other libraries: `E` (Euclidean 3-space); `TwoMoreLines.DisjointBases e`: the
`e i` are bases (three nonzero rays at right angles), no two with a common ray, and there is no external triangle;
`TwoMoreLines.contacts e`: the number of pairs of bases with a right angle between them; `TwoMoreLines.ContactBound k N`: `k` such
bases have at most `N` contacts.
-/

open scoped InnerProductSpace
open TriangleRules
open TwoMoreLines (DisjointBases contacts ContactBound)

namespace AlmostAllContacts

/-- Bases `i` and `j` are in contact. -/
def Contact {n : ℕ} (e : Fin n → Fin 3 → E) (i j : Fin n) : Prop := ∃ a b, ⟪e i a, e j b⟫_ℝ = 0

/-- The pair `{i, j}` is in the list `H`. -/
def InList (H : List (ℕ × ℕ)) (i j : ℕ) : Prop := (i, j) ∈ H ∨ (j, i) ∈ H

instance (H : List (ℕ × ℕ)) (i j : ℕ) : Decidable (InList H i j) := by unfold InList; infer_instance

/-- **No `n` disjoint bases without an external triangle whose pairs without contact are exactly the pairs in the list `H`.** -/
def NoFamily (n : ℕ) (H : List (ℕ × ℕ)) : Prop :=
  ∀ e : Fin n → Fin 3 → E, DisjointBases e → ¬∀ i j : Fin n, i ≠ j → (¬Contact e i j ↔ InList H i j)

/-- The bases `0, …, n - 1` minus the pairs in `H`: the graphs of missing contacts that have to be excluded. -/
def twoOfEight : List (ℕ × ℕ) := [(0, 1), (2, 3)]
def pathAndEdge : List (ℕ × ℕ) := [(0, 1), (1, 2), (3, 4)]
def path4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]
def triangle : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2)]
def fourOfNine : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5), (6, 7)]
def path3Three : List (ℕ × ℕ) := [(0, 1), (1, 2), (3, 4), (5, 6), (7, 8)]
def path4Two : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (4, 5), (6, 7)]
def triangleTwo : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 2), (3, 4), (5, 6)]

/-- **057f, section 4**: eight bases have at most 25 contacts, and if there are 25, the three missing contacts have six different ends. -/
def EightTheorem : Prop :=
  ContactBound 8 25 ∧ ∀ e : Fin 8 → Fin 3 → E, DisjointBases e → contacts e = 25 →
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬Contact e i j → Contact e i k

/-- **057f, last lines**: nine bases have at most 32 contacts, and if there are 32, the four missing contacts have eight different ends. -/
def NineTheorem : Prop :=
  ContactBound 9 32 ∧ ∀ e : Fin 9 → Fin 3 → E, DisjointBases e → contacts e = 32 →
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬Contact e i j → Contact e i k

/-- **The pattern of 057i, section 2**: the entry `i, j` is the slot in base `i` of the contact with base `j`; `3` (a dot in the text):
no contact; the entries on the diagonal have no meaning. -/
def shown8 : Fin 8 → Fin 8 → ℕ :=
  ![![3, 0, 0, 0, 1, 3, 1, 2],
    ![0, 3, 1, 1, 0, 0, 2, 0],
    ![0, 1, 3, 2, 0, 0, 3, 2],
    ![0, 1, 2, 3, 2, 0, 0, 1],
    ![0, 1, 2, 1, 3, 0, 2, 3],
    ![3, 0, 1, 2, 2, 3, 1, 1],
    ![0, 1, 3, 2, 2, 0, 3, 2],
    ![0, 1, 1, 2, 3, 0, 1, 3]]

/-- The bases `e`, in another order `σ` and with the rays of each base in another order `τ`, have their right angles exactly as in
`shown8`. -/
def Shown8 (e : Fin 8 → Fin 3 → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 8)) (τ : Fin 8 → Equiv.Perm (Fin 3)), ∀ i j, i ≠ j → ∀ a b : Fin 3,
    ⟪e (σ i) (τ i a), e (σ j) (τ j b)⟫_ℝ = 0 ↔ shown8 i j = a.val ∧ shown8 j i = b.val

/-- **057i, section 2** (the programs `matching.cpp` and `nine.py`): eight bases with 25 contacts have only one pattern. -/
def EightUnique : Prop := ∀ e : Fin 8 → Fin 3 → E, DisjointBases e → contacts e = 25 → Shown8 e

/-- **057i**, the two bounds: nine bases have at most 30 contacts, ten bases at most 37. -/
def NineTenTheorem : Prop := ContactBound 9 30 ∧ ContactBound 10 37

end AlmostAllContacts
