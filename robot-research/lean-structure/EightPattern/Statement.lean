import AlmostAllContacts.Family
import EightPattern.Check

/-!
# Eight disjoint bases with 25 contacts (math-model 057i, section 2): definitions

The theorem itself, `AlmostAllContacts.EightUnique`, and the pattern `AlmostAllContacts.shown8` are stated in
`AlmostAllContacts/Statement.lean`.  Here are the words used in between, about tables of slots: `sl i j < 3` is the slot in base `i` of the
contact with base `j`, and `sl i j = 3` means that there is no contact.
-/

namespace EightPattern
open AlmostAllContacts (Real' rel shown8 InList)

/-- **Exactly three contacts are missing, and they have six different ends.** -/
def Three (sl : ℕ → ℕ → ℕ) : Prop :=
  ∃ a b c d e f : ℕ, (a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 8 ∧ e < 8 ∧ f < 8) ∧ [a, b, c, d, e, f].Nodup ∧
    ∀ i j, i < 8 → j < 8 → i ≠ j → (sl i j = 3 ↔ InList [(a, b), (c, d), (e, f)] i j)

/-- The table is the pattern `shown8`, for some order `σ` of the bases and orders `τ i` of their rays. -/
def IsShown (sl : ℕ → ℕ → ℕ) : Prop :=
  ∃ (σ : ℕ → ℕ) (τ : ℕ → Equiv.Perm (Fin 3)), (∀ i, i < 8 → σ i < 8) ∧ (∀ i j, i < 8 → j < 8 → σ i = σ j → i = j) ∧
    ∀ i j : Fin 8, i ≠ j → rel σ τ sl i j = shown8 i j

/-- The tables that have to be excluded: eight disjoint bases without an external triangle, three missing contacts with six different ends, and
not the pattern `shown8`. -/
def X8 (sl : ℕ → ℕ → ℕ) : Prop := Real' 8 sl ∧ Three sl ∧ ¬IsShown sl

/-- `t` is a full table of eight bases with the missing contacts `0, 5`; `1, 6`; `2, 7`: the digit in base 8 number `9 i + j` is `a + 1` if base `i`
has its contact with base `j` in slot `a`, and `4` if there is no contact.  (`hz 2` has the digit 4 at these six places and is 0 elsewhere.) -/
def FullTable (t : ℕ) : Prop :=
  ∀ i j : Fin 8, i ≠ j → 1 ≤ AlmostAllContacts.dg t i j ∧ AlmostAllContacts.dg t i j ≤ 4 ∧ (AlmostAllContacts.dg t i j = 4 ↔ AlmostAllContacts.dg (hz 2) i j = 4)

/-- **The one hypothesis that is left: a statement about finitely many whole numbers, without real numbers and without bases in space.**
Every full table with the three missing contacts, except the pattern `shown8`, has a certificate: a whole number `w` that one of the two checking
programs accepts.  `certOK` is the program of `AlmostAllContacts` (signs; equal logarithms; triangle or cycle of four), `strictOK` the one of
`Check.lean` (strict inequalities between logarithms). -/
def EveryTableClosed : Prop :=
  ∀ t < 8 ^ 72, FullTable t → ¬IsShown (fun i j => AlmostAllContacts.dg t i j - 1) → ∃ w, AlmostAllContacts.certOK 8 t w = true ∨ strictOK 8 t w = true

end EightPattern
