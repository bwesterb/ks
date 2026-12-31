import ExtremeEights.Statement

/-!
# At most 31 contacts on nine bases: definitions and statements (math-model 056bp30; 056bp32, section 1)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; both maxima are attained: `Examples.lean`; axioms: `Ax.lean`.
From `StrongLinks`: `Bases x e` (`n` different bases `e i` of real rays; common rays and further orthogonal triples are allowed); `marks x e`: the **missing pairs** `i < j` (a common ray, or disjoint without
contact); `touching x e`: the other pairs, their number is `J`; `contacts x e`: the different right angles between disjoint bases, their number is `E`; `Witness x e s p`: the right angle `s` occurs between the
bases of the pair `p`.  From `ExtremeEights`: `SharpNine`, `NineGraphs`, `IsGraph`, `old`.
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks ExtremeEights Finset

namespace NineContacts

/-- Four pairs without a common base; the base 8 is in none. -/
def four : Finset (Fin 9 × Fin 9) := {(0, 1), (2, 3), (4, 5), (6, 7)}

/-- The number of missing pairs at the base `k`. -/
noncomputable def missingAt {V : Type} {n : ℕ} (x : V → E) (e : Fin n → Fin 3 → V) (k : Fin n) : ℕ := ((marks x e).filter fun p => p.1 = k ∨ p.2 = k).card

/-! ### The computer results that are hypotheses -/

/-- **The search of 056bp30** (`nine_replacements.cpp`, no argument; no candidate is left): if exactly the four pairs `four` are missing then two pairs have the same contact.  (There are 32 other pairs.) -/
def NoFour : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → marks x e = four → (contacts x e).card ≤ 31

/-- **The search of 056bp32, section 2** (`nine_replacements.cpp 4` and `duplicate_witnesses.py`; 15 candidates are left): the same four missing pairs, and any contacts: `E ≤ 29`. -/
def FourMissing : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → marks x e = four → (contacts x e).card ≤ 29

/-- **`NineGraphs` with what `AtThirtyOne` gives as further conditions**: a weaker hypothesis. -/
def NineGraphsReduced : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (contacts x e).card = 31 → (∀ k : Fin 9, (contacts x fun i => e (k.succAbove i)).card ≤ 25) →
  (marks x e).card = 5 → (∀ s p q, Witness x e s p → Witness x e s q → p = q) → (∀ k, missingAt x e k ≤ 2) → ∃ m q, IsGraph x m q ∧ old e = univ.image q

/-! ### The statements -/

/-- **056bp30**: `E ≤ 31` and `J ≤ 32`. -/
def MaxNine : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (contacts x e).card ≤ 31 ∧ (touching x e).card ≤ 32

/-- **056bp30, section 4**: both numbers are attained. -/
def Attained : Prop := (∃ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e ∧ 31 ≤ (contacts x e).card) ∧ ∃ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e ∧ 32 ≤ (touching x e).card

/-- **056bp32, section 1**: `E = 31`, and at most 25 contacts in any eight of the nine bases.  Then `J = 31`, there are five missing pairs, no contact occurs twice, no base has three missing pairs, and some base
has two, such that the three missing pairs of the other eight are not a triangle. -/
def AtThirtyOne : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (contacts x e).card = 31 → (∀ k : Fin 9, (contacts x fun i => e (k.succAbove i)).card ≤ 25) →
  (touching x e).card = 31 ∧ (marks x e).card = 5 ∧ (∀ s p q, Witness x e s p → Witness x e s q → p = q) ∧ (∀ k, missingAt x e k ≤ 2) ∧
  ∃ k, missingAt x e k = 2 ∧ (marks x fun i => e (k.succAbove i)).card = 3 ∧
    ∀ a b c : Fin 8, a ≠ b → b ≠ c → a ≠ c → ¬(Marked x e (k.succAbove a) (k.succAbove b) ∧ Marked x e (k.succAbove b) (k.succAbove c) ∧ Marked x e (k.succAbove a) (k.succAbove c))

end NineContacts
