import Exchange.Examples
import SharpContacts.Statement
import ForcedConway.Graphs

/-!
# 31 pairs of bases in contact force Conway and Kochen: definitions and statements (math-model 056bp42)

Definitions and statements (as `Prop`s) only.  Data: `Graphs.lean`.  Theorems: `Formula.lean` (the formula for `J`), `Kochen.lean` (the lists of Conway and Kochen, by the kernel), `Colour.lean` (each graph has
a colouring; no graph but one in a system without a colouring), `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring; `orthGraph x`: all right angles; `Exchange.Examples`: `ck : Fin 31 → E`, the 31 rays of Conway and
Kochen in the order of `ck31.txt` (`ck i = vec (z i)`, integer coordinates `z i`, `dot` their product); `StrongLinks`: `Bases x e` (different bases `e i`; common rays allowed), `touching x e` (the pairs of bases
without a common ray and with a right angle between them: **their number is `J`**), `contacts x e` (the different right angles between such bases: their number is `E`); `ExtremeEights`: `old e` (the rays of the
bases), `NineThirty 31` (056bp39: `E ≤ 30` on nine bases); `SharpContacts`: `AtMost n T J` (at most `J` pairs among `T` bases of a system without a colouring on at most `n` rays; 056bp40: `AtMost 31 8 25`,
`AtMost 31 9 31`), `MarkedGraph`, `Partial` (the filters and the colour test of the search for outside rays).
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

open Exchange.Examples

/-! ### 1. The formula for `J` -/

variable {V : Type} {n : ℕ}

/-- `r(u)`: the number of listed bases through the ray `u`. -/
noncomputable def mult (e : Fin n → Fin 3 → V) (u : V) : ℕ := (univ.filter fun i => u ∈ StrongLinks.setOf e i).card

/-- `b`: one if a listed base contains both rays, zero otherwise. -/
noncomputable def common (e : Fin n → Fin 3 → V) (u v : V) : ℕ := if ∃ i, u ∈ StrongLinks.setOf e i ∧ v ∈ StrongLinks.setOf e i then 1 else 0

/-- The right angles between listed rays, as ordered pairs: **each right angle occurs twice**, as `(u, v)` and as `(v, u)`. -/
noncomputable def angles (x : V → E) (e : Fin n → Fin 3 → V) : Finset (V × V) := (ExtremeEights.old e ×ˢ ExtremeEights.old e).filter fun p => ⟪x p.1, x p.2⟫_ℝ = 0

/-- **Section 1, the formula**: `J = Σ (r(u) - b)(r(v) - b)` over the right angles `uv` between listed rays; here the sum is over ordered pairs, so it is `2 J`. -/
def Formula : Prop := ∀ (V : Type) (n : ℕ) (x : V → E) (e : Fin n → Fin 3 → V), Bases x e →
  2 * (touching x e).card = ∑ p ∈ angles x e, (mult e p.1 - common e p.1 p.2) * (mult e p.2 - common e p.1 p.2)

/-! ### 2. Conway and Kochen -/

/-- **The rays `x` are those of Conway and Kochen** up to an orthogonal transformation `U` (and the lengths and signs of the vectors); `σ` numbers them. -/
def IsCKBy {V : Type} (x : V → E) (σ : V ≃ Fin 31) : Prop := ∃ U : E ≃ₗᵢ[ℝ] E, ∀ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • U (ck (σ v))
def IsCK {V : Type} (x : V → E) : Prop := ∃ σ : V ≃ Fin 31, IsCKBy x σ

/-- The 17 bases of Conway and Kochen in the order of the text (`triples` in `thirty_one_graphs.py`), numbered from zero. -/
def base17 : Fin 17 → Fin 3 → Fin 31 := ![![15, 3, 0], ![15, 4, 2], ![15, 6, 5], ![15, 7, 1], ![16, 14, 3], ![20, 10, 0], ![20, 11, 8], ![20, 12, 9], ![21, 18, 10], ![22, 19, 10], ![23, 16, 9], ![25, 14, 11],
  ![26, 21, 2], ![27, 24, 0], ![28, 19, 4], ![29, 17, 3], ![30, 13, 3]]

/-- The ten bases with 38 pairs. -/
def ten : Finset (Fin 17) := {2, 3, 5, 10, 11, 12, 13, 14, 15, 16}
/-- The four lists of nine: one of 2, 3, 15, 16 is deleted from the ten. -/
def nines : Finset (Finset (Fin 17)) := {ten.erase 2, ten.erase 3, ten.erase 15, ten.erase 16}

/-- The bases of a list, as a set of sets of rays (the order of the list and of the rays in a base is forgotten). -/
noncomputable def baseSet (e : Fin n → Fin 3 → V) : Finset (Finset V) := univ.image (StrongLinks.setOf e)

/-- The bases with the numbers in `S` of Conway and Kochen, as sets of rays of `x` numbered by `σ`. -/
noncomputable def ckBases (σ : V ≃ Fin 31) (S : Finset (Fin 17)) : Finset (Finset V) := S.image fun t => (StrongLinks.setOf base17 t).image σ.symm

/-- **The lists of Conway and Kochen** (section 2, `ck_contacts.py`): nine bases have at most 31 pairs, and 31 only for the four lists, with `E = 24`; ten bases have at most 38, and 38 only for the ten, with
`E = 25`; the five lists do have these numbers. -/
def KochenLists {V : Type} (x : V → E) (σ : V ≃ Fin 31) : Prop :=
  (∀ e : Fin 9 → Fin 3 → V, Bases x e → (touching x e).card ≤ 31 ∧ ((touching x e).card = 31 → (∃ S ∈ nines, baseSet e = ckBases σ S) ∧ (contacts x e).card = 24)) ∧
  (∀ e : Fin 10 → Fin 3 → V, Bases x e → (touching x e).card ≤ 38 ∧ ((touching x e).card = 38 → baseSet e = ckBases σ ten ∧ (contacts x e).card = 25)) ∧
  (∀ S ∈ nines, ∃ e : Fin 9 → Fin 3 → V, Bases x e ∧ baseSet e = ckBases σ S ∧ (touching x e).card = 31) ∧
  ∃ e : Fin 10 → Fin 3 → V, Bases x e ∧ baseSet e = ckBases σ ten ∧ (touching x e).card = 38

/-- **The nineteen positions of 049q**, as rays of Conway and Kochen. -/
def labels : Fin 19 → Fin 31 := ![0, 2, 3, 4, 9, 10, 11, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28]

/-- **049q** (a hypothesis here: no library has it): a system without a colouring on at most 31 rays, among them nineteen different rays with the right angles of the nineteen positions (other right angles are
allowed), is that of Conway and Kochen. -/
def NineteenFixed : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ∀ p : Fin 19 → V, Function.Injective p →
  (∀ i j, dot (z (labels i)) (z (labels j)) = 0 → ⟪x (p i), x (p j)⟫_ℝ = 0) → IsCK x

/-! ### 3. The 745 graphs and the two searches -/

def graph (m : Fin 745) : List ℕ := graphs.getD m []
/-- The number of old rays. -/
def size (m : Fin 745) : ℕ := (graph m).length
/-- The rays `i` and `j` of the graph `m` are at a right angle. -/
def joined (m : Fin 745) (i j : Fin (size m)) : Bool := ((graph m).getD i 0).testBit j

/-- The rays `q i` have the right angles of the graph `m` and no others. -/
structure IsGraph {V : Type} (x : V → E) (m : Fin 745) (q : Fin (size m) → V) : Prop where
  inj : Function.Injective q
  angle : ∀ i j, ⟪x (q i), x (q j)⟫_ℝ = 0 ↔ joined m i j = true

/-- **The search of 056bp41** (`repeated_nine.py` and the programs before it): nine bases with `J = 31`, `E < 31` and at most 25 pairs in any eight of them have one of the 745 graphs on their rays. -/
def Repeated : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Bases x e → (touching x e).card = 31 → (contacts x e).card < 31 → (∀ k : Fin 9, (touching x fun i => e (k.succAbove i)).card ≤ 25) →
  ∃ (m : Fin 745) (q : Fin (size m) → V), IsGraph x m q ∧ ExtremeEights.old e = univ.image q

/-- **The search of 056bp42** (sections 3 to 5; `repeated_outside.py` with `outside_supports.cpp`, both runs): the old rays have one of the 744 other graphs, there are at least one and in all at most 31 rays, and
the outside rays have the properties of the marked graphs: then some old colouring passes the test for some partial assignment (at the 254 terminals: the full graph has a colouring, or no such rays exist).
It speaks of rays, so it contains the coordinates of 056bp41 and the rule of section 4 for the four graphs with rotating pairs. -/
def Extensions : Prop := ∀ (V : Type) (x : V → E) (m : Fin 745) (q : Fin (size m) → V), m.val ≠ ckIndex → RealRays x → IsGraph x m q → ∀ O : Finset V, Disjoint (univ.image q) O → 1 ≤ O.card →
  size m + O.card ≤ 31 → SharpContacts.MarkedGraph (orthGraph x) (univ.image q) O → ∃ c D H I, SharpContacts.Partial (orthGraph x) (univ.image q) O c D H I

/-! ### 4. The theorem and the table -/

/-- **056bp42**: nine bases with `J = 31`, or ten with `J = 38`, in a system without a colouring on at most 31 rays: it is that of Conway and Kochen. -/
def Forced : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 →
  ((∃ e : Fin 9 → Fin 3 → V, Bases x e ∧ (touching x e).card = 31) ∨ ∃ e : Fin 10 → Fin 3 → V, Bases x e ∧ (touching x e).card = 38) → IsCK x

/-- At most `J` pairs among any `T` bases of a system without a colouring on at most 31 rays **other than that of Conway and Kochen** (so: of any such system on at most 30 rays). -/
def AtMostOther (T J : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ¬IsCK x → ∀ e : Fin T → Fin 3 → V, Bases x e → (touching x e).card ≤ J

/-- **The table of section 1.** -/
def Table : Prop := (SharpContacts.AtMost 31 9 31 ∧ SharpContacts.AtMost 31 10 38 ∧ SharpContacts.AtMost 31 11 45 ∧ SharpContacts.AtMost 31 12 54) ∧
  (AtMostOther 9 30 ∧ AtMostOther 10 37 ∧ AtMostOther 11 45 ∧ AtMostOther 12 54) ∧
  (SharpContacts.AtMost 30 9 30 ∧ SharpContacts.AtMost 30 10 37 ∧ SharpContacts.AtMost 30 11 45 ∧ SharpContacts.AtMost 30 12 54)

end ForcedConway
