import DirectedContacts.Statement
import SevenStarts.General

/-!
# Splitting repeated rays into independent slots: definitions (math-model 056al, sections 1 and 2)

Definitions only.  Theorems: `Kernel.lean` (graphs with arrows), `Core.lean` (contexts of any size), `Main.lean` (the theorems of the text),
`Uses.lean` (consequences for lists of bases of ℝ³); controls: `Examples.lean`, `Sharp.lean`.

`G` is a graph on `V` (joined = at a right angle), finite or not; `ι` numbers the listed bases, so a base may be listed twice.
From `NoFourfold`: `NoSquare G`: no cycle of four different vertices; from `SevenStarts`: `perpGraph 𝕜 x`: different rays at a right angle, `𝕜 = ℝ` or `ℂ`.
-/

namespace SplitSlots

section
variable {ι V : Type*}

/-- No two members of `S` are joined. -/
def Free (G : SimpleGraph V) (S : Set V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b

/-- **A simple cycle of the incidence graph** of the contexts `E i` and their members, through `k` contexts: contexts `c 0, …, c (k-1)`,
different as sets, and different vertices `r 0, …, r (k-1)` with `r i` and `r (i+1)` in `c i`; `i` is counted modulo `k`. -/
structure Ring (E : ι → Set V) (k : ℕ) (c : ZMod k → ι) (r : ZMod k → V) : Prop where
  contexts : Function.Injective fun i => E (c i)
  rays : Function.Injective r
  mem : ∀ i, r i ∈ E (c i) ∧ r (i + 1) ∈ E (c i)

/-- No simple cycle of the incidence graph has an odd number of contexts. -/
def NoOddRing (E : ι → Set V) : Prop := ∀ k : ℕ, 1 < k → Odd k → ∀ c r, ¬Ring E k c r

/-- The **eligible** members of the base `T i`: those that are not in the set `D` of discarded vertices.  This is the context of `T i`. -/
def elig (T : ι → Finset V) (D : Set V) (i : ι) : Set V := {a | a ∈ T i ∧ a ∉ D}

/-- **The easier problem**: `f` picks one eligible slot in every context, and no two picks are joined if they come from bases without a
common member.  Picks for different occurrences of a vertex are independent, and joined picks from bases that meet are allowed. -/
def SlotChoice (G : SimpleGraph V) (T : ι → Finset V) (D : Set V) (f : ι → V) : Prop :=
  (∀ i, f i ∈ elig T D i) ∧ ∀ i j, Disjoint (T i) (T j) → ¬G.Adj (f i) (f j)

/-- A vertex outside a listed base is joined to at most one vertex of it. -/
def Separate (G : SimpleGraph V) (T : ι → Finset V) : Prop :=
  ∀ i, ∀ y, y ∉ T i → ∀ a ∈ T i, ∀ b ∈ T i, G.Adj y a → G.Adj y b → a = b

/-! ### One vertex prescribed -/

/-- The listed bases that miss `x`. -/
def miss (T : ι → Finset V) (x : V) : {i // x ∉ T i} → Finset V := fun i => T i.1

/-- The neighbours of `x`: they are discarded when `x` is 1. -/
def nbr (G : SimpleGraph V) (x : V) : Set V := {a | G.Adj x a}

/-- **The contexts when `x` is prescribed at one**: the bases that miss `x`, without the neighbours of `x`. -/
def ctx (G : SimpleGraph V) (T : ι → Finset V) (x : V) : {i // x ∉ T i} → Set V := elig (miss T x) (nbr G x)

/-- `S` (the 1s) is a colouring with `x` at one: no two joined, exactly one in every listed base, also in those through `x`. -/
def ColouringAt (G : SimpleGraph V) (T : ι → Finset V) (x : V) (S : Set V) : Prop :=
  Free G S ∧ x ∈ S ∧ ∀ i, ∃! a, a ∈ T i ∧ a ∈ S

/-- The base `t` leaves a **full context**: no member is joined to `x`.  (The others leave a binary one.) -/
def Full (G : SimpleGraph V) (x : V) (t : Finset V) : Prop := ∀ a ∈ t, ¬G.Adj x a

/-- The full contexts, as different sets. -/
def fulls (G : SimpleGraph V) (T : ι → Finset V) (x : V) : Set (Finset V) := {t | x ∉ t ∧ Full G x t ∧ ∃ i, T i = t}

end

end SplitSlots
