import OneFullTriple.Statement

/-!
# Two full triples and seven binary pairs always extend: definitions (math-model 056am)

Definitions only.  Theorems: `Cells.lean` (section 1, any number of full contexts), `Private.lean` (what minimality gives, section 2),
`Height.lean` (the height bound of section 5), `Rays.lean`, `Existence.lean`,
`Main.lean`, `General.lean`; controls: `Examples.lean`.

`κ` numbers the full contexts, `ρ` the members of a full context, `ι` the binary contexts.  In the text `κ` has two members, `ρ` three, `ι` seven.
-/

open scoped InnerProductSpace

namespace TwoFullTriples

/-! ### Slots, contacts, choices -/

/-- **The slots**: the members of the full contexts (the *roots*), and in every binary context the longer option `T i` and the shorter `S i`. -/
inductive Slot (κ ρ ι : Type) : Type
  | root (c : κ) (k : ρ)
  | long (i : ι)
  | short (i : ι)
  deriving DecidableEq, Fintype

namespace Slot

variable {κ ρ ι : Type}

/-- The context of a slot. -/
def ctx : Slot κ ρ ι → κ ⊕ ι
  | root c _ => .inl c
  | long i => .inr i
  | short i => .inr i

/-- A slot in a full context. -/
def IsRoot : Slot κ ρ ι → Prop
  | root _ _ => True
  | _ => False

end Slot

open Slot

variable {κ ρ ι : Type}

/-- A **formal choice** takes one slot in every context: the root `z c` in the full context `c`, and in the binary context `i` the longer option if
`l i`, otherwise the shorter one.  `Picked z l s`: the slot `s` is taken. -/
def Picked (z : κ → ρ) (l : ι → Prop) : Slot κ ρ ι → Prop
  | root c k => z c = k
  | long i => l i
  | short i => ¬l i

/-- **The contacts `G` prevent every formal choice**: each takes both ends of a contact. -/
def Obstructs (G : SimpleGraph (Slot κ ρ ι)) : Prop :=
  ∀ (z : κ → ρ) (l : ι → Prop), ∃ a b, G.Adj a b ∧ Picked z l a ∧ Picked z l b

/-- **No contact can be left out**: for every contact some formal choice takes both its ends and both ends of no other contact. -/
def Irredundant (G : SimpleGraph (Slot κ ρ ι)) : Prop :=
  ∀ a b, G.Adj a b → ∃ (z : κ → ρ) (l : ι → Prop), Picked z l a ∧ Picked z l b ∧
    ∀ a' b', G.Adj a' b' → Picked z l a' → Picked z l b' → s(a', b') = s(a, b)

/-! ### Arrows and cells -/

/-- **An arrow** from `u` to the longer option `T i`: `u` is in contact with the shorter option `S i`. -/
def Arrow (G : SimpleGraph (Slot κ ρ ι)) (u : Slot κ ρ ι) (i : ι) : Prop := G.Adj u (short i)

/-- `n` arrows lead from `u` to `w`. -/
inductive Walk (G : SimpleGraph (Slot κ ρ ι)) (u : Slot κ ρ ι) : ℕ → Slot κ ρ ι → Prop
  | nil : Walk G u 0 u
  | snoc {n : ℕ} {w : Slot κ ρ ι} {i : ι} : Walk G u n w → Arrow G w i → Walk G u (n + 1) (long i)

/-- **The cell `z`** (one root in every full context) **reaches `s`**: arrows lead to `s` from one of its roots. -/
inductive Reach (G : SimpleGraph (Slot κ ρ ι)) (z : κ → ρ) : Slot κ ρ ι → Prop
  | root (c : κ) : Reach G z (root c (z c))
  | step {u : Slot κ ρ ι} {i : ι} : Reach G z u → Arrow G u i → Reach G z (long i)

/-- **The cell reaches both ends of a contact.**  (A cell never reaches a shorter option, so such a contact is a *terminal* one: between roots and
longer options.) -/
def Ends (G : SimpleGraph (Slot κ ρ ι)) (z : κ → ρ) : Prop := ∃ a b, G.Adj a b ∧ Reach G z a ∧ Reach G z b

/-! ### Slots that may be the same ray -/

/-- Two contexts are **linked**: some contact joins them.  Then their bases have no common ray. -/
def Linked (G : SimpleGraph (Slot κ ρ ι)) (a b : Slot κ ρ ι) : Prop := ∃ a' b', G.Adj a' b' ∧ ctx a' = ctx a ∧ ctx b' = ctx b

/-- **`a` and `b` may be the same ray**: one of them is a root, they lie in different contexts, and these are not linked. -/
def MayEqual (G : SimpleGraph (Slot κ ρ ι)) (a b : Slot κ ρ ι) : Prop := (a.IsRoot ∨ b.IsRoot) ∧ ctx a ≠ ctx b ∧ ¬Linked G a b

/-- Slots whose rays are known to be at a right angle: different slots of one context, and contacts. -/
def Perp (G : SimpleGraph (Slot κ ρ ι)) (a b : Slot κ ρ ι) : Prop := a ≠ b ∧ (ctx a = ctx b ∨ G.Adj a b)

/-! ### The candidates of the search -/

/-- **The arrow graphs of the search**, as graphs of contacts.  Everything here is finite. -/
structure Candidate [LT ι] (G : SimpleGraph (Slot κ ρ ι)) : Prop where
  /-- every formal choice takes both ends of a contact -/
  obstructs : Obstructs G
  /-- no contact can be left out -/
  irredundant : Irredundant G
  /-- contacts join different contexts, -/
  across : ∀ a b, G.Adj a b → ctx a ≠ ctx b
  /-- at most one contact joins two contexts, -/
  one : ∀ a b a' b', G.Adj a b → G.Adj a' b' → ctx a = ctx a' → ctx b = ctx b' → a = a' ∧ b = b'
  /-- and none joins two shorter options -/
  noShort : ∀ i j, ¬G.Adj (short i) (short j)
  /-- arrows go up in the order of the pairs -/
  up : ∀ i j, Arrow G (long i) j → i < j
  /-- every slot has a contact -/
  covered : ∀ a, ∃ b, G.Adj a b
  /-- in every square two opposite slots may be the same ray -/
  square : ∀ a b c d, a ≠ c → b ≠ d → Perp G a b → Perp G b c → Perp G c d → Perp G d a → MayEqual G a c ∨ MayEqual G b d

/-! ### The numbers -/

/-- The labels of the interval test: the slots, a normal for every binary context, and the prescribed ray `x`. -/
inductive Label (κ ρ ι : Type) : Type
  | slot (s : Slot κ ρ ι)
  | normal (i : ι)
  | top
  deriving DecidableEq

/-- The known right angles between labels: `Perp` for slots; the normal of the binary context `i` with its two slots and with `x`. -/
def Known (G : SimpleGraph (Slot κ ρ ι)) : Label κ ρ ι → Label κ ρ ι → Prop
  | .slot a, .slot b => Perp G a b
  | .slot a, .normal i => ctx a = .inr i
  | .normal i, .slot a => ctx a = .inr i
  | .normal _, .top => True
  | .top, .normal _ => True
  | _, _ => False

/-- The table of 056ah and 056ai: `cap t` is an upper bound of `c_t`, for `2 ≤ t ≤ 7`. -/
def cap : ℕ → ℚ
  | 2 => 0.113
  | 3 => 0.201
  | 4 => 0.258
  | 5 => 0.297
  | 6 => 0.326
  | 7 => 0.347
  | _ => 1

/-- **The constraints of the interval test** on the squared cosines `q a b` between the labelled rays.  `q (slot a) top` is the *height* of `a`. -/
structure Numbers (G : SimpleGraph (Slot κ ρ ι)) (q : Label κ ρ ι → Label κ ρ ι → ℝ) : Prop where
  symm : ∀ a b, q a b = q b a
  nonneg : ∀ a b, 0 ≤ q a b
  le_one : ∀ a b, q a b ≤ 1
  known : ∀ a b, Known G a b → q a b = 0
  /-- no slot is at a right angle to `x` (the program uses only `≥ 0`) -/
  pos : ∀ s, 0 < q (.slot s) .top
  /-- a ray and two rays at a right angle -/
  pair : ∀ a b c, Known G a b → q c a + q c b ≤ 1
  /-- a ray and three rays at right angles -/
  triple : ∀ a b c d, Known G a b → Known G b c → Known G a c → q d a + q d b + q d c = 1
  /-- the path rule of 028b -/
  path : ∀ a b c d, Known G a b → Known G b c → Known G c d → q a d = (1 - q a c) * (1 - q b d)
  /-- a longer option has height at most 1/2 -/
  long : ∀ i, q (.slot (long i)) .top ≤ 1 / 2
  /-- **the height bound of section 5**: `m` and `n` arrows lead from `r` to the two ends of a contact -/
  height : ∀ r a b m n, Walk G r m a → Walk G r n b → G.Adj a b → (∀ i, a ≠ short i) → (∀ i, b ≠ short i) → 2 ≤ m + n → m + n ≤ 7 →
    q (.slot r) .top ≤ cap (m + n)

/-! ### The hypothesis -/

/-- The binary context `i` is **low**: one of its two slots has a single contact. -/
def Low (G : SimpleGraph (Slot κ ρ ι)) (i : ι) : Prop := ∃ a, ctx a = .inr i ∧ ∃ b, G.Adj a b ∧ ∀ b', G.Adj a b' → b' = b

/-- At most `d` binary contexts are low. -/
def Few (d : ℕ) (G : SimpleGraph (Slot κ ρ ι)) : Prop := ∀ s : Finset ι, (∀ i ∈ s, Low G i) → s.card ≤ d

/-- **The search finds nothing.**  Two full contexts of three slots and seven binary contexts, at most `d` of them low: no candidate has numbers that
satisfy the constraints.  It speaks only of finite graphs and of real numbers.

`SearchEmpty 1` is what the program `two_full.cpp` of the text shows (up to relabelling the candidates).  With the same program changed to allow more
low contexts, `SearchEmpty 2` and `SearchEmpty 3` come out as well.  For `d = 7` (no condition) that program leaves 39 candidates undecided, all near a position with a root of height 0. -/
def SearchEmpty (d : ℕ) : Prop :=
  ∀ G : SimpleGraph (Slot (Fin 2) (Fin 3) (Fin 7)), Candidate G → Few d G → ∀ q, ¬Numbers G q

end TwoFullTriples
