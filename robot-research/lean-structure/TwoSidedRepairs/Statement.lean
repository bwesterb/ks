import ActivePairs.Main

/-!
# Blockers on both sides: definitions (math-model 056ae, and 056al section 3)

Definitions only.  Theorems: `Main.lean` (056ae), `Slots.lean` (056al sections 3 and 4); general inequality: `Repair.lean`; controls:
`Examples.lean`.

From other libraries:
* `Cutting.IsRays x`: `x : V → E` gives nonzero vectors on different lines of ℝ³; `V` may be infinite;
* `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at right angles;
* `NineRequired.Contact x v A B a b`: the bases `A`, `B` have no common ray, `a ∈ A`, `b ∈ B`, `a ⟂ b`, and `a`, `b` are active;
* `ActivePairs.pairs x v F`: the bases of `F` with a ray at a right angle to `v` (the **pair contexts**); the others leave full contexts;
* `ActivePairs.contacts x v F`: all contacts of the list `F`, as unordered pairs of rays, each once.

`v` is the prescribed ray (`x` in the text); a ray is *active* if it is not at a right angle to `v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoSidedRepairs

variable {V : Type}

/-! ### Sides -/

/-- `y` lies **on the side** `up` of the plane at a right angle to `h`, after `y` is turned towards `v`: the sign of `⟪h, y⟫` for that
representative.  Another representative of `h` exchanges the two sides. -/
def Side (x : V → E) (v h : V) (up : Bool) (y : V) : Prop :=
  if up then 0 < ⟪x h, x y⟫_ℝ * ⟪x v, x y⟫_ℝ else ⟪x h, x y⟫_ℝ * ⟪x v, x y⟫_ℝ < 0

/-- `Bl t u y` is read "`y` blocks `u` at `t`".  **The ray `u` has no blocker on the side `up`** of the pair context `t`; the plane is that of
`v` and the two active rays of `t`, so `h` is the third ray of `t`. -/
def Lacks (x : V → E) (v : V) (Bl : Finset V → V → V → Prop) (t : Finset V) (u : V) (up : Bool) : Prop :=
  ∃ h ∈ t, ⟪x v, x h⟫_ℝ = 0 ∧ ∀ y, Bl t u y → ¬Side x v h up y

/-- **The exceptional pair contexts**: an active ray of `t` lacks blockers on at least one side. -/
noncomputable def exceptional (x : V → E) (v : V) (F : Finset (Finset V)) (Bl : Finset V → V → V → Prop) : Finset (Finset V) :=
  (ActivePairs.pairs x v F).filter fun t => ∃ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 ∧ ∃ up, Lacks x v Bl t u up

/-- `t` lacks blockers **on both sides**: one active ray on one side and one (another or the same) on the other side. -/
def Opposite (x : V → E) (v : V) (Bl : Finset V → V → V → Prop) (t : Finset V) : Prop :=
  (∃ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 ∧ Lacks x v Bl t u true) ∧ ∃ w ∈ t, ⟪x v, x w⟫_ℝ ≠ 0 ∧ Lacks x v Bl t w false

/-! ### 056ae: retained right angles -/

/-- `R`: some of the right angles, the **retained constraints**. -/
structure Retained (x : V → E) (R : V → V → Prop) : Prop where
  symm : ∀ a b, R a b → R b a
  orth : ∀ a b, R a b → ⟪x a, x b⟫_ℝ = 0

/-- **`F` forbids `v` at one**, with the constraints `R` only: every set of rays that contains `v` and no two different members in the
relation `R` misses some base of `F` completely. -/
def Forbids (R : V → V → Prop) (F : Finset (Finset V)) (v : V) : Prop :=
  ∀ c : Set V, v ∈ c → (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ¬R a b) → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

/-- `y` is a **blocker** of `u ∈ t`: active, at a right angle to `u` by a retained constraint, and in a listed base disjoint from `t`. -/
def Blocker (x : V → E) (v : V) (R : V → V → Prop) (F : Finset (Finset V)) (t : Finset V) (u y : V) : Prop :=
  ⟪x v, x y⟫_ℝ ≠ 0 ∧ R u y ∧ ∃ B ∈ F, Disjoint t B ∧ y ∈ B

/-- **The contacts that are retained**, as unordered pairs of rays, each once.  The number `m` of 056ae is `(kept x v R F).card`. -/
noncomputable def kept (x : V → E) (v : V) (R : V → V → Prop) (F : Finset (Finset V)) : Finset (Sym2 V) :=
  (ActivePairs.contacts x v F).filter fun s => ∃ a b, s = s(a, b) ∧ R a b

/-! ### 056al: slots -/

/-- **All contacts between slots**; the slot `(A, a)` is the occurrence of the ray `a` in the base `A`. -/
noncomputable def slotContacts (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Sym2 (Finset V × V)) :=
  (F ×ˢ ActivePairs.rays F).sym2.filter fun s => ∃ A B a b, s = s((A, a), (B, b)) ∧ NineRequired.Contact x v A B a b

/-- **The slot problem is impossible** with the set `K` of retained contacts: every choice of an active ray in each base uses both slots of
some member of `K`.  Choices for different occurrences of a ray are independent. -/
def SlotsForbid (x : V → E) (v : V) (F : Finset (Finset V)) (K : Finset (Sym2 (Finset V × V))) : Prop :=
  ∀ f : Finset V → V, (∀ t ∈ F, f t ∈ t ∧ ⟪x v, x (f t)⟫_ℝ ≠ 0) → ∃ A ∈ F, ∃ B ∈ F, s((A, f A), (B, f B)) ∈ K

/-- `y` blocks the slot `(t, u)`: some occurrence of `y` has a retained contact with it. -/
def SlotBlocker (K : Finset (Sym2 (Finset V × V))) (t : Finset V) (u y : V) : Prop := ∃ B, s((t, u), (B, y)) ∈ K

/-- The table of 056ae, section 1; `f = 2` also holds for one pair context that lacks blockers on both sides. -/
def table : ℕ → ℕ → ℕ
  | 1, 1 => 20 | 1, 2 => 32
  | 2, 1 => 19 | 2, 2 => 30
  | 3, 1 => 17 | 3, 2 => 29 | 3, 3 => 40
  | 4, 1 => 15 | 4, 2 => 27 | 4, 3 => 39
  | 5, 1 => 13 | 5, 2 => 25 | 5, 3 => 37
  | 6, 1 => 11 | 6, 2 => 23 | 6, 3 => 35
  | 7, 1 => 10 | 7, 2 => 21 | 7, 3 => 33
  | 8, 1 => 8 | 8, 2 => 20 | 8, 3 => 31
  | 9, 1 => 6 | 9, 2 => 18 | 9, 3 => 30
  | _, _ => 0

end TwoSidedRepairs
