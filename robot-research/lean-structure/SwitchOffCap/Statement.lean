import StarsApart.Main
import BowTies.Space

/-!
# Switching off a whole cap: definitions (math-model 065)

Definitions only.  Theorems: `Main.lean` (READ THIS); examples and controls: `Examples.lean`; other rings: `General.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `Cutting.IsRays x`: the vectors `x v` are nonzero and on different lines; `Exchange.IsBase x t`: `t`
consists of three different rays, pairwise at a right angle; `Cutting.NoRightAngle x c`: no two members of `c` (the rays with the value 1) are at a
right angle; `Exchange.Near p v`: the lines of `p` and `v` are **less** than 45 degrees apart.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace SwitchOffCap

variable {V : Type}

/-- **Coherent rays**: they can be oriented (each vector kept or turned round) so that all mutual dot products are positive. -/
def Coherent (x : V → E) (A : Set V) : Prop :=
  ∃ ε : V → ℝ, (∀ a ∈ A, ε a = 1 ∨ ε a = -1) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 0 < ⟪ε a • x a, ε b • x b⟫_ℝ

/-- All rays of `A` lie in the open cap of 45 degrees about `p`. -/
def InCap (x : V → E) (p : E) (A : Set V) : Prop := ∀ a ∈ A, Near p (x a)

/-- **The rays of `A` can be 0 together**: a set `c` of rays (the 1s) without a right angle contains no ray of `A`, and a ray of every base of the list
`T`.  (Then exactly one of every base: `exactly_one`.)  `T` may be any set of bases; all right angles count. -/
def CanSwitchOff (x : V → E) (T : Set (Finset V)) (A : Set V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ (∀ a ∈ A, a ∉ c) ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- All bases of the family. -/
def allBases (x : V → E) : Set (Finset V) := {t | IsBase x t}

/-- The orders `n` for which some `n` rays have `r` marked rays with the property `P` that cannot be 0 together (all bases of the family required). -/
def orders (P : ∀ V : Type, (V → E) → Set V → Prop) (r : ℕ) : Set ℕ :=
  {n | ∃ (V : Type) (_ : Fintype V) (x : V → E) (A : Finset V), Fintype.card V = n ∧ A.card = r ∧ IsRays x ∧ P V x A ∧
    ¬CanSwitchOff x (allBases x) A}

/-! ### The graph of the unmarked rays (section 2) -/

/-- **The graph `H`**: two different rays outside `A` at a right angle are joined. -/
def H (x : V → E) (A : Set V) : SimpleGraph V where
  Adj a b := a ∉ A ∧ b ∉ A ∧ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [real_inner_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- `ab` is a **marked edge with the normal `p`**: `a`, `b` are unmarked, `p ∈ A`, and `a, b, p` are pairwise at a right angle. -/
def Marked (x : V → E) (A : Set V) (a b p : V) : Prop := (H x A).Adj a b ∧ p ∈ A ∧ ⟪x p, x a⟫_ℝ = 0 ∧ ⟪x p, x b⟫_ℝ = 0

/-- **The part `W` cannot be coloured** when `A` is 0: no set `c` without a joined pair meets every triangle and every marked edge inside `W`. -/
def Stuck (x : V → E) (A W : Set V) : Prop :=
  ¬∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, ¬(H x A).Adj a b) ∧
    (∀ a ∈ W, ∀ b ∈ W, ∀ d ∈ W, (H x A).Adj a b → (H x A).Adj b d → (H x A).Adj a d → a ∈ c ∨ b ∈ c ∨ d ∈ c) ∧
    ∀ a ∈ W, ∀ b ∈ W, ∀ p, Marked x A a b p → a ∈ c ∨ b ∈ c

/-- The marked rays that are normals of edges inside `W`. -/
def normals (x : V → E) (A W : Set V) : Set V := {p | ∃ a ∈ W, ∃ b ∈ W, Marked x A a b p}

/-! ### Rings (section 1) -/

/-- **A ring of `k` right angles** with its normals: `y i ⊥ y (i+1)`, indices modulo `k`, and `n i ≠ 0` is perpendicular to both. -/
structure Ring (k : ℕ) (y n : ZMod k → E) : Prop where
  ne_zero : ∀ i, y i ≠ 0
  not_parallel : ∀ i j, i ≠ j → ∀ r : ℝ, y j ≠ r • y i
  orth : ∀ i, ⟪y i, y (i + 1)⟫_ℝ = 0
  normal_ne : ∀ i, n i ≠ 0
  left : ∀ i, ⟪n i, y i⟫_ℝ = 0
  right : ∀ i, ⟪n i, y (i + 1)⟫_ℝ = 0

end SwitchOffCap
