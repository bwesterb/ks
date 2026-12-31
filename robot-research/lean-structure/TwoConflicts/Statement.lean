import TwoWinners.Statement

/-!
# Repairing two conflicts by promoting alternatives: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in `Main.lean`, controls in `Examples.lean`.
Source: `agents/mathmodel/FORTY/P14/PROOF.md` (problems 14 and 15 of math-model note 076).

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal),
`GraphUncolourable G T` (`lean-rules`); `BowTies.IsRays x`: nonzero vectors on different lines;
`Turns.Bases x T`: the members of `T` are sets of three rays that are orthogonal two by two;
`TwoWinners.Winner f t v`: `v` is in `t` and stronger than the other members of `t`;
`TwoWinners.Separate G T`: a vertex outside a member of `T` is joined to at most one vertex of it.
-/

open TriangleRules
open TwoWinners (Winner Separate)

namespace TwoConflicts

variable {V : Type}

/-- A **conflict** of the strength `f`: two disjoint members of `T` whose winners are joined. -/
def Conflict {α : Type} [LT α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α) (A B : Finset V) : Prop :=
  A ∈ T ∧ B ∈ T ∧ Disjoint A B ∧ ∃ a b, Winner f A a ∧ Winner f B b ∧ G.Adj a b

/-- `g` is the winner of some member of `T`. -/
def Wins {α : Type} [LT α] (T : Finset (Finset V)) (f : V → α) (g : V) : Prop := ∃ D ∈ T, Winner f D g

/-- An **extra pair**: joined, and in no common member of `T`. -/
def Extra (G : SimpleGraph V) (T : Finset (Finset V)) (a g : V) : Prop := G.Adj a g ∧ ∀ t ∈ T, ¬(a ∈ t ∧ g ∈ t)

/-- **Mates**: two different vertices of a common member of `T`. -/
def Mate (T : Finset (Finset V)) (a g : V) : Prop := g ≠ a ∧ ∃ t ∈ T, a ∈ t ∧ g ∈ t

/-- `a` lies in only one member of `T`, namely `X`. -/
def PrivateIn (T : Finset (Finset V)) (X : Finset V) (a : V) : Prop := a ∈ X ∧ ∀ F ∈ T, a ∈ F → F = X

/-- Test (S1): no extra neighbour of `a` is a winner. -/
def S1 {α : Type} [LT α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α) (a : V) : Prop :=
  ∀ g, Extra G T a g → ¬Wins T f g

/-- Test (S2): if `a` lies in two or more members of `T`, no mate of `a` wins a member that does not contain `a`. -/
def S2 {α : Type} [LT α] (T : Finset (Finset V)) (f : V → α) (a : V) : Prop :=
  (∃ F ∈ T, ∃ F' ∈ T, F ≠ F' ∧ a ∈ F ∧ a ∈ F') → ∀ g, Mate T a g → ¬∃ D ∈ T, a ∉ D ∧ Winner f D g

/-- The strength `g` is `f` with the vertices of `P` moved above all others: every vertex of `P` is stronger than
every vertex outside `P`, and outside `P` the order is the old one.  (The order inside `P` is free.) -/
def Promoted {α β : Type} [LT α] [LT β] (P : Set V) (f : V → α) (g : V → β) : Prop :=
  (∀ p ∈ P, ∀ v, v ∉ P → g v < g p) ∧ ∀ u v, u ∉ P → v ∉ P → (g u < g v ↔ f u < f v)

/-- No ring of four: two different vertices have at most one common neighbour.  (True for different rays in
3-space, `BowTies.no_ring_of_four`.) -/
def NoSquare (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a

/-- All conflicts of `f` are the two given ones (in either order). -/
def OnlyConflicts {α : Type} [LT α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α)
    (A₁ A₂ B₁ B₂ : Finset V) : Prop :=
  ∀ A B, Conflict G T f A B → (A = A₁ ∧ B = A₂) ∨ (A = A₂ ∧ B = A₁) ∨ (A = B₁ ∧ B = B₂) ∨ (A = B₂ ∧ B = B₁)

/-! ### Lemma A -/

/-- **Lemma A (disjointness).**  Rays `a ⟂ b`, `a` in a base `F`, `b` in a base `D`, `a` not in `D`, `b` not in
`F`: then `F` and `D` are disjoint. -/
def LemmaA : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    ∀ F ∈ T, ∀ D ∈ T, ∀ a ∈ F, ∀ b ∈ D, (orthGraph x).Adj a b → a ∉ D → b ∉ F → Disjoint F D

/-- Lemma A for graphs: members of `T` are sets of pairwise joined vertices with `Separate`. -/
def LemmaAGraph : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)), (∀ t ∈ T, G.IsClique t) → Separate G T →
    ∀ F ∈ T, ∀ D ∈ T, ∀ a ∈ F, ∀ b ∈ D, G.Adj a b → a ∉ D → b ∉ F → Disjoint F D

/-! ### The repair theorems for graphs -/

/-- **One switch.**  Any graph, any list `T`.  The strength `f` has no conflict besides `(A₁, A₂)` and
`(B₁, B₂)`; `a` lies in `A₁` or `A₂`, `b` in `B₁` or `B₂`, both pass (S1) and (S2).  If `g` is `f` with `a` and
`b` moved to the top and `g` has a conflict, then `a ≠ b` and `a`, `b` are joined. -/
def SwitchTheorem : Prop :=
  ∀ {V α β : Type} [LinearOrder α] [LinearOrder β] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α)
    (A₁ A₂ B₁ B₂ : Finset V) (a b : V), OnlyConflicts G T f A₁ A₂ B₁ B₂ →
    (a ∈ A₁ ∨ a ∈ A₂) → (b ∈ B₁ ∨ b ∈ B₂) → S1 G T f a → S2 T f a → S1 G T f b → S2 T f b →
    ∀ g : V → β, Promoted {a, b} f g → ∀ A B, Conflict G T g A B → a ≠ b ∧ G.Adj a b

/-- **Two conflicts can be repaired** (PROOF.md, Theorem 3; problem 15).  A graph without rings of four, any
list `T`; `A₁`, `A₂` disjoint, `B₁`, `B₂` disjoint, and `f` has no conflict besides `(A₁, A₂)` and `(B₁, B₂)`.
Each of the four sets contains a vertex (`a₁ ∈ A₁`, ...) that passes (S1) and (S2).  Then for one of the four
choices `a ∈ {a₁, a₂}`, `b ∈ {b₁, b₂}`, every strength obtained by moving `a` and `b` to the top has no
conflict. -/
def RepairTheorem : Prop :=
  ∀ {V α β : Type} [LinearOrder α] [LinearOrder β] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α)
    (A₁ A₂ B₁ B₂ : Finset V) (a₁ a₂ b₁ b₂ : V), NoSquare G → Disjoint A₁ A₂ → Disjoint B₁ B₂ →
    OnlyConflicts G T f A₁ A₂ B₁ B₂ → a₁ ∈ A₁ → a₂ ∈ A₂ → b₁ ∈ B₁ → b₂ ∈ B₂ →
    (∀ p ∈ ({a₁, a₂, b₁, b₂} : Set V), S1 G T f p ∧ S2 T f p) →
    ∃ a ∈ ({a₁, a₂} : Set V), ∃ b ∈ ({b₁, b₂} : Set V),
      ∀ g : V → β, Promoted {a, b} f g → ∀ A B, ¬Conflict G T g A B

/-- **Private alternatives** (PROOF.md, Theorem 3 with private rays; problem 14).  As `RepairTheorem`, but each
of the four vertices lies in no other member of `T` and passes (S1); (S2) is not asked. -/
def PrivateRepairTheorem : Prop :=
  ∀ {V α β : Type} [LinearOrder α] [LinearOrder β] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α)
    (A₁ A₂ B₁ B₂ : Finset V) (a₁ a₂ b₁ b₂ : V), NoSquare G → Disjoint A₁ A₂ → Disjoint B₁ B₂ →
    OnlyConflicts G T f A₁ A₂ B₁ B₂ →
    PrivateIn T A₁ a₁ → PrivateIn T A₂ a₂ → PrivateIn T B₁ b₁ → PrivateIn T B₂ b₂ →
    (∀ p ∈ ({a₁, a₂, b₁, b₂} : Set V), S1 G T f p) →
    ∃ a ∈ ({a₁, a₂} : Set V), ∃ b ∈ ({b₁, b₂} : Set V),
      ∀ g : V → β, Promoted {a, b} f g → ∀ A B, ¬Conflict G T g A B

/-! ### In space -/

/-- **Problem 15 for rays.**  Finitely many different rays, a list `T` of bases, a strength without ties.
Exactly two conflicts `(A₁, A₂)`, `(B₁, B₂)`, and in each of the four bases a ray that passes (S1) and (S2):
then the rays have a colouring. -/
def SpaceTheorem : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)) (f : V → ℕ) (A₁ A₂ B₁ B₂ : Finset V)
    (a₁ a₂ b₁ b₂ : V), BowTies.IsRays x → Turns.Bases x T → Function.Injective f →
    Conflict (orthGraph x) T f A₁ A₂ → Conflict (orthGraph x) T f B₁ B₂ →
    OnlyConflicts (orthGraph x) T f A₁ A₂ B₁ B₂ → a₁ ∈ A₁ → a₂ ∈ A₂ → b₁ ∈ B₁ → b₂ ∈ B₂ →
    (∀ p ∈ ({a₁, a₂, b₁, b₂} : Set V), S1 (orthGraph x) T f p ∧ S2 T f p) →
    ¬GraphUncolourable (orthGraph x) T

/-- **Problem 14 for rays.**  As `SpaceTheorem` with four private rays that pass (S1). -/
def PrivateSpaceTheorem : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)) (f : V → ℕ) (A₁ A₂ B₁ B₂ : Finset V)
    (a₁ a₂ b₁ b₂ : V), BowTies.IsRays x → Turns.Bases x T → Function.Injective f →
    Conflict (orthGraph x) T f A₁ A₂ → Conflict (orthGraph x) T f B₁ B₂ →
    OnlyConflicts (orthGraph x) T f A₁ A₂ B₁ B₂ →
    PrivateIn T A₁ a₁ → PrivateIn T A₂ a₂ → PrivateIn T B₁ b₁ → PrivateIn T B₂ b₂ →
    (∀ p ∈ ({a₁, a₂, b₁, b₂} : Set V), S1 (orthGraph x) T f p) →
    ¬GraphUncolourable (orthGraph x) T

end TwoConflicts
