import BowTies.Statement
import Mathlib.Data.Set.Card

/-!
# Eight outsiders require at most two omissions: definitions and statements (math-model 049zf)

Definitions and statements only.  Proofs: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

`G` is a graph on any set `V` (it may be infinite), `Q` a set of vertices.  The vertices outside `Q` are the outsiders; `Qᶜ.encard` is their
number (infinite if there are infinitely many).  A colouring is given by the set `c` of the selected vertices.
-/

open scoped InnerProductSpace
open TriangleRules

namespace EightOutsiders

variable {V : Type}

/-- `G` contains no four-cycle, even with chords. -/
def NoFourCycle (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- `c` is a **colouring** of the part of `G` on the vertices of `W`: at most one selection on each edge, exactly one on each triangle. -/
structure IsColouring (G : SimpleGraph V) (W c : Set V) : Prop where
  subset : c ⊆ W
  edge : ∀ v ∈ W, ∀ w ∈ W, G.Adj v w → ¬(v ∈ c ∧ w ∈ c)
  triangle : ∀ u ∈ W, ∀ v ∈ W, ∀ w ∈ W, G.Adj u v → G.Adj u w → G.Adj v w → ∃! z, (z = u ∨ z = v ∨ z = w) ∧ z ∈ c

/-- Every vertex outside `Q` has at most one neighbour in `Q`. -/
def OneNeighbour (G : SimpleGraph V) (Q : Set V) : Prop := ∀ v ∉ Q, ∀ a ∈ Q, ∀ b ∈ Q, G.Adj v a → G.Adj v b → a = b

/-- **Every** colouring of `Q` that avoids `S` extends to a colouring of `G`. -/
def AllExtend (G : SimpleGraph V) (Q S : Set V) : Prop :=
  ∀ c, IsColouring G Q c → Disjoint c S → ∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c

/-- The omission of at most `s` vertices of `Q` suffices for the extension of all colourings of `Q`. -/
def Suffice (G : SimpleGraph V) (Q : Set V) (s : ℕ) : Prop := ∃ S ⊆ Q, S.encard ≤ s ∧ AllExtend G Q S

/-- Any at most `s` vertices of `Q` can be omitted together by some colouring of `Q`. -/
def CanOmit (G : SimpleGraph V) (Q : Set V) (s : ℕ) : Prop := ∀ S ⊆ Q, S.encard ≤ s → ∃ c, IsColouring G Q c ∧ Disjoint c S

/-- `G` has no colouring. -/
def Uncolourable (G : SimpleGraph V) : Prop := ∀ c, ¬IsColouring G Set.univ c

/-- **The theorem**: with at most eight outsiders two omissions suffice, with at most five one, with at most two none. -/
def Theorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V), NoFourCycle G → OneNeighbour G Q →
    (Qᶜ.encard ≤ 8 → Suffice G Q 2) ∧ (Qᶜ.encard ≤ 5 → Suffice G Q 1) ∧ (Qᶜ.encard ≤ 2 → Suffice G Q 0)

/-- **The consequence**: if `G` has no colouring and every at most two vertices of `Q` can be omitted together, there are at least nine
outsiders; at least six if every single vertex can be omitted, at least three if `Q` has a colouring. -/
def Consequence : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V), NoFourCycle G → OneNeighbour G Q → Uncolourable G →
    (CanOmit G Q 2 → 9 ≤ Qᶜ.encard) ∧ (CanOmit G Q 1 → 6 ≤ Qᶜ.encard) ∧ (CanOmit G Q 0 → 3 ≤ Qᶜ.encard)

/-- The set of rays `Q` is **closed**: a ray of the system at right angles to two different rays of `Q` is in `Q`. -/
def ClosedPerp (x : V → E) (Q : Set V) : Prop := ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ v, ⟪x v, x a⟫_ℝ = 0 → ⟪x v, x b⟫_ℝ = 0 → v ∈ Q

/-- **The form for rays**: different rays in space, joined if at a right angle, and a closed set `Q` of them. -/
def ForRays : Prop :=
  ∀ (V : Type) (x : V → E) (Q : Set V), BowTies.IsRays x → ClosedPerp x Q →
    ((Qᶜ.encard ≤ 8 → Suffice (orthGraph x) Q 2) ∧ (Qᶜ.encard ≤ 5 → Suffice (orthGraph x) Q 1) ∧
      (Qᶜ.encard ≤ 2 → Suffice (orthGraph x) Q 0)) ∧
    (IsKS x → (CanOmit (orthGraph x) Q 2 → 9 ≤ Qᶜ.encard) ∧ (CanOmit (orthGraph x) Q 1 → 6 ≤ Qᶜ.encard) ∧
      (CanOmit (orthGraph x) Q 0 → 3 ≤ Qᶜ.encard))

/-- **Nine, six and three are sharp**: for `k = 1, 2, 3` there are different rays in space and a closed set `Q` of them without right angles
inside `Q`, with exactly `3 k` outsiders, such that the omission of fewer than `k` rays never suffices. -/
def Sharp : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∃ (V : Type) (x : V → E) (Q : Set V), BowTies.IsRays x ∧ ClosedPerp x Q ∧
    (∀ v ∈ Q, ∀ w ∈ Q, ¬(orthGraph x).Adj v w) ∧ Qᶜ.encard = (3 * k : ℕ) ∧ ∀ S ⊆ Q, S.encard < k → ¬AllExtend (orthGraph x) Q S

end EightOutsiders
