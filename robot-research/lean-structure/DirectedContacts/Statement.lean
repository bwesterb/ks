import ActivePairs.Main
import CommonMate.Contacts

/-!
# Which contacts are needed at each occurrence: definitions (math-model 056ac)

Definitions only.  Theorems: `Main.lean` (sections 1 and 3), `Pairs.lean` (section 2); general forms: `General.lean`; controls:
`Examples.lean`.

From other libraries:
* `Cutting.IsRays x`: `x : V → E` gives nonzero vectors on different lines of ℝ³; `V` may be infinite;
* `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at right angles;
* `Cutting.Forces x F v`: every set of rays that contains `v` and has no right angle misses some base of the list `F` completely
  ("`v` is impossible at one").  All right angles count, only the listed bases must have a 1;
* `ActivePairs.rays F`: the rays in the bases of `F`; `ActivePairs.pairs x v F`: the bases of `F` with a ray at a right angle to `v`
  (the **pair contexts**); `ActivePairs.deg x v F u`: the contact degree of 056aa.

`v` is the prescribed ray (`p` in the text) and a ray is *active* if it is not at a right angle to `v`.  `F` is always a list of bases
that miss `v`: a base through `v` has its 1 in `v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules Exchange Cutting

namespace DirectedContacts

variable {V : Type}

/-- `y` is a **directed contact** of the occurrence `u ∈ B`: active, at a right angle to `u`, and in some base of the list that has no
ray in common with `B`. -/
def Directed (x : V → E) (v : V) (F : Finset (Finset V)) (B : Finset V) (u y : V) : Prop :=
  ⟪x v, x y⟫_ℝ ≠ 0 ∧ ⟪x u, x y⟫_ℝ = 0 ∧ ∃ C ∈ F, Disjoint B C ∧ y ∈ C

/-- **`d(B,u)`**: the number of different directed contacts of `u ∈ B`. -/
noncomputable def dirDeg (x : V → E) (v : V) (F : Finset (Finset V)) (B : Finset V) (u : V) : ℕ :=
  ((ActivePairs.rays F).filter (Directed x v F B u)).card

/-- `B` **can be discarded** from `F`: it has an active ray `u` with `d(B,u) = 0`. -/
def Loose (x : V → E) (v : V) (F : Finset (Finset V)) (B : Finset V) : Prop :=
  B ∈ F ∧ ∃ u ∈ B, ⟪x v, x u⟫_ℝ ≠ 0 ∧ dirDeg x v F B u = 0

/-- One discard. -/
def Step (x : V → E) (v : V) (F F' : Finset (Finset V)) : Prop := ∃ B, Loose x v F B ∧ F' = F.erase B

/-- `F'` comes from `F` by discarding bases one after the other; the counts are taken again after each discard. -/
def Reduces (x : V → E) (v : V) : Finset (Finset V) → Finset (Finset V) → Prop := Relation.ReflTransGen (Step x v)

/-- **Low pairs, with the directed degree**: pair contexts with an active ray of directed contact degree one. -/
noncomputable def dirLow (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  (ActivePairs.pairs x v F).filter fun t => ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ dirDeg x v F t a = 1

/-- The bases of a finite family that miss `p`. -/
noncomputable def missing [Fintype V] (x : V → E) (p : V) : Finset (Finset V) :=
  (TwoThreefold.bases (orthGraph x)).filter fun t => p ∉ t

end DirectedContacts
