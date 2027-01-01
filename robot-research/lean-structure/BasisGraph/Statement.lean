import Mathlib

/-! # What the graph of bases determines (math-model 108, sections 1 and 2): definitions

`t b` is the set of the three rays of the base `b`. -/

open Finset

namespace BasisGraph

variable {B R : Type*} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]

/-- Rays that share a base. -/
def G (t : B → Finset R) : SimpleGraph R where
  Adj p q := p ≠ q ∧ ∃ b, p ∈ t b ∧ q ∈ t b
  symm := ⟨fun _ _ ⟨h, b, h1, h2⟩ => ⟨h.symm, b, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The graph of bases**: bases that share a ray. -/
def H (t : B → Finset R) : SimpleGraph B where
  Adj b c := b ≠ c ∧ ∃ r, r ∈ t b ∧ r ∈ t c
  symm := ⟨fun _ _ ⟨h, r, h1, h2⟩ => ⟨h.symm, r, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **A structure** of the text: triples, all rays covered, no two triples with two common rays, no four-cycle in `G` (chords allowed). -/
structure Str (t : B → Finset R) : Prop where
  three : ∀ b, #(t b) = 3
  cover : ∀ r, ∃ b, r ∈ t b
  once : ∀ b c, b ≠ c → ∀ p q, p ∈ t b → p ∈ t c → q ∈ t b → q ∈ t c → p = q
  square : ∀ p q r s, (G t).Adj p q → (G t).Adj q r → (G t).Adj r s → (G t).Adj s p → p = r ∨ q = s

/-- The bases that contain `r`. -/
def star (t : B → Finset R) (r : R) : Finset B := {b | r ∈ t b}

/-- The maximal cliques of a graph with at least two vertices. -/
def Big (K : SimpleGraph B) (C : Finset B) : Prop := 2 ≤ #C ∧ Maximal (fun D : Finset B => K.IsClique (D : Set B)) C

/-- The private rays of a base. -/
def priv (t : B → Finset R) (b : B) : Finset R := {r ∈ t b | star t r = {b}}

/-- A colouring of the bases alone: exactly one chosen ray in each. -/
def Choice (t : B → Finset R) (S : Finset R) : Prop := ∀ b, #(S ∩ t b) = 1

/-! ### Part of the bases -/

/-- The rays of the bases in `T`. -/
def cov (t : B → Finset R) (T : Finset B) : Finset R := T.biUnion t

/-- The base `b` has at least two rays in no other base of `T`. -/
def Loose (t : B → Finset R) (T : Finset B) (b : B) : Prop := b ∈ T ∧ 2 ≤ #{r ∈ t b | r ∉ cov t (T.erase b)}

/-- Deleting loose bases one after the other leads from `T` to `T'`. -/
inductive Peel (t : B → Finset R) : Finset B → Finset B → Prop
  | refl (T) : Peel t T T
  | step {T T' : Finset B} (b : B) : Loose t T b → Peel t (T.erase b) T' → Peel t T T'

/-- A labelling with three labels in which the rays of each base of `T` differ. -/
def Labelled (t : B → Finset R) (T : Finset B) (f : R → Fin 3) : Prop := ∀ b ∈ T, Set.InjOn f (t b : Set R)

/-- **A faithful rational placement** of the bases in `T`: nonzero vectors of `ℚ³`, pairwise not proportional, at right angles exactly when they share a base of `T`. -/
structure Placed (t : B → Finset R) (T : Finset B) (x : R → Fin 3 → ℚ) : Prop where
  ne : ∀ r ∈ cov t T, x r ≠ 0
  distinct : ∀ r ∈ cov t T, ∀ s ∈ cov t T, r ≠ s → crossProduct (x r) (x s) ≠ 0
  right : ∀ r ∈ cov t T, ∀ s ∈ cov t T, r ≠ s → (x r ⬝ᵥ x s = 0 ↔ ∃ b ∈ T, r ∈ t b ∧ s ∈ t b)

/-- The bipartite graph of bases and shared rays. -/
def Inc (t : B → Finset R) : SimpleGraph (B ⊕ {r : R // 2 ≤ #(star t r)}) where
  Adj
    | .inl b, .inr r => r.1 ∈ t b
    | .inr r, .inl b => r.1 ∈ t b
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- The 3-core: the union of all sets of vertices in which every vertex has at least three neighbours. -/
def core {V : Type*} (K : SimpleGraph V) : Set V := {v | ∃ W : Set V, v ∈ W ∧ ∀ w ∈ W, ∃ s : Finset V, #s = 3 ∧ ∀ z ∈ s, z ∈ W ∧ K.Adj w z}

end BasisGraph
