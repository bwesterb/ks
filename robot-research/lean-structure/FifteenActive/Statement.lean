import Smallest.System

/-!
# Fifteen active rays: definitions (math-model 028 and 028b)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (a Kochen-Specker system), `orthGraph x`
(all right angles).

A *state* is a nonzero vector `p`.  A *context* is a set of pairwise orthogonal rays whose span
contains `p`.  A *GHZ proof* is a family of contexts such that no set of rays without a right angle
meets all of them (Bu, Wu and Xu, arXiv 2612.27917, Definition 2, in real dimension three).
-/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

/-- The rays `y` with the contexts `C` are a GHZ proof for the state `p`.  *All* right angles
between the rays restrict a choice `c`, also those in no context. -/
structure IsGHZ {W : Type} (y : W → E) (p : E) (C : Set (Finset W)) : Prop where
  state : p ≠ 0
  ne_zero : ∀ w, y w ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v
  orth : ∀ t ∈ C, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪y a, y b⟫_ℝ = 0
  spans : ∀ t ∈ C, p ∈ Submodule.span ℝ (y '' (t : Set W))
  no_choice : ∀ c : Set W, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) → ∃ t ∈ C, ∀ a ∈ t, a ∉ c

/-- The ray `w` is *active* for `p`: not at a right angle to `p` and not on the line of `p`. -/
def Active {W : Type} (y : W → E) (p : E) (w : W) : Prop :=
  ⟪y w, p⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, y w ≠ r • p

/-! ### The graph with fifteen active rays

Labels as in `experiments/minimal/set20.json`; 8, 10, 15, 18 are the rays at a right angle to the
state, 19 is the state. -/

/-- The labels of the fifteen active rays. -/
def actives : Finset ℕ := {0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 16, 17}

/-- The seven contexts of three rays. -/
def triples : Finset (Finset ℕ) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 5, 6}, {2, 11, 12}, {4, 13, 14}, {7, 9, 11}, {12, 16, 17}}

/-- The four contexts of two rays. -/
def pairs : Finset (Finset ℕ) := {{3, 7}, {5, 9}, {6, 13}, {14, 16}}

/-- The vectors `z i`, `i ∈ actives`, with the state `p` are a placement of the graph: different
rays, the right angles in the eleven contexts and between 3 and 17, and `p` in the plane of each of
the four pairs.  Nothing is said about other right angles.  Values of `z` at other labels do not
matter. -/
structure Placement (z : ℕ → E) (p : E) : Prop where
  state : p ≠ 0
  ne_zero : ∀ i ∈ actives, z i ≠ 0
  not_parallel : ∀ i ∈ actives, ∀ j ∈ actives, i ≠ j → ∀ r : ℝ, z j ≠ r • z i
  triple : ∀ t ∈ triples, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0
  pair : ∀ t ∈ pairs, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ⟪z i, z j⟫_ℝ = 0
  spans : ∀ t ∈ pairs, p ∈ Submodule.span ℝ (z '' (t : Set ℕ))
  extra : ⟪z 3, z 17⟫_ℝ = 0

/-! ### The result of the enumeration, only ever a hypothesis -/

/-- "Every GHZ proof whose rays are all active has at least `N` rays." -/
def AtLeast (N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)),
    IsGHZ y p C → (∀ w, Active y p w) → N ≤ Fintype.card W

/-- "A GHZ proof with exactly fifteen rays, all active, is a placement of the graph above." -/
def OnlyOne : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)),
    IsGHZ y p C → (∀ w, Active y p w) → Fintype.card W = 15 →
    ∃ l : ℕ → W, Set.BijOn l actives Set.univ ∧ Placement (fun i => y (l i)) p

/-- The result of the enumeration of 028 and 028b (a computer search outside Lean): at least fifteen
active rays, and with fifteen only one graph. -/
def Enumeration : Prop := AtLeast 15 ∧ OnlyOne

/-! ### Exact coordinates -/

/-- `a + b t + c t² + d t³` with whole `a, b, c, d` and `t⁴ = 1 - 2 t²`. -/
structure Z4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

/-- The number `t = √(√2 - 1)`. -/
noncomputable def root : ℝ := Real.sqrt (Real.sqrt 2 - 1)

/-- The value of an element of `Z4`. -/
noncomputable def Z4.val (x : Z4) : ℝ := x.a + x.b * root + x.c * root ^ 2 + x.d * root ^ 3

/-- The coordinates of the twenty rays: 0 to 18 and the state 19. -/
def exZ : ℕ → Fin 3 → Z4
  | 0 => ![⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | 1 => ![⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | 2 => ![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 3 => ![⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
  | 4 => ![⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 5 => ![⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 6 => ![⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨-1, 0, -1, 0⟩]
  | 7 => ![⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 8 => ![⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩]
  | 9 => ![⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 1⟩]
  | 10 => ![⟨1, 0, 0, 0⟩, ⟨0, 3, 0, 0⟩, ⟨-1, 0, -1, 0⟩]
  | 11 => ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | 12 => ![⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]
  | 13 => ![⟨0, 1, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
  | 14 => ![⟨1, 0, 1, 0⟩, ⟨0, -1, 0, -1⟩, ⟨-1, 0, 1, 0⟩]
  | 15 => ![⟨1, 0, 1, 0⟩, ⟨0, -3, 0, 0⟩, ⟨1, 0, 0, 0⟩]
  | 16 => ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩]
  | 17 => ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, -1, 0, 0⟩]
  | 18 => ![⟨0, -1, 0, -1⟩, ⟨-3, 0, 1, 0⟩, ⟨0, 2, 0, 2⟩]
  | 19 => ![⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 2, 0, 1⟩]
  | _ => ![⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩]

/-- The example: the twenty rays in Euclidean space. -/
noncomputable def ex (i : ℕ) : E := !₂[(exZ i 0).val, (exZ i 1).val, (exZ i 2).val]

/-- `z`, `p` is the example after an orthogonal transformation and a rescaling of each vector. -/
def IsExample (z : ℕ → E) (p : E) : Prop :=
  ∃ L : E ≃ₗᵢ[ℝ] E, (∀ i ∈ actives, ∃ r : ℝ, r ≠ 0 ∧ z i = r • L (ex i)) ∧
    ∃ r : ℝ, r ≠ 0 ∧ p = r • L (ex 19)

end FifteenActive
