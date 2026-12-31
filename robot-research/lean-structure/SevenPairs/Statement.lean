import LinearRelations.Statement

/-!
# Recovering the other rays from a set that meets every base: definitions (math-model 059)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x` (all right angles; its triangles are the bases).  From `OneCut`:
`RayCritical x` (no colouring, but one as soon as any one ray is deleted).  From `BowTies`: `IsRays y` (nonzero vectors on
different lines), `Orth y a b` (a right angle), `IsColouring y Set.univ c` (`c` is the set of the 1s: no two at a right angle, one in
every base).  From `LinearRelations` (049h): `MeetsBases x S`, `OneInside x S`, `component x S v`, `ForcedZeroRule` (051e).
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace SevenPairs

/-! ### Taking common perpendiculars -/

/-- **The process.**  Start with the rays of `Y`; a ray at a right angle to two different rays that are there is added. -/
inductive Recovered {V : Type} (x : V → E) (Y : Set V) : V → Prop
  | start (v : V) (h : v ∈ Y) : Recovered x Y v
  | perp (v a b : V) (ha : Recovered x Y a) (hb : Recovered x Y b) (hab : a ≠ b) (h₁ : (orthGraph x).Adj v a)
      (h₂ : (orthGraph x).Adj v b) : Recovered x Y v

/-- All rays that the process reaches from `Y`. -/
def reached {V : Type} (x : V → E) (Y : Set V) : Set V := {v | Recovered x Y v}

/-- `L` lists rays outside `Y`, each once, and each is at a right angle to two different rays of `Y` or earlier in the list.
(Written with the newest ray first.) -/
inductive Order {V : Type} (x : V → E) (Y : Set V) : List V → Prop
  | nil : Order x Y []
  | cons (v a b : V) (L : List V) (hL : Order x Y L) (hv : v ∉ Y) (hn : v ∉ L) (ha : a ∈ Y ∨ a ∈ L) (hb : b ∈ Y ∨ b ∈ L) (hab : a ≠ b)
      (h₁ : (orthGraph x).Adj v a) (h₂ : (orthGraph x).Adj v b) : Order x Y (v :: L)

/-! ### The fifteen patterns of section 2 -/

/-- A pattern on `n` terminals.  Bit `j` of `A[i]`: *allowed*, the terminals `i` and `j` may both be 1; bit `j` of `C[i]`: *in contact*, `i` and `j`
are not at a right angle. -/
structure Pattern where
  n : ℕ
  A : List ℕ
  C : List ℕ

def Pattern.allowed (P : Pattern) (i j : ℕ) : Prop := (P.A.getD i 0).testBit j = true
def Pattern.contact (P : Pattern) (i j : ℕ) : Prop := (P.C.getD i 0).testBit j = true

/-- The fifteen patterns: one with five terminals, three with six, eleven with seven. -/
def patterns : List Pattern :=
  [⟨5, [0, 0, 0, 0, 0], [28, 28, 27, 23, 15]⟩,
   ⟨6, [0, 0, 0, 48, 40, 24], [30, 45, 51, 35, 37, 30]⟩,
   ⟨6, [0, 0, 0, 0, 32, 16], [14, 57, 57, 55, 46, 30]⟩,
   ⟨6, [0, 0, 0, 0, 32, 16], [14, 61, 59, 55, 14, 14]⟩,
   ⟨7, [6, 9, 17, 34, 68, 72, 48], [30, 45, 83, 99, 101, 90, 60]⟩,
   ⟨7, [2, 1, 16, 32, 68, 72, 48], [30, 45, 83, 99, 101, 90, 60]⟩,
   ⟨7, [0, 0, 16, 32, 68, 72, 48], [60, 60, 83, 99, 71, 75, 60]⟩,
   ⟨7, [2, 1, 8, 4, 64, 64, 48], [30, 85, 43, 101, 99, 92, 58]⟩,
   ⟨7, [0, 0, 8, 4, 64, 64, 48], [92, 108, 27, 39, 101, 90, 51]⟩,
   ⟨7, [0, 0, 40, 68, 96, 84, 56], [62, 93, 99, 99, 99, 29, 30]⟩,
   ⟨7, [0, 0, 0, 16, 8, 64, 32], [30, 105, 113, 51, 77, 78, 54]⟩,
   ⟨7, [0, 0, 0, 16, 8, 64, 32], [120, 120, 120, 23, 15, 71, 39]⟩,
   ⟨7, [0, 0, 8, 4, 96, 80, 48], [124, 124, 27, 39, 71, 75, 51]⟩,
   ⟨7, [0, 0, 0, 16, 8, 64, 32], [46, 121, 121, 23, 78, 71, 54]⟩,
   ⟨7, [0, 0, 0, 0, 0, 64, 32], [30, 105, 113, 115, 109, 30, 30]⟩]

/-- The rays `y` contain **terminals with the pattern `P`**: `n` different rays, those in contact not at a right angle, and those
not allowed never both 1. -/
def Placed {Y : Type} (y : Y → E) (P : Pattern) : Prop :=
  ∃ τ : Fin P.n → Y, Function.Injective τ ∧ (∀ i j : Fin P.n, i ≠ j → P.contact i j → ¬Orth y (τ i) (τ j)) ∧
    ∀ i j : Fin P.n, i ≠ j → (∃ c, IsColouring y Set.univ c ∧ τ i ∈ c ∧ τ j ∈ c) → P.allowed i j

open Classical in
/-- The number of bases of the rays `y`. -/
noncomputable def baseCount {Y : Type} [Fintype Y] (y : Y → E) : ℕ := ((orthGraph y).cliqueFinset 3).card

/-- **Section 3 of the text**, the second and larger computer search (551,519 graphs, 84 left, all impossible by signs).  At most sixteen rays
with at least four bases, each of which is 1 in some colouring, never contain terminals with one of the fifteen
patterns.  Here it is only ever a hypothesis. -/
def NoPlacement : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E), IsRays y → Fintype.card Y ≤ 16 → 4 ≤ baseCount y →
    (∀ v, ∃ c, IsColouring y Set.univ c ∧ v ∈ c) → ∀ P ∈ patterns, ¬Placed y P

end SevenPairs
