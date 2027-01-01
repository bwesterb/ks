import LooseFull.Statement
import NineOff.Statement

/-! # Moving the missed base along a path (math-model 097g): statements

From other libraries: `IsKS x`: nonzero vectors on different lines without a colouring; `RayCritical x`: `IsKS x`, and without any single ray there is a colouring; `orthGraph x`: the graph
of ALL right angles; `bases G`: ALL its triangles; `mul G v`: the number of bases through `v`; `bg G`: the graph of the bases, joined if they share a ray; `Full G t`: every ray of `t` is
in two bases. -/

open scoped Classical
open Finset TriangleRules
open TwoThreefold (bases mul)
open OneCut (RayCritical)
open LooseFull (Bas bg Full)

namespace SlidingBasis

variable {V : Type} [Fintype V]

/-- The families of the text: at most thirty rays without a colouring, exactly thirteen bases, every ray in one or two of them. -/
structure Family (x : V → E) : Prop where
  ks : IsKS x
  order : Fintype.card V ≤ 30
  thirteen : (bases (orthGraph x)).card = 13
  once_or_twice : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2

/-- **Six independent rays that meet all bases except `F`.** -/
structure Choice (G : SimpleGraph V) (S : Finset V) (F : Finset V) : Prop where
  six : S.card = 6
  base : F ∈ bases G
  indep : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w
  meets : ∀ t ∈ bases G, t ≠ F → ∃ v ∈ S, v ∈ t
  misses : ∀ v ∈ S, v ∉ F

/-- The members of `S` that are interior to `F`: at a right angle to no ray of `F`. -/
noncomputable def interior (G : SimpleGraph V) (S F : Finset V) : Finset V := {s ∈ S | ∀ a ∈ F, ¬G.Adj a s}

/-- **A move**: a ray `a` of the missed base `F` enters; its other base is `B`; the member `y` of `S` in `B` leaves; the other base `D` of `y` is missed afterwards. -/
structure Move (G : SimpleGraph V) (S F S' D : Finset V) (a y : V) (B : Finset V) : Prop where
  aF : a ∈ F
  aB : a ∈ B
  yB : y ∈ B
  yD : y ∈ D
  B_base : B ∈ bases G
  D_base : D ∈ bases G
  B_ne : B ≠ F
  D_ne : D ≠ B
  yS : y ∈ S
  new : S' = insert a (S.erase y)

/-- `(S', F')` is reached from `(S, F)` by any number of moves. -/
inductive Reached (G : SimpleGraph V) (S F : Finset V) : Finset V → Finset V → Prop
  | start : Reached G S F S F
  | move {S₁ F₁ S₂ F₂ a y B} : Reached G S F S₁ F₁ → Move G S₁ F₁ S₂ F₂ a y B → Reached G S F S₂ F₂

/-! ### The theorems -/

/-- **The theorem**: every ray of the missed base is at a right angle to exactly one member of `S`; each member is in two bases, and every other base has exactly one member. -/
def OneBlocker : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Family x → ∀ S F, Choice (orthGraph x) S F →
  (∀ a ∈ F, ∃! s, s ∈ S ∧ (orthGraph x).Adj a s) ∧ (∀ s ∈ S, mul (orthGraph x) s = 2) ∧ ∀ t ∈ bases (orthGraph x), t ≠ F → ∃! s, s ∈ S ∧ s ∈ t

/-- **The further conclusion at order 29**: with a base of three rays that are in two bases each, independent sets have at most five rays that are in two bases. -/
def AtMostFive : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Family x → Fintype.card V = 29 → (∃ P ∈ bases (orthGraph x), Full (orthGraph x) P) →
  ∀ I : Finset V, (∀ v ∈ I, ∀ w ∈ I, ¬(orthGraph x).Adj v w) → (I.filter fun v => mul (orthGraph x) v = 2).card ≤ 5

/-- **Section 1**: every ray of the missed base that is in two bases can be moved in, and after any number of moves the rays are still a choice of this kind. -/
def Sliding : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Family x → ∀ S F, Choice (orthGraph x) S F →
  (∀ a ∈ F, mul (orthGraph x) a = 2 → ∃ S' D y B, Move (orthGraph x) S F S' D a y B) ∧
  ∀ S' F', Reached (orthGraph x) S F S' F' → Choice (orthGraph x) S' F' ∧ ∀ a ∈ F', ∃! s, s ∈ S' ∧ (orthGraph x).Adj a s

/-! ### Hypotheses: earlier results -/

/-- **048f**: fewer than 26 rays have a colouring. -/
def AtLeast26 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → 26 ≤ Fintype.card V

/-- **097d** for at most thirteen bases: at least two of the six are interior. -/
def TwoInteriors : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → NineOff.numB x ≤ 13 → ∀ S F, Choice (orthGraph x) S F →
  2 ≤ (interior (orthGraph x) S F).card

/-- **094e**: every full base has at least two neighbours that share a ray with no other base. -/
def TwoPendants : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 →
  2 ≤ (univ.filter fun B => (bg (orthGraph x)).Adj P B ∧ (bg (orthGraph x)).degree B = 1).card

/-! ### Hypotheses: the runs -/

/-- What the input lists of `near.py` for `N` rays and `h` interiors describe. -/
structure Input (x : V → E) (N h : ℕ) (S F : Finset V) : Prop where
  critical : RayCritical x
  order : Fintype.card V = N
  family : Family x
  choice : Choice (orthGraph x) S F
  twice : ∀ s ∈ S, mul (orthGraph x) s = 2
  /-- every ray of `F` is at a right angle to a member of `S` -/
  blocked : ∀ a ∈ F, ∃ s ∈ S, (orthGraph x).Adj a s
  interiors : (interior (orthGraph x) S F).card = h

/-- There is a full base. -/
def HasFull (G : SimpleGraph V) : Prop := ∃ P ∈ bases G, Full G P

/-- The conditions of section 2 in the run `pendant`: there is just one full base `P`; its neighbours are `F` and `A`, which share a ray with no other base, and `C` with two such rays. -/
def Ends (G : SimpleGraph V) (F : Finset V) : Prop := ∃ P F' A C : Bas G, F'.1 = F ∧ Full G P.1 ∧ (∀ P' : Bas G, Full G P'.1 → P' = P) ∧
  F' ≠ A ∧ (bg G).Adj P F' ∧ (bg G).Adj P A ∧ (bg G).Adj P C ∧ (bg G).degree F' = 1 ∧ (bg G).degree A = 1 ∧ (bg G).degree C = 2

/-- **The seven rows of the table**: nothing is left.  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  /-- two interiors, 26, 27, 28, 30 rays -/
  two : ∀ N, N = 26 ∨ N = 27 ∨ N = 28 ∨ N = 30 → ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), ¬Input x N 2 S F
  /-- two interiors, 29 rays, without a full base -/
  two29simple : ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), Input x 29 2 S F → HasFull (orthGraph x)
  /-- two interiors, 29 rays, with a full base -/
  two29full : ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), Input x 29 2 S F → ¬HasFull (orthGraph x)
  /-- three interiors, 29 rays, with a full base -/
  three29 : ∀ (V : Type) [Fintype V] (x : V → E) (S F : Finset V), Input x 29 3 S F → ¬Ends (orthGraph x) F

end SlidingBasis
