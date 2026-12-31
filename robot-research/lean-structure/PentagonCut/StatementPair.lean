import PentagonCut.Statement

/-!
# Two forced ones on ten bases (055c): definitions and the named hypothesis
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type}

/-- `s` colours the list `F`: no right angle in `s`, and a member in every base of `F`. -/
def ColoursList (x : V → E) (F : Finset (Finset V)) (s : Set V) : Prop := NoRightAngle x s ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ s

/-- `v` is 1 in every colouring of `F`. -/
def ForcedAt (x : V → E) (F : Finset (Finset V)) (v : V) : Prop := ∀ s, ColoursList x F s → v ∈ s

open Classical in
/-- `k(v)`: the number of bases of `F` that miss `v` and contain a ray at a right angle to `v`. -/
noncomputable def near (x : V → E) (F : Finset (Finset V)) (v : V) : ℕ := {t ∈ F | v ∉ t ∧ ∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0}.card

/-- **The forced-pair theorem of 055c** for at most `N` rays: in a colourable family with exactly ten bases, two different rays that are 1 in every
colouring have `|cos| > 1/3`. -/
def ForcedPair (N : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), IsRays x → Fintype.card V ≤ N → (bases x).card = 10 →
  (∃ s, ColoursList x (bases x) s) → a ≠ b → ForcedAt x (bases x) a → ForcedAt x (bases x) b → 1 / 3 < TwoTerminals.absCos (x a) (x b)

/-- A purported counterexample to the forced-pair theorem, with everything that section 1 of 055c proves about it by hand. -/
structure PairExample [Fintype V] (x : V → E) (a b : V) : Prop where
  rays : IsRays x
  ten : (bases x).card = 10
  colours : ∃ s, ColoursList x (bases x) s
  ne : a ≠ b
  first : ForcedAt x (bases x) a
  second : ForcedAt x (bases x) b
  low : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3
  /-- every ray is in a base -/
  covered : ∀ v, 1 ≤ mult (bases x) v
  /-- the neighbours of `a` and `b` are private -/
  priv : ∀ v, ⟪x a, x v⟫_ℝ = 0 ∨ ⟪x b, x v⟫_ℝ = 0 → mult (bases x) v = 1
  /-- inequality (2) -/
  room : ∀ v, mult (bases x) v + near x (bases x) v ≤ 7
  room' : ∀ v, v = a ∨ v = b → mult (bases x) v + near x (bases x) v ≤ 6

/-- **Sections 2 to 5 of 055c** (`joint.py`, `extra_turns.cpp`, `forced_pair.py` and the hand estimates between them): no example has 23 to 26 rays. -/
def PairCount : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (a b : V), PairExample x a b → 23 ≤ Fintype.card V → 26 < Fintype.card V

end PentagonCut
