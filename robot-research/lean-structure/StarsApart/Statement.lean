import CubicArrows.Statement
import NineRequired.Statement

/-!
# Switching off two stars of arbitrary size: definitions (math-model 056br)

Definitions only.  Theorems: `Main.lean` (READ THIS), `Contacts.lean` (section 1), `Nine.lean` (section 4); controls: `Examples.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `Cutting.IsRays x`: the vectors `x a` are nonzero and on different lines; `Exchange.IsBase x t`: `t`
consists of three different rays, pairwise at a right angle; `Cutting.NoRightAngle x c`: no two members of `c` (the rays with the value 1) are at a
right angle.  The set `V` of all rays may be infinite, and so may the list `T` of bases.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

variable {V : Type}

/-- **Two stars** with the different centres `X`, `Y`: a list `T` of bases, finite or not, each through `X` or through `Y`, none through both.
(The text asks that the stars be disjoint.  Here they may share the common perpendicular of `X` and `Y`; no other sharing is possible.) -/
structure Stars (x : V → E) (X Y : V) (T : Set (Finset V)) : Prop where
  rays : IsRays x
  ne : X ≠ Y
  base : ∀ t ∈ T, IsBase x t
  centre : ∀ t ∈ T, X ∈ t ∨ Y ∈ t
  notBoth : ∀ t ∈ T, ¬(X ∈ t ∧ Y ∈ t)

/-- **`f` can be selected with `X = Y = 0`**: a set `c` of rays without a right angle contains `f` and a ray of every base of `T`, but neither `X` nor
`Y`.  (Then every base of `T` has exactly one ray in `c`, `CanSelect.exactly`.) -/
def CanSelect (x : V → E) (T : Set (Finset V)) (X Y f : V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ f ∈ c ∧ X ∉ c ∧ Y ∉ c ∧ ∀ t ∈ T, ∃ a ∈ t, a ∈ c

/-- `a` is a leaf: a ray of a base of `T`, but not its centre. -/
def Leaf (T : Set (Finset V)) (X Y a : V) : Prop := ∃ t ∈ T, a ∈ t ∧ a ≠ X ∧ a ≠ Y

/-! ### The chain of projections -/

/-- The orthogonal projection of `v` onto the plane perpendicular to `n`. -/
noncomputable def flat (n v : E) : E := v - (⟪n, v⟫_ℝ / ⟪n, n⟫_ℝ) • n

/-- `X, Y, X, Y, …` -/
def alt {α : Type*} (X Y : α) (k : ℕ) : α := if Even k then X else Y

/-- **The projection chain**: `f` projected onto `X⊥`, then onto `Y⊥`, then onto `X⊥`, … -/
noncomputable def chain (X Y f : E) : ℕ → E
  | 0 => flat X f
  | k + 1 => flat (alt X Y (k + 1)) (chain X Y f k)

/-- The first `n` members of the chain are leaves of the stars: for `k < n` some base of `T` through `X` (`k` even) or `Y` (`k` odd) contains the ray
of the `k`-th projection. -/
def HasChain (x : V → E) (T : Set (Finset V)) (X Y f : V) (n : ℕ) : Prop :=
  ∀ k < n, ∃ t ∈ T, alt X Y k ∈ t ∧ ∃ a ∈ t, ∃ r : ℝ, r ≠ 0 ∧ x a = r • chain (x X) (x Y) (x f) k

/-- The vectors of section 2 of the text for the rays `X`, `Y`: `H` a unit common normal; `U`, `W` unit vectors perpendicular to `H` in the planes `X⊥`,
`Y⊥`, with `U·W ≥ 0`.  (`W` is `V` in the text.)  Then `p = U·W` is the cosine of the angle of the rays `X`, `Y` (`Axes.cos`). -/
structure Axes (X Y H U W : E) : Prop where
  nH : ‖H‖ = 1
  nU : ‖U‖ = 1
  nW : ‖W‖ = 1
  XH : ⟪X, H⟫_ℝ = 0
  YH : ⟪Y, H⟫_ℝ = 0
  XU : ⟪X, U⟫_ℝ = 0
  YW : ⟪Y, W⟫_ℝ = 0
  UH : ⟪U, H⟫_ℝ = 0
  WH : ⟪W, H⟫_ℝ = 0
  pos : 0 ≤ ⟪U, W⟫_ℝ

/-! ### Angles -/

/-- The angle between two rays (lines), between `0` and `π/2`. -/
noncomputable def rayAngle (u v : E) : ℝ := Real.arccos (|⟪u, v⟫_ℝ| / (‖u‖ * ‖v‖))

/-- A vector on the acute bisector of the lines of `X` and `Y` (for perpendicular lines: on one of the two bisectors). -/
noncomputable def bisector (X Y : E) : E := ‖Y‖ • X + (if 0 ≤ ⟪X, Y⟫_ℝ then ‖X‖ else -‖X‖) • Y

/-! ### Contacts between the two stars -/

/-- **The contact graph** on the bases of the two stars: a base through `X` and a base through `Y` without a common ray are joined if some leaf of one is
at a right angle to some leaf of the other. -/
def contactGraph (x : V → E) (X Y : V) (T : Set (Finset V)) : SimpleGraph (Finset V) where
  Adj s t := s ∈ T ∧ t ∈ T ∧ Disjoint s t ∧ (X ∈ s ∧ Y ∈ t ∨ Y ∈ s ∧ X ∈ t) ∧
    ∃ a ∈ s, ∃ b ∈ t, a ≠ X ∧ a ≠ Y ∧ b ≠ X ∧ b ≠ Y ∧ ⟪x a, x b⟫_ℝ = 0
  symm := ⟨fun s t ⟨hs, ht, hd, hc, a, ha, b, hb, h1, h2, h3, h4, h5⟩ =>
    ⟨ht, hs, hd.symm, hc.symm.imp And.symm And.symm, b, hb, a, ha, h3, h4, h1, h2, by rw [real_inner_comm]; exact h5⟩⟩
  loopless := ⟨fun s ⟨_, _, hd, _, a, ha, _⟩ => Finset.disjoint_left.1 hd ha ha⟩

end StarsApart
