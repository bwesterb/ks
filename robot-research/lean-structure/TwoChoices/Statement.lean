import Cutting.Statement
import Interval.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.RCLike.Basic

/-!
# Two choices per base: definitions

Definitions only.  Main theorems: `Main.lean` (math-model 003) and `Turn.lean` (math-model 009);
general forms: `Core.lean`, `TurnCore.lean`; controls: `Examples.lean`.

From `lean-rules` and `lean-structure` we use, for `x : V → E` (a vector of ℝ³ for every member of `V`):

* `Realizes x T`: every triple in the list `T` consists of three different members of `V` with nonzero,
  pairwise orthogonal vectors (a *base*);
* `VectorUncolourable x T`: no set `c` (the 1s) without two orthogonal members meets every listed base;
* `IsKS x`: a Kochen-Specker system;
* `Cutting.Forces x F v`: every set that contains `v` and has no two orthogonal members misses a base of
  the list `F`, that is, the bases in `F` force `v` to 0;
* `csq p v = ⟪p, v⟫² / (|p|² |v|²)`: the squared cosine of the angle between two rays.
-/

open scoped InnerProductSpace
open Real TriangleRules Interval

namespace TwoChoices

/-! ### Numbers -/

/-- `F(k) = k tan²(π / 2k)` of math-model 003. -/
noncomputable def oddLoss (k : ℕ) : ℝ := k * tan (π / (2 * k)) ^ 2

/-- The bound of math-model 003 for `T` bases: `(F(2T-1) + F(2T+1)) / 4`. -/
noncomputable def frameBound (T : ℕ) : ℝ := (oddLoss (2 * T - 1) + oddLoss (2 * T + 1)) / 4

/-- `f(x) = arcsin √x` of math-model 009: the angle whose squared sine is `x`. -/
noncomputable def turn (x : ℝ) : ℝ := arcsin √x

/-! ### Squared cosines, real or complex -/

/-- The squared cosine `|⟪p, v⟫|² / (|p|² |v|²)` in a real or complex inner product space. -/
noncomputable def sq (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (p v : H) : ℝ := ‖⟪p, v⟫_𝕜‖ ^ 2 / (‖p‖ ^ 2 * ‖v‖ ^ 2)

/-! ### Bases seen from a direction -/

variable {V : Type}

/-- The least squared cosine between `p` and the rays of the base `t`. -/
noncomputable def least (x : V → E) (p : E) (t : Finset V) : ℝ := ⨅ v : t, csq p (x v)

open Classical in
/-- The number of *untouched* bases in the list `F`: no ray of the base is orthogonal to `p`. -/
noncomputable def untouched (x : V → E) (p : E) (F : Finset (Finset V)) : ℕ :=
  (F.filter fun t => ∀ v ∈ t, ⟪p, x v⟫_ℝ ≠ 0).card

/-- `y` is an *option* of a touched base: a base of the list contains `y` and another ray `h`
orthogonal to `p`. -/
def IsOption (x : V → E) (p : E) (F : Finset (Finset V)) (y : V) : Prop :=
  ∃ t ∈ F, y ∈ t ∧ ∃ h ∈ t, h ≠ y ∧ ⟪p, x h⟫_ℝ = 0

/-- The arrow `u → y` of math-model 009: `y` is an option of a touched base `{h, b, y}` with `h`
orthogonal to `p`, and `u` is another ray, orthogonal to the mate `b` of `y`. -/
def Arrow (x : V → E) (p : E) (F : Finset (Finset V)) (u y : V) : Prop :=
  u ≠ y ∧ ∃ t ∈ F, y ∈ t ∧ ∃ h ∈ t, ∃ b ∈ t, h ≠ y ∧ b ≠ y ∧ h ≠ b ∧
    ⟪p, x h⟫_ℝ = 0 ∧ ⟪x u, x b⟫_ℝ = 0

/-- No directed path of arrows between options has more than `d` vertices. -/
def PathsAtMost (x : V → E) (p : E) (F : Finset (Finset V)) (d : ℕ) : Prop :=
  ∀ l : List V, (∀ y ∈ l, IsOption x p F y) → l.IsChain (Arrow x p F) → l.length ≤ d

end TwoChoices
