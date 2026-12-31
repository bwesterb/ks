import TwoSidedRepairs.Statement

/-!
# No four pairs can use the same horizontal ray: definitions (math-model 056bo)

Only two definitions; everything else comes from other libraries:
* `Cutting.IsRays x`: `x : V → E` gives nonzero vectors on different lines of ℝ³; `V` may be infinite;
* `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at right angles;
* `Cutting.NoRightAngle x c`: no two different members of the set `c` are at a right angle (ALL right angles count);
* `Cutting.Forces x F v`: every set of rays that contains `v` and has no right angle misses some base of the list `F` completely: `v` cannot be 1.
-/

open TriangleRules

namespace FourPairs

variable {V : Type}

open Classical in
/-- The bases of the list through the ray `y`. -/
noncomputable def through (F : Finset (Finset V)) (y : V) : Finset (Finset V) := F.filter fun t => y ∈ t

/-- **The list `F` forces `u` to one**: every set of rays without a right angle that has a member in each base of `F` contains `u`. -/
def ForcesOne (x : V → E) (F : Finset (Finset V)) (u : V) : Prop := ∀ c : Set V, Cutting.NoRightAngle x c → (∀ t ∈ F, ∃ a ∈ t, a ∈ c) → u ∈ c

end FourPairs
