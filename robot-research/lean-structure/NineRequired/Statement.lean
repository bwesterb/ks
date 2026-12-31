import Cutting.Statement

/-!
# Eight bases cannot force a zero: definitions

Hand proof: math-model 027b ("eight contexts") and 027c ("nine required"), folder `math-model/zero-arcs`.  Definitions only.

The main theorem uses the finished definitions of `Cutting` and `Exchange`:

* `Exchange.IsBase x t`: `t` consists of three different rays with pairwise orthogonal vectors;
* `Cutting.IsRays x`: nonzero vectors on different lines of ℝ³;
* `Cutting.Forces x F v`: every set of rays that contains `v` and has no right angle misses some base of `F` completely;
* `Cutting.BasePrice k`: whenever a finite list of bases that miss `v` forces `v` to 0, the list has at least `k` members.

The main theorem is `Cutting.BasePrice 9` (`Main.lean`, `basePrice_nine`).
-/

namespace NineRequired

/-- A list of bases is *uncolourable* if no set of rays without a right angle meets every base of the list. -/
def Uncolourable {V : Type} (x : V → TriangleRules.E) (F : Finset (Finset V)) : Prop :=
  ∀ c : Set V, Cutting.NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

end NineRequired
