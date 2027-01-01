import SharedRays.Main
import TriangleRules.Rules

/-!
# Filling stars: definitions (math-model 064m, 064p, 064zj)

The family `x : V → E` consists of vectors of real three-space; `System x F` (library SharedRays): distinct rays, `F` a list
of orthogonal triples, no set of rays without a right angle has a ray in every member of `F`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

variable {V : Type}

/-- `R(a,b,c)` of 064m: the projections of `b` and `c` onto the plane of `a` are perpendicular. -/
def R (x : V → E) (a b c : V) : Prop := ⟪x a, x a⟫_ℝ * ⟪x b, x c⟫_ℝ = ⟪x a, x b⟫_ℝ * ⟪x a, x c⟫_ℝ

/-- The set `c` has a ray in the triple `t`. -/
def Hits (c : Set V) (t : Finset V) : Prop := ∃ a ∈ t, a ∈ c

/-- The same rays up to an isometry and other representatives. -/
structure Same (x y : V → E) (l : V → ℝ) : Prop where
  ne : ∀ v, l v ≠ 0
  inner : ∀ v w, ⟪y v, y w⟫_ℝ = l v * l w * ⟪x v, x w⟫_ℝ

end StarFilling
