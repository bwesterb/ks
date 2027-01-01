import SeventyTwo.Statement

/-!
# At most 75 right angles on 30 rays: statements (104d)

`Rays`, `angles`, `deg` and `AtMost` are those of the library SeventyTwo.
-/

open TriangleRules SeventyTwo

namespace SeventyFive

/-- **104d**: `336 m ≤ 11 n² + 529 n − 250` for `n ≥ 4` distinct rays with `m` right angles. -/
def Bound : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → 4 ≤ Fintype.card V →
  (336 * angles x : ℤ) ≤ 11 * (Fintype.card V : ℤ) ^ 2 + 529 * Fintype.card V - 250

/-- The term of one ray with `d` right angles: `11 (d-5)(d-6) - 10 [d=4] - 20 [d=3]`. -/
def wt (d : ℕ) : ℤ := 11 * (((d : ℤ) - 5) * (d - 6)) - 10 * (if d = 4 then 1 else 0) - 20 * (if d = 3 then 1 else 0)

/-- The sharper form when every ray is at a right angle to three others. -/
def WeightedBound : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (x : V → E), Rays x →
  (∀ v, 3 ≤ deg x v) →
  (336 * angles x : ℤ) + ∑ v, wt (deg x v) ≤ 11 * (Fintype.card V : ℤ) ^ 2 + 529 * Fintype.card V - 250

end SeventyFive
