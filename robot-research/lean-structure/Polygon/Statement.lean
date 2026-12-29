import TakeOver.Degrees

/-!
# Loose bases with a given number of neighbours per ray: definitions and statements

Only definitions and statements (as `Prop`s); proofs in `Main.lean` and `Exact.lean`.

`E` is Euclidean 3-space, `PatternRule.dir` the uniform probability measure on directions,
`TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`.
-/

open scoped InnerProductSpace

namespace Polygon

open TriangleRules (E)
open TakeOver PatternRule

/-- The directions at which the base `b` goes wrong under the greedy rule, when its ray `b i` has the
neighbours `u i j`: `p` is at least 45 degrees from each `b i` and nearer to some `u i j` than to
`b i`, for each `i`.  (The set in `TakeOver.IsTable`.) -/
def Wrong {d : Fin 3 → ℕ} (b : Fin 3 → E) (u : ∀ i, Fin (d i) → E) : Set E :=
  {p | ∀ i, 2 * share p (b i) ≤ ‖p‖ ^ 2 ∧ ∃ j, share p (b i) < share p (u i j)}

/-- `b` is a base (three orthogonal rays), `u i j` is orthogonal to `b i`.  Nothing else is assumed:
the `u i j` may coincide with each other or with rays of the base. -/
structure Position {d : Fin 3 → ℕ} (b : Fin 3 → E) (u : ∀ i, Fin (d i) → E) : Prop where
  base_ne : ∀ i, b i ≠ 0
  base_orth : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0
  ne : ∀ i j, u i j ≠ 0
  orth : ∀ i j, ⟪b i, u i j⟫_ℝ = 0

/-- The share of the regular spherical polygon with `2n` sides whose inscribed circle has radius 45
degrees, together with the opposite one.  (For all `n` it is a lower bound for every such polygon
with `2n` sides in opposite pairs: `Polygon.polygon_le`.) -/
noncomputable def q (n : ℕ) : ℝ :=
  1 - n + 2 * n / Real.pi * Real.arccos (Real.sin (Real.pi / (2 * n)) / √2)

/-- The table: 0 if some ray has no neighbour, otherwise `1 - q(d₀+2) - q(d₁+2) - q(d₂+2)`. -/
noncomputable def table (d : Fin 3 → ℕ) : ℝ :=
  if ∃ i, d i = 0 then 0 else 1 - ∑ i, q (d i + 2)

/-- **The table is right for all numbers of neighbours.** -/
def TableTheorem : Prop := IsTable table

/-- The largest value for two neighbours per ray, `0.09331…` -/
noncomputable def best : ℝ := 6 / Real.pi * Real.arccos ((2 * √2 - 1) / 4) - 2

/-- **Two neighbours per ray, exactly**: `best` is attained, and nothing larger is. -/
def TwoTheorem : Prop :=
  IsGreatest {s : ℝ | ∃ (b : Fin 3 → E) (u : ∀ i : Fin 3, Fin ((fun _ => 2 : Fin 3 → ℕ) i) → E),
    Position b u ∧ s = dir.real (Wrong b u)} best

/-- The number: `0.0933 < best < 0.0934`. -/
def NumberTheorem : Prop := 0.0933 < best ∧ best < 0.0934

end Polygon
