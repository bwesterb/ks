import FrameForest.Statement
import Smallest.Reduction

/-!
# At least twelve rays off the three coordinate planes: definitions (math-model 047)

Only definitions.  From other libraries: `E` (Euclidean 3-space), `Realizes`, `VectorUncolourable`,
`IsKS`, `orthGraph` (`lean-rules`), `FrameForest.Interior` (no coordinate is zero).
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwelveInterior

/-- Three coordinates. -/
abbrev Vec := Fin 3 → ℝ

/-- The inner product in coordinates. -/
def dot (u v : Vec) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- `u` and `v` have parallel projections on the plane `i` (the plane orthogonal to axis `i`): the
rays `hᵢ(u)`, `hᵢ(v)` of that plane at right angles to `u` and `v` are the same. -/
def Same (i : Fin 3) (u v : Vec) : Prop := ∀ j k, j ≠ i → k ≠ i → u j * v k = u k * v j

/-- The projections of `u` and `v` on the plane `i` are orthogonal: `hᵢ(u) ⟂ hᵢ(v)`. -/
def Opp (i : Fin 3) (u v : Vec) : Prop := dot u v = u i * v i

/-- **A side edge with label `i`**: `u ⟂ v`, and `u, v, hᵢ(u) = hᵢ(v)` is a base. -/
def Side (i : Fin 3) (u v : Vec) : Prop := dot u v = 0 ∧ Same i u v

/-- **The test of section 3**: axis `a` gets the value 1, of the interior rays `X r` those with `r ∈ S`.
None of the obstacles of the list occurs. -/
structure Fits {ι : Type*} (X : ι → Vec) (a : Fin 3) (S : Set ι) : Prop where
  /-- no two rays of `S` at a right angle -/
  indep : ∀ r ∈ S, ∀ s ∈ S, dot (X r) (X s) ≠ 0
  /-- every base of three interior rays is hit -/
  triple : ∀ r s t, dot (X r) (X s) = 0 → dot (X r) (X t) = 0 → dot (X s) (X t) = 0 →
    r ∈ S ∨ s ∈ S ∨ t ∈ S
  /-- every side edge of label `a` is hit -/
  side : ∀ r s, Side a (X r) (X s) → r ∈ S ∨ s ∈ S
  /-- two rays of a plane that must be 0 are not at a right angle -/
  zero : ∀ i, i ≠ a → ∀ r ∈ S, ∀ s ∈ S, ¬Opp i (X r) (X s)
  /-- no ray of a plane must be both 0 and 1 -/
  mixed : ∀ i, i ≠ a → ∀ r ∈ S, ∀ s t, s ∉ S → t ∉ S → Side i (X s) (X t) → ¬Same i (X r) (X s)
  /-- two rays of a plane that must be 1 are not at a right angle -/
  one : ∀ i, i ≠ a → ∀ s t s' t', s ∉ S → t ∉ S → s' ∉ S → t' ∉ S → Side i (X s) (X t) →
    Side i (X s') (X t') → ¬Opp i (X s) (X s')

/-! ### Eleven interior rays in standard form

An interior ray is a pair of nonzero numbers `(s, t)`: the ray of `(1, s, t)`.  The labels `1, 2, 3` below
are the axes `0, 1, 2` of `Fin 3`; `c xor c'` is the bitwise exclusive or, as in the text. -/

/-- The vector `(1, s, t)`. -/
def vec (p : ℝ × ℝ) : Vec := ![1, p.1, p.2]

/-- The octant: `0` if all signs agree, `i` if coordinate `i` has the exceptional sign. -/
noncomputable def oct (p : ℝ × ℝ) : ℕ :=
  if 0 < p.1 then (if 0 < p.2 then 0 else 3) else (if 0 < p.2 then 2 else 1)

/-- `lᵢ = log |xⱼ / xₖ|` for `(i, j, k)` in cyclic order and `x = (1, s, t)`. -/
noncomputable def lg (i : ℕ) (p : ℝ × ℝ) : ℝ :=
  if i = 1 then Real.log |p.1| - Real.log |p.2| else if i = 2 then Real.log |p.2| else -Real.log |p.1|

/-- `σᵢ = + ` in the octants `0` and `i`. -/
def pos (c i : ℕ) : Bool := c == 0 || c == i

/-- `vᵢ = σᵢ lᵢ`. -/
noncomputable def val (i : ℕ) (p : ℝ × ℝ) : ℝ := if pos (oct p) i then lg i p else -lg i p

/-- The octant of number `k` when the octants `0, 1, 2, 3` have `n₀, n₁, n₂` and the remaining rays. -/
def octs (n₀ n₁ n₂ k : ℕ) : ℕ :=
  if k < n₀ then 0 else if k < n₀ + n₁ then 1 else if k < n₀ + n₁ + n₂ then 2 else 3

/-- **Eleven interior rays, for which every choice `(a, S)` meets an obstacle**, numbered by octant and
within an octant by `v₁`. -/
structure World (c : ℕ → ℕ) (p : ℕ → ℝ × ℝ) : Prop where
  ne : ∀ k < 11, (p k).1 ≠ 0 ∧ (p k).2 ≠ 0
  oct : ∀ k < 11, oct (p k) = c k
  inj : ∀ j < 11, ∀ k < 11, p j = p k → j = k
  sorted : ∀ j k, j < k → k < 11 → c j = c k → val 1 (p j) ≤ val 1 (p k)
  blocked : ∀ (a : Fin 3) (S : Set (Fin 11)), ¬Fits (fun k : Fin 11 => vec (p k)) a S

/-- **The finite search** (section 4 and 5): there are no eleven such rays.  The numbers of rays in the
four octants may be taken in increasing order. -/
def Search : Prop := ∀ n₀ n₁ n₂ n₃, n₀ ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ n₃ → n₀ + n₁ + n₂ + n₃ = 11 →
  ∀ p, ¬World (octs n₀ n₁ n₂) p

end TwelveInterior
