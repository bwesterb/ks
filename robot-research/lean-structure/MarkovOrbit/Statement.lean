import SingleOrbit.Main

/-!
# A single orbit: at least 31 rays.  Definitions  (math-model 061b)

Only definitions.  Source: `frame-skeleton/061b-the-markov-orbit.md`, by another model.

From other libraries: `E` (Euclidean 3-space); `SingleOrbit.Uncolourable x` (no colouring of the rays `x v`, `v : V`: no set
of rays without right angles meets every base); `SingleOrbit.sq b p i` (the square of coordinate `i` of the ray of `p` in the
frame `b`, after normalising); `SingleOrbit.Orbit` (the three side moves of 033); `EqualProducts.Interior b p` (no coordinate
is 0, the ray lies off the three coordinate planes); `EqualProducts.ck31` (the 31 rays of Conway and Kochen in whole numbers) and
`EqualProducts.ContainsCK b x` (the system contains them, up to a signed permutation of the axes `b`).
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts SingleOrbit

namespace MarkovOrbit

/-- **The hypothesis**: all rays of the system off the three coordinate planes of the frame `b` belong to one orbit of the side
moves.  Nothing is asked of the plane rays; the axes need not be rays of the system. -/
def OneOrbit {V : Type} (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : Prop :=
  ∀ v w, Interior b (x v) → Interior b (x w) → Orbit (sq b (x v)) (sq b (x w))

/-- The 33 rays of Conway and Kochen: the axes, `(1,1,0)`, `(1,1,1)`, `(2,1,1)`, `(2,1,0)` with all signs and permutations
(37 rays), without the four rays `(0,1,±2)`, `(0,2,±1)`. -/
def ck33 : Fin 33 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, -1], ![0, 1, 1], ![1, -1, 0], ![1, 0, -1],
    ![1, 0, 1], ![1, 1, 0], ![1, -1, -1], ![1, -1, 1], ![1, 1, -1], ![1, 1, 1], ![1, -2, -1],
    ![1, -2, 1], ![1, -1, -2], ![1, -1, 2], ![1, 1, -2], ![1, 1, 2], ![1, 2, -1], ![1, 2, 1],
    ![2, -1, -1], ![2, -1, 1], ![2, 1, -1], ![2, 1, 1], ![1, -2, 0], ![1, 0, -2], ![1, 0, 2],
    ![1, 2, 0], ![2, -1, 0], ![2, 0, -1], ![2, 0, 1], ![2, 1, 0]]

/-- The system contains these 33 rays up to a signed permutation of the axes `b`. -/
def ContainsCK33 {V : Type} (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ k : Fin 33, ∃ v, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, ⟪b i, x v⟫_ℝ = r * (ε i * ck33 k (σ i))

/-- **A signed Markov triple**: nonzero whole numbers, coprime in pairs, with `a² + b² + c² = 3 |a b c|`. -/
structure MT (m : Fin 3 → ℤ) : Prop where
  ne : ∀ i, m i ≠ 0
  eq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 3 * (|m 0| * |m 1| * |m 2|)
  cop : ∀ i j, i ≠ j → IsCoprime (m i) (m j)

end MarkovOrbit
