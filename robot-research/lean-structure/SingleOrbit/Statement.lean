import EqualProducts.Main
import FrameForest.Main

/-!
# Which single orbits of the three side moves can support a Kochen-Specker system?  Definitions

Only definitions.  Source: math-model 061 (`frame-skeleton/061-a-single-orbit.md`), by another model.

From other libraries: `E` (Euclidean 3-space), `IsKS x` (the vectors `x v`, `v : V`, are a Kochen-Specker system:
nonzero, on different lines, no colouring; `lean-rules`); `FrameForest.part ℝ b p i = |⟨b i, p⟩|² / |p|²`
(033); `EqualProducts.Interior b p`: all three coordinates `⟨b i, p⟩` are nonzero (050).

`b : OrthonormalBasis (Fin 3) ℝ E` is *any* orthonormal frame; its axes need not be rays of the system.
`V` may be infinite, and rays may be repeated.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace SingleOrbit

variable {V : Type}

/-- `c` (the rays with value 1) is a colouring: no two different members at a right angle, and at least
one member in every base (three rays pairwise at right angles). -/
def Colours (x : V → E) (c : Set V) : Prop :=
  (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧
    ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 →
      u ∈ c ∨ v ∈ c ∨ w ∈ c

/-- No colouring. -/
def Uncolourable (x : V → E) : Prop := ¬∃ c, Colours x c

/-- The squared coordinates `p₀, p₁, p₂` of the ray of `p`, after normalising: `pᵢ = ⟨b i, p⟩² / |p|²`. -/
noncomputable abbrev sq (b : OrthonormalBasis (Fin 3) ℝ E) (p : E) (i : Fin 3) : ℝ :=
  FrameForest.part ℝ b p i

/-! ### The side moves -/

/-- The side move `Fᵢ`: `pᵢ ↦ 1 - pᵢ` and `pⱼ ↦ pᵢ pⱼ / (1 - pᵢ)` for `j ≠ i`. -/
noncomputable def move (i : Fin 3) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => if j = i then 1 - q i else q i * q j / (1 - q i)

/-- `Orbit p q`: `q` is obtained from `p` by finitely many side moves (indices stay in place). -/
inductive Orbit (p : Fin 3 → ℝ) : (Fin 3 → ℝ) → Prop
  | refl : Orbit p p
  | move (i : Fin 3) {q : Fin 3 → ℝ} : Orbit p q → Orbit p (move i q)

/-- A triple of squared coordinates of an interior ray: positive, with sum one. -/
def Triple (q : Fin 3 → ℝ) : Prop := (∀ i, 0 < q i) ∧ q 0 + q 1 + q 2 = 1

/-- The triple `(1/3, 1/3, 1/3)`. -/
noncomputable def third : Fin 3 → ℝ := fun _ => 1 / 3

/-- The Markov tree: whole numbers obtained from `(1,1,1)` by `a ↦ 3bc - a`, cyclically
(`i + 1`, `i + 2` are the two other indices modulo 3). -/
inductive Markov : (Fin 3 → ℤ) → Prop
  | root : Markov fun _ => 1
  | move (i : Fin 3) {m : Fin 3 → ℤ} : Markov m →
      Markov fun j => if j = i then 3 * m (i + 1) * m (i + 2) - m i else m j

/-! ### The local test -/

/-- The ray of `p` is `k`-dominant: the square of its `k`-th coordinate is more than half. -/
def Dom (b : OrthonormalBasis (Fin 3) ℝ E) (k : Fin 3) (p : E) : Prop := 1 / 2 < sq b p k

/-- Central: interior, and no coordinate is dominant. -/
def Central (b : OrthonormalBasis (Fin 3) ℝ E) (p : E) : Prop := Interior b p ∧ ∀ i, sq b p i ≤ 1 / 2

/-- **An open side base** for the trial axis `k`: `u, w, h` are a base of the system, `u` and `w` are
interior, `h` lies in the coordinate plane `i`, and neither `u` nor `w` is `k`-dominant. -/
structure OpenSide (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) (k i : Fin 3) (u w h : V) : Prop where
  iu : Interior b (x u)
  iw : Interior b (x w)
  plane : ⟪b i, x h⟫_ℝ = 0
  uw : ⟪x u, x w⟫_ℝ = 0
  uh : ⟪x u, x h⟫_ℝ = 0
  wh : ⟪x w, x h⟫_ℝ = 0
  nu : ¬Dom b k (x u)
  nw : ¬Dom b k (x w)

/-- **The obstructions of the local test** for the trial axis `k`.  Each involves a central ray `u`, and all
rays named are rays of the system. -/
inductive Obstruction (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) (k : Fin 3) : Prop
  /-- a base of three interior rays, none `k`-dominant -/
  | triple (u v w : V) : Central b (x u) → Interior b (x v) → Interior b (x w) →
      ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 →
      ¬Dom b k (x v) → ¬Dom b k (x w) → Obstruction b x k
  /-- a side base over the plane `k` in which both `k`-th squares are exactly `1/2` -/
  | tie (u w h : V) : Central b (x u) → OpenSide b x k k u w h →
      sq b (x u) k = 1 / 2 → sq b (x w) k = 1 / 2 → Obstruction b x k
  /-- two open side bases over one plane `i ≠ k`, with plane rays `h`, `h'` at a right angle -/
  | mates (i : Fin 3) (u w h u' w' h' : V) : i ≠ k → Central b (x u) → OpenSide b x k i u w h →
      OpenSide b x k i u' w' h' → ⟪x h, x h'⟫_ℝ = 0 → Obstruction b x k
  /-- an open side base over a plane `i ≠ k`, whose plane ray `h` is at a right angle to a `k`-dominant
  interior ray `y` -/
  | contact (i : Fin 3) (u w h y : V) : i ≠ k → Central b (x u) → OpenSide b x k i u w h →
      Interior b (x y) → Dom b k (x y) → ⟪x y, x h⟫_ℝ = 0 → Obstruction b x k

end SingleOrbit
