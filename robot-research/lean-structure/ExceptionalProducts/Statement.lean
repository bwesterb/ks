import EqualProducts.Main
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Sym.Sym2

/-!
# What failure of equal products costs: definitions  (math-model 050b)

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (the vectors `x v`, `v : V`, are a Kochen-Specker system: nonzero, on
different lines, no colouring), `IsSmallestKS x` (a system, and none with fewer rays exists).
From `EqualProducts` (math-model 050): `Interior b p` (all three coordinates in the frame `b` are nonzero),
`absProd b p q i = |pᵢ qᵢ|`, `TwoEqual b x` (condition (1) of 050), `ContainsCK b x` (the 31 rays of Conway and Kochen, up to a
signed permutation of the axes `b`), `co b p i = ⟪b i, p⟫` (coordinate `i`).

`b : OrthonormalBasis (Fin 3) ℝ E` is *any* orthonormal frame; its axes need not be rays of the system.
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type}

/-- The **split** of two rays: the smallest of the three products `|pᵢ qᵢ|` divided by the largest.  For orthogonal interior rays
the products in increasing order are `a M`, `(1-a) M`, `M` with `0 < a ≤ 1/2` (`split_spec`), and `a` is the split. -/
noncomputable def split (b : OrthonormalBasis (Fin 3) ℝ E) (p q : E) : ℝ :=
  min (min (absProd b p q 0) (absProd b p q 1)) (absProd b p q 2) /
    max (max (absProd b p q 0) (absProd b p q 1)) (absProd b p q 2)

/-- The **exceptional values** `a₁, …, aₖ`: the splits `≠ 1/2` of the orthogonal pairs of interior rays of the system (all such
pairs, in a base or not).  `k = (Exc b x).ncard`. -/
def Exc (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : Set ℝ :=
  {a | a ≠ 1 / 2 ∧ ∃ v w, Interior b (x v) ∧ Interior b (x w) ∧ ⟪x v, x w⟫_ℝ = 0 ∧ a = split b (x v) (x w)}

/-- **Relation (1)**: integers `p a`, `q a` (`a` exceptional) and `s` with `∏ a^(p a) (1-a)^(q a) = 2^s` and
`s + ∑ (p a + q a) ≠ 0`, so that the relation fails when every `a` is replaced by `1/2`. -/
def Relation (A : Set ℝ) : Prop :=
  ∃ (hA : A.Finite) (p q : ℝ → ℤ) (s : ℤ),
    ∏ a ∈ hA.toFinset, a ^ p a * (1 - a) ^ q a = 2 ^ s ∧ s + ∑ a ∈ hA.toFinset, (p a + q a) ≠ 0

/-- **The homogeneous system** `M H = 0` (section 3), without choosing rows: numbers `H v i`, one for each coordinate of each ray,
such that for two orthogonal rays `H v i + H w i` is the same for all positions `i` with `(x v)ᵢ (x w)ᵢ ≠ 0`. -/
def Homog (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) (H : V → Fin 3 → ℝ) : Prop :=
  ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∀ i j, co b (x v) i * co b (x w) i ≠ 0 → co b (x v) j * co b (x w) j ≠ 0 →
    H v i + H w i = H v j + H w j

/-- What section 3 uses of a system of minimum cardinality (`stiff_of_smallest`): every ray has three neighbours, and no map to
nonzero vectors that keeps the right angles puts two rays on one line. -/
structure Stiff (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  third : ∀ v a b, ∃ u, ⟪x v, x u⟫_ℝ = 0 ∧ u ≠ a ∧ u ≠ b
  noCollapse : ∀ y : V → E, (∀ v, y v ≠ 0) → (∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) →
    ∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v

/-- Two systems with the same labels have the same **pattern** in the frame `b`: the same signs and zeros of the coordinates, the
same right angles, and for every right angle the same order of the three products (so the same exceptional pairs, with the same
position of the smallest product). -/
structure SamePattern (b : OrthonormalBasis (Fin 3) ℝ E) (x y : V → E) : Prop where
  sign : ∀ v i, SignType.sign (co b (x v) i) = SignType.sign (co b (y v) i)
  orth : ∀ v w, ⟪x v, x w⟫_ℝ = 0 ↔ ⟪y v, y w⟫_ℝ = 0
  order : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ∀ i j,
    (absProd b (x v) (x w) i < absProd b (x v) (x w) j ↔ absProd b (y v) (y w) i < absProd b (y v) (y w) j)

/-- The same rays: `y v` on the line of `x v` for each `v`. -/
def SameRays (x y : V → E) : Prop := ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v

/-- The graph of right angles between the interior rays. -/
def interiorGraph (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : SimpleGraph {v // Interior b (x v)} where
  Adj v w := v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Exceptions outside the bases  (math-model 050c) -/

/-- `|p₀q₀|`, `|p₁q₁|`, `|p₂q₂|` are not all different. -/
def EqualPair (b : OrthonormalBasis (Fin 3) ℝ E) (p q : E) : Prop :=
  absProd b p q 0 = absProd b p q 1 ∨ absProd b p q 0 = absProd b p q 2 ∨ absProd b p q 1 = absProd b p q 2

/-- **The hypothesis of 050c**: equal products for every two orthogonal interior rays that lie in a base of the system (`u` is the
third ray of the base).  Nothing is asked of the other right angles. -/
def EqualInBases (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : Prop :=
  ∀ v w u, Interior b (x v) → Interior b (x w) → ⟪x v, x w⟫_ℝ = 0 → ⟪x v, x u⟫_ℝ = 0 → ⟪x w, x u⟫_ℝ = 0 → EqualPair b (x v) (x w)

/-- An **exceptional** right angle: two orthogonal interior rays with three different products. -/
def Exceptional (b : OrthonormalBasis (Fin 3) ℝ E) (p q : E) : Prop :=
  Interior b p ∧ Interior b q ∧ ⟪p, q⟫_ℝ = 0 ∧ ¬EqualPair b p q

/-- A **standard** ray: all ratios of nonzero coordinates are, in absolute value, in `D = {2^(m/2) : m ∈ ℤ}`. -/
def Standard (b : OrthonormalBasis (Fin 3) ℝ E) (p : E) : Prop :=
  ∀ i j, co b p i ≠ 0 → co b p j ≠ 0 → ∃ m : ℤ, |co b p i| / |co b p j| = 2 ^ ((m : ℝ) / 2)

/-- The graph on the rays that are not standard: the right angles that are not exceptional. -/
def outGraph (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : SimpleGraph {v // ¬Standard b (x v)} where
  Adj v w := v ≠ w ∧ ⟪x v, x w⟫_ℝ = 0 ∧ ¬Exceptional b (x v) (x w)
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2.1, fun e => h.2.2 ⟨e.2.1, e.1, h.2.1, fun q => e.2.2.2 (by
    unfold EqualPair absProd at q ⊢; simpa only [mul_comm] using q)⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The components of section 2. -/
abbrev Comp (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) := (outGraph b x).ConnectedComponent

/-- The exceptional right angles, as unordered pairs. -/
def excEdges (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) : Set (Sym2 V) := {e | ∃ v w, e = s(v, w) ∧ Exceptional b (x v) (x w)}

/-- The pair `e` has an endpoint in a component of the collection `W`. -/
def Touches (b : OrthonormalBasis (Fin 3) ℝ E) (x : V → E) (W : Set (Comp b x)) (e : Sym2 V) : Prop :=
  ∃ v ∈ e, ∃ h : ¬Standard b (x v), (outGraph b x).connectedComponentMk ⟨v, h⟩ ∈ W

/-- `p` has the shape `Xᵢ(u)`: absolute coordinates proportional to `u` at `i` and 1 at the two other positions, `u > 0`. -/
def IsX (b : OrthonormalBasis (Fin 3) ℝ E) (p : E) (i : Fin 3) (u : ℝ) : Prop :=
  0 < u ∧ ∃ c, 0 < c ∧ |co b p i| = u * c ∧ ∀ j, j ≠ i → |co b p j| = c

end ExceptionalProducts
