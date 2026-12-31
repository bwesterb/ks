import MarkedComparisons.Statement
import TwoThreefold.Statement

/-!
# Three threefold stars at twelve bases (math-model 056q): definitions and statements

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines without a colouring;
`orthGraph x`: the graph of ALL right angles; `Needed G v`: without the vertex `v` and the triangles through it the graph has a
colouring (`TwoThreefold.Twelve x`: `IsKS`, every ray needed, at most thirty rays, exactly twelve bases); `EndPrices.numBases G v`:
the number of bases (triangles) through `v`; `PatternRule.dir`: the uniform probability measure on directions;
`WeightedWinners.WLoss a b c Φ Θ r`: the event of a ray `a`, in the frame `a b c`: with bases whose mates are at the azimuths
`Φ i`, `Φ i + 90°` it wins one of them, and it loses to a blocker at an azimuth `Θ k` with the factor `r k`;
`TurnsHarmonic.F2 θ = cos² 2θ`, `js t = (7 + 35 t)/8`, `jc t = (-77 + 210 t + 35 t²)/64`; `MarkedComparisons.pen θ = (1 - √2 tan β)₊`,
`β` the angle to the nearer mate; `rew θ θ' = (1 - 2 |cos (θ - θ')|)₊`; `Pairing M`: disjoint pairs.
-/

open Classical TriangleRules

namespace ThreeStars

open TurnsHarmonic (F2 js jc Pairing)
open MarkedComparisons (pen rew)

/-- **The cost of a centre in three bases**, scale `10⁷`, transfers included (section 5).  The ray is `a`; the mates in its three bases
are at the azimuths `φ i`, `φ i + 90°`; the extra neighbours, `m` private rays, are at the azimuths `θ i` and are compared with
the factor `1/1.05`.  Three sharing terms, three contact terms and the least of three penalties for each extra neighbour, 43400 for each
extra neighbour; `M` is a set of disjoint pairs of extra neighbours. -/
noncomputable def centreCost {m : ℕ} (a b c : E) (φ : Fin 3 → ℝ) (θ : Fin m → ℝ) (M : Finset (Fin m × Fin m)) : ℝ :=
  10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c φ θ fun _ => 1 / (21 / 20))
    + 3000 * (js (F2 (φ 1 - φ 0)) + js (F2 (φ 2 - φ 0)) + js (F2 (φ 2 - φ 1)))
    + ∑ i, (43400 + 18000 * min (pen (θ i - φ 0)) (min (pen (θ i - φ 1)) (pen (θ i - φ 2)))
        + 3000 * (jc (F2 (θ i - φ 0)) + jc (F2 (θ i - φ 1)) + jc (F2 (θ i - φ 2))))
    - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)

/-- The cost of a centre with `m` private extra neighbours is at most `cap`, for all positions. -/
def CentreBound (m : ℕ) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ (φ : Fin 3 → ℝ) (θ : Fin m → ℝ), ∃ M, Pairing M ∧ centreCost a b c φ θ M ≤ cap

/-- **What `threefold.cpp` checks** for `m` and `cap`: the bound for the positions with the phases `0 ≤ α ≤ β - α ≤ 90° - β` of the
mates and the azimuths `0 ≤ θ 0 ≤ 90°`, `θ 0 ≤ θ 1 ≤ ... ≤ 180°` of the extra neighbours. -/
def CheckedBound (m : ℕ) (cap : ℝ) : Prop :=
  ∀ a b c : E, Polygon.Frame a b c → ∀ (α β : ℝ) (θ : Fin m → ℝ), 0 ≤ α → α ≤ β - α → β - α ≤ Real.pi / 2 - β →
    Monotone θ → (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) → (∀ i : Fin m, (i : ℕ) = 0 → θ i ≤ Real.pi / 2) →
    ∃ M, Pairing M ∧ centreCost a b c ![0, α, β] θ M ≤ cap

/-- **The two rows of `threefold.cpp`** (section 5: 70006 and 334748 boxes): the only hypothesis that belongs to 056q itself. -/
structure CentreTable : Prop where
  two : CheckedBound 2 530000
  three : CheckedBound 3 715000

/-- **The theorem of 056q**: a ray-critical uncolourable family of exactly thirty rays with exactly twelve bases has at most two
rays in three bases. -/
def AtMostTwo : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), TwoThreefold.Twelve x → Fintype.card V = 30 →
    (Finset.univ.filter fun v => EndPrices.numBases (orthGraph x) v = 3).card ≤ 2

end ThreeStars
