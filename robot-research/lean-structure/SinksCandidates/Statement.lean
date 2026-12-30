import ReflectedRepairs.Statement
import SharedOnce.Statement

/-!
# A private replacement in the two-candidate experiment: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046b (`winner-backup/046b-sinks-and-candidates.md`), by another model.

`x : V → E` gives the rays, vectors of Euclidean 3-space; `G` is a graph (joined = at a right angle), `T` a finite list of
bases, triangles of `G`.  From other libraries: `IsEmbedding G x` (nonzero vectors on different lines, joined ones orthogonal; `G`
need not contain all right angles), `GraphUncolourable G T` (every set of vertices without two joined ones misses some
`t ∈ T`), from `lean-rules`; `through T v` (the bases through `v`), `Covered T v` (in a base), `Shared T v` (in two or more: a
*centre*), `MayBeat G T v u` (a *blocker* `u` of `v`: joined, covered, and in no common base, or both centres), from `NoFourfold`;
`Flat T` (every ray in at most two bases), `extraGraph G T`, `numExtra G T` = **E** (the extra pairs), `numPairs T` = **W**
`= ∑ binomial(d(B), 2)`, `sharedIn T t` (the centres in `t`, `d(t)` is their number), `numShared T` = **w**, from `FlatBudget`;
`SharedOnce.numEnds G T` = **M** `= ∑ m` over the centres; `SharedOnce.room T` = **L**: the sum over the centres of 2 minus the larger number
of other centres in a base of it, that is `3 - max (d(B), d(C))`; `OddCycles.oddCycles T`: the odd cycles of
the incidence graph, their number is **o**.

From `ReflectedRepairs` (046): `ex G T v` = **m**, the number of extra neighbours; `priv T`, the private rays (covered, no
centre); `OfType T v a b` (a centre with `a` and `b` centre mates in its two bases), `cen T a b` = **c_ab**, `pOne G T` = **p₁** (private
rays with `m = 1`), `surplus G T` = **H** `= ∑ (m - 2)₊` over the private rays, `uplus a b m` = **U⁺**, `kk r a b` = **K_ab(r)**,
`RayCritical G T`.  Units: `10⁻⁷` of the sphere.
-/

open scoped InnerProductSpace

namespace SinksCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through MayBeat)
open FlatBudget (Flat numExtra numPairs numShared sharedIn)
open SharedOnce (numEnds room)
open OddCycles (oddCycles)
open ReflectedRepairs (ex priv OfType cen pOne surplus uplus kk RayCritical)

/-! ### 1. The orientation rule -/

/-- `v` is a sink for the arrows `A`: no arrow from `v` to a blocker of `v`. -/
def IsSink {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (A : V → V → Prop) (v : V) : Prop :=
  Covered T v ∧ ∀ u, MayBeat G T v u → ¬A v u

/-- **The orientation rule** (046b, section 2).  Give every pair of a ray and a blocker of it an arrow in at least one direction.  If there is no
colouring, some base has no sink.  For any graph, any list of cliques of any size, rays in any number of members. -/
def OrientationRule : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (A : V → V → Prop), (∀ t ∈ T, G.IsClique t) →
    (∀ v u, MayBeat G T v u → A v u ∨ A u v) → GraphUncolourable G T → ∃ t ∈ T, ∀ v ∈ t, ¬IsSink G T A v

/-! ### 2. The inequalities -/

/-- `p`: the private rays with an extra neighbour. -/
noncomputable def pActive {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : ℕ :=
  ((priv T).filter fun v => 1 ≤ ex G T v).card

/-- **Inequality (2)**, both estimates with the saving `48280` for each private ray with `m = 1`; `a v`, `b v` the type of the centre
`v`.  The terms with a minus sign are moved to the left. -/
def JointInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    ∀ a b : V → ℕ, (∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v) →
    25 * 10 ^ 7 + 25 * 145450 * numEnds G T + 25 * 2540 * surplus G T + 25 * 48280 * pOne G T ≤
      25 * 145450 * (2 * numExtra G T) +
      ∑ v with Shared T v, (17 * uplus (a v) (b v) (ex G T v) + 8 * (446582 * ex G T v + 122963 * (a v + b v))) +
      25 * 48530 * (oddCycles T).card

/-- **Inequality (1)**, the main inequality of 046b. -/
def MainInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    10 ^ 7 + 116381 * pActive G T + 116017 * surplus G T + 10 * cen T 0 0 + 5 * cen T 1 0 + 9008 * cen T 1 1 ≤
      416070 * numExtra G T + 299300 * numPairs T + 65092 * room T + 27361 * (oddCycles T).card

/-- (1) with what is proved: sets of rays of odd cycles in place of cycles, and `26177` in place of `27361`. -/
def MainInequalitySharper : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T →
    10 ^ 7 + 116381 * pActive G T + 116017 * surplus G T + 10 * cen T 0 0 + 5 * cen T 1 0 + 9008 * cen T 1 1 ≤
      416070 * numExtra G T + 299300 * numPairs T + 65092 * room T + 26177 * (OddCycles.oddRings T).card

/-- `Q(r) = ∑ K_ij(r) c_ij`. -/
noncomputable def qq {V : Type} [Fintype V] (T : Finset (Finset V)) (r : ℝ) : ℝ := kk r 0 0 * cen T 0 0 + kk r 1 0 * cen T 1 0 + kk r 1 1 * cen T 1 1 +
  kk r 2 0 * cen T 2 0 + kk r 2 1 * cen T 2 1 + kk r 2 2 * cen T 2 2

/-- **The two families of section 4**, for ray-critical systems; for all `s`, `t`, `r` in the intervals, not only at their ends. -/
def SearchInequalities : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → RayCritical G T → ∀ r : ℝ, 0 ≤ r → r ≤ 71000 →
    (∀ t : ℝ, -129284 ≤ t → t ≤ 71000 → 10 ^ 7 ≤ 2 * (155524 + t) * numExtra G T - 2 * t * (priv T).card +
      (r - t) * numEnds G T + qq T r) ∧
    (∀ t : ℝ, -2540 ≤ t → t ≤ 48280 → 25 * 10 ^ 7 ≤ 50 * (145450 + t) * numExtra G T - 50 * t * (priv T).card +
      17 * qq T r + 16 * 122963 * numPairs T + 25 * 48530 * (oddCycles T).card +
      (17 * (155524 + r) + 8 * 446582 - 25 * (145450 + t)) * numEnds G T)

/-! ### 3. The graph of bases -/

/-- The centres both of whose bases lie in `S`: the edges inside `S` of the graph of bases. -/
noncomputable def inner {V : Type} [Fintype V] (T S : Finset (Finset V)) : Finset V :=
  Finset.univ.filter fun v => Shared T v ∧ through T v ⊆ S

/-- **(6)** and the two impossible subgraphs: `v` bases with `e` centres inside have `4e² ≤ v²(v-1)`; `(8, 10)` and `(9, 12)` are impossible. -/
def FewCentres : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T S : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → S ⊆ T →
    4 * (inner T S).card ^ 2 ≤ S.card ^ 2 * (S.card - 1) ∧ ¬(S.card = 8 ∧ (inner T S).card = 10) ∧ ¬(S.card = 9 ∧ (inner T S).card = 12)

/-- **At most eight odd rings** with at most 13 centres; the text states this for odd cycles, here sets of rays of odd cycles. -/
def EightRings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
    Flat T → numShared T ≤ 13 → (OddCycles.oddRings T).card ≤ 8

/-! ### 4. The theorem -/

/-- **The theorem of 046b.**  `n` different rays covered by `T` bases, each ray in one or two of them, no colouring, and every private
ray in an extra pair.  Lower bounds for the number of extra pairs.  `V` may contain further rays, `G` may miss right angles. -/
def TheTable : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → (∀ v ∈ priv T, 1 ≤ ex G T v) →
    let n := (T.biUnion id).card
    (n = 29 → T.card = 12 → 24 ≤ numExtra G T) ∧ (n = 29 → T.card = 13 → 19 ≤ numExtra G T) ∧
    (n = 29 → T.card = 14 → 13 ≤ numExtra G T) ∧ (n = 30 → T.card = 12 → 26 ≤ numExtra G T) ∧
    (n = 30 → T.card = 13 → 21 ≤ numExtra G T) ∧ (n = 30 → T.card = 14 → 15 ≤ numExtra G T)

/-- The same for ray-critical systems: there every private ray lies in an extra pair. -/
def TheTableCritical : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → Flat T → GraphUncolourable G T → RayCritical G T →
    let n := (T.biUnion id).card
    (n = 29 → T.card = 12 → 24 ≤ numExtra G T) ∧ (n = 29 → T.card = 13 → 19 ≤ numExtra G T) ∧
    (n = 29 → T.card = 14 → 13 ≤ numExtra G T) ∧ (n = 30 → T.card = 12 → 26 ≤ numExtra G T) ∧
    (n = 30 → T.card = 13 → 21 ≤ numExtra G T) ∧ (n = 30 → T.card = 14 → 15 ≤ numExtra G T)

/-! ### 5. The estimate on the sphere -/

/-- Neither `p` nor its mirror image in the plane orthogonal to `a` has `v` above `z`. -/
def Blocked (a v z : E) : Set E :=
  {p | ¬TakeOver.share p z < TakeOver.share p v ∧ ¬TakeOver.share (StarBases.refl a p) z < TakeOver.share (StarBases.refl a p) v}

/-- **Estimate (5)** of 046b with `17000` in place of `16000`, and the split at `θ = π/10`.  `x, v, w` a base (unit vectors), `z` the only extra
neighbour of `v`; `d = A - L` as in 046.  Either `L ≤ 101200` and the pairs `(v, mate)`, `z` are candidates together with
probability at least `0.07252`, or `J₁ ≤ 2d + 17000`. -/
def MirrorEstimate : Prop :=
  ∀ x v w z : E, Polygon.Frame x v w → ‖z‖ = 1 → ⟪v, z⟫_ℝ = 0 →
    (155524 - 101200 ≤ ReflectedRepairs.dd x v w z ∧
      0.07252 ≤ PatternRule.dir.real {p | TwoAverages.Cand p v ∧ (TwoAverages.Cand p x ∨ TwoAverages.Cand p w) ∧ TwoAverages.Cand p z}) ∨
    10 ^ 7 * PatternRule.dir.real
      ({p | (TakeOver.share p v < TakeOver.share p x ∧ TakeOver.share p w < TakeOver.share p x) ∧ 2 * TakeOver.share p x ≤ ‖p‖ ^ 2} ∩ Blocked x v z) ≤
        2 * ReflectedRepairs.dd x v w z + 17000

end SinksCandidates
