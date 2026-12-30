import NoFourfold.Statement
import TwoStars.Statement

/-!
# A threefold ray must share a base with a twofold ray: definitions and statements

Source: math-model 024 (`single-centre/024-isolated-threefold.md`).  Only definitions and statements (as `Prop`s).

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal), `GraphUncolourable G T`
(every set of vertices without two joined ones misses some `t ∈ T`) (`lean-rules`); `BowTies.IsRays x` (nonzero
vectors on different lines); and from `NoFourfold` (math-model 019), for a list `T` of bases:
* `through T v`: the listed bases that contain `v`;
* `Extra G T v u`: `v u` is a right angle and no listed base contains both.
-/

open scoped InnerProductSpace

namespace SharedMate

open Classical TriangleRules
open NoFourfold (through Extra)

/-- **Eleven bases on 29 rays**: `x` a family of different rays, `T` the list of *all* its orthogonal triples; there are
eleven, and they cover exactly 29 rays.  (There may be further rays in no base.) -/
structure IsEleven {V : Type} (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  full : ∀ t, t ∈ T ↔ (orthGraph x).IsNClique 3 t
  eleven : T.card = 11
  cover : (T.biUnion id).card = 29

/-- **Theorem (math-model 024).**  Eleven bases on 29 rays (all bases listed, all right angles count), no colouring, `v`
in three bases: some base that contains `v` contains another ray that lies in exactly two bases. -/
def SharedMateTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), IsEleven x T →
    GraphUncolourable (orthGraph x) T → ∀ v, (through T v).card = 3 →
    ∃ t ∈ T, v ∈ t ∧ ∃ u ∈ t, u ≠ v ∧ (through T u).card = 2

/-- **The configurations excluded by hand and by the finite count.**  The rays `z 0`, `z 1`, `z 2` (`v`, `x`, `y` of the
text) lie in 3, 2, 2 bases, every other ray in at most one, and `z 0` is in no base with `z 1` or `z 2`. -/
structure Conf {V : Type} (x : V → E) (T : Finset (Finset V)) (z : ℕ → V) : Prop where
  rays : BowTies.IsRays x
  full : ∀ t, t ∈ T ↔ (orthGraph x).IsNClique 3 t
  eleven : T.card = 11
  ne01 : z 0 ≠ z 1
  ne02 : z 0 ≠ z 2
  ne12 : z 1 ≠ z 2
  r0 : (through T (z 0)).card = 3
  r1 : (through T (z 1)).card = 2
  r2 : (through T (z 2)).card = 2
  one : ∀ u, u ≠ z 0 → u ≠ z 1 → u ≠ z 2 → (through T u).card ≤ 1
  apart1 : ∀ t ∈ T, z 0 ∈ t → z 1 ∉ t
  apart2 : ∀ t ∈ T, z 0 ∈ t → z 2 ∉ t

/-! ### The angular estimate -/

/-- `v` wins a listed base at the direction `p`: it is nearer to `p` than the other rays of that base. -/
def WinsAt {V : Type} (x : V → E) (T : Finset (Finset V)) (p : E) (v : V) : Prop :=
  NoFourfold.Wins T (fun w => TakeOver.share p (x w)) v

/-- **The event of `v`** (018, 017): `v` wins a listed base and is beaten by a ray that may beat it (`NoFourfold.Event`);
and a ray in one base counts only if no shared ray of its base wins a listed base. -/
def Kept {V : Type} (x : V → E) (T : Finset (Finset V)) (v : V) : Set E :=
  {p | p ∈ NoFourfold.Event (orthGraph x) T x v ∧
    (NoFourfold.Shared T v ∨ ∀ t ∈ T, v ∈ t → ∀ u ∈ t, NoFourfold.Shared T u → ¬WinsAt x T p u)}

/-- The number of extra neighbours of `v` among the covered rays. -/
noncomputable def deg {V : Type} (x : V → E) (T : Finset (Finset V)) (v : V) : ℕ :=
  ((T.biUnion id).filter (Extra (orthGraph x) T v)).card

/-- **The angular estimate of the text** ("The centre and its six leaves").  `x`, `y` in one base and `v` with exactly two
extra neighbours: the events of `v` and of its six mates have together a share of at most `F(3,2) - 0.0055` (the text has `0.006`; `0.0055` is enough) and the
allowances of the mates, where a mate with fewer than two extra neighbours has `0.0017` more for each missing one.
Proved in `Estimate.lean` (`wingEstimate`); it is stated here because `sharedMate_of` shows where it is used. -/
def WingEstimate : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)) (z : ℕ → V), Conf x T z →
    (∃ t ∈ T, z 1 ∈ t ∧ z 2 ∈ t) → deg x T (z 0) = 2 →
    PatternRule.dir.real (Kept x T (z 0)) + ∑ u ∈ ((through T (z 0)).biUnion id).erase (z 0), PatternRule.dir.real (Kept x T u) ≤
      0.0561595 - 0.0055 + ∑ u ∈ ((through T (z 0)).biUnion id).erase (z 0),
        (TwoStars.allow (deg x T u) + 0.0017 * ((2 - deg x T u : ℕ) : ℝ))

end SharedMate
