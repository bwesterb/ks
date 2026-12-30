import Mates.Main

/-!
# Eleven bases on at least 29 rays: no ray lies in four of them.  Definitions and statements

Only definitions and statements (as `Prop`s).  Source: math-model 019 (`four-bases/019-no-four.md`), which
builds on 011.  Proofs: `Select.lean` (who beats whom), `Circle.lean` (the share of one ray),
`Numbers.lean`, `Count.lean` (extra right angles), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `GraphUncolourable G T` (every set of vertices without
two joined ones misses some `t ∈ T`) and `orthGraph x` (different rays, orthogonal) from `lean-rules`;
`IsRays x` (nonzero, on different lines; `BowTies`); `share p v = ⟪p, v⟫² / ‖v‖²` and `Position G x`
(joined vertices orthogonal; `TakeOver`); `dir`, the uniform probability measure on directions
(`PatternRule`); `Mates.f`, `Mates.Qstar` (areas of polygons around a ray).

`T` is always a finite list of finite sets of rays ("the listed bases").
-/

open scoped InnerProductSpace

namespace NoFourfold

open Classical TriangleRules
open TakeOver PatternRule

/-! ### 1. Winners -/

section Graph
variable {V : Type}

/-- `v` lies in a listed base. -/
def Covered (T : Finset (Finset V)) (v : V) : Prop := ∃ t ∈ T, v ∈ t

/-- `v` lies in two or more listed bases. -/
def Shared (T : Finset (Finset V)) (v : V) : Prop := ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ v ∈ s ∧ v ∈ t

/-- The listed bases through `v`. -/
noncomputable def through (T : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ T | v ∈ t}

/-- `v u` is an extra pair: joined, and in no common listed base. -/
def Extra (G : SimpleGraph V) (T : Finset (Finset V)) (v u : V) : Prop :=
  G.Adj v u ∧ ∀ t ∈ T, v ∈ t → u ∉ t

/-- `u` may beat `v`: it is covered and joined to `v`, and the pair is extra or both are shared. -/
def MayBeat (G : SimpleGraph V) (T : Finset (Finset V)) (v u : V) : Prop :=
  G.Adj v u ∧ Covered T u ∧ ((∀ t ∈ T, v ∈ t → u ∉ t) ∨ Shared T v ∧ Shared T u)

/-- The number of rays that may beat `v`. -/
noncomputable def beaters [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ :=
  (Finset.univ.filter (MayBeat G T v)).card

/-- `v` is a winner for the values `f`: the strongest ray of some listed base. -/
def Wins {α : Type*} [LT α] (T : Finset (Finset V)) (f : V → α) (v : V) : Prop :=
  ∃ t ∈ T, v ∈ t ∧ ∀ w ∈ t, w ≠ v → f w < f v

/-- `v` is a winner that is beaten by one of the rays that may beat it. -/
def Beaten {α : Type*} [LT α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α) (v : V) : Prop :=
  Wins T f v ∧ ∃ u, MayBeat G T v u ∧ f v < f u

/-- No ring of four: `a b c d` with `a ~ b ~ c ~ d ~ a` has `a = c` or `b = d`. -/
def NoSquare (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

end Graph

/-- The directions at which `v` is a winner that is beaten. -/
def Event {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (v : V) : Set H :=
  {p | Beaten G T (fun w => share p (x w)) v}

/-! ### 2. Bounds for the share of one event -/

/-- The bound of the text for a ray in `k` bases that `m` rays may beat, in closed form:
`F(k,m) = k/3 - (2k+m) f(πk/(2k+m))`, `f` = `Mates.f`.  `F_eq` in `Circle.lean`: this is the formula
`((2k+m) G(2k/(2k+m)) - 2k G(1))/2` of the text. -/
noncomputable def F (k m : ℕ) : ℝ :=
  k / 3 - (2 * k + m) * Mates.f (Real.pi * k / (2 * k + m))

/-- `G` of math-model 011 (angles in units of 90 degrees). -/
noncomputable def G (u : ℝ) : ℝ := 4 / Real.pi * Real.arcsin (Real.sin (Real.pi * u / 4) / √2)

/-- The bound for a ray in one base: `1/3` minus the smallest polygon. -/
noncomputable def P (d : ℕ) : ℝ := 1 / 3 - Mates.Qstar d

/-- The share of the double cap in which a ray at a right angle to the axis beats the axis on less than
the angle `w` to each side. -/
noncomputable def cap (w : ℝ) : ℝ := 1 - √(Real.cos w ^ 2 / (1 + Real.cos w ^ 2))

/-- Loss per beater at the parameter `w`: the share of the double cap in which a given beater wins. -/
noncomputable def lossBeater (w : ℝ) : ℝ := 2 * w / Real.pi * cap w - Mates.f (2 * w)

/-- Loss per base at the parameter `w`: a bound for the share outside the double cap in which the
axis wins a given base. -/
noncomputable def lossBase (w : ℝ) : ℝ := 1 / 3 - cap w + 2 * lossBeater w

/-! ### 3. Statements -/

/-- **Selection** (any graph, any list of nonempty cliques): if there is no colouring, some vertex
is a winner that is beaten, for every order `f` without ties between joined vertices. -/
def Selection : Prop :=
  ∀ {V : Type} {α : Type} [LinearOrder α] (G : SimpleGraph V) (T : Finset (Finset V)) (f : V → α),
    (∀ t ∈ T, t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w) → (∀ v w, G.Adj v w → f v ≠ f w) →
    GraphUncolourable G T → ∃ v, Beaten G T f v

/-- **Bounds for one ray** in space: `F(k,m)`; the affine bound for every parameter `w`; and `P(m)` for a
ray in one base.  `m` = number of rays that may beat `v`, `k` = number of bases through `v`. -/
def Bounds : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x → (∀ t ∈ T, G.IsNClique 3 t) → ∀ v, Covered T v →
    dir.real (Event G T x v) ≤ F (through T v).card (beaters G T v) ∧
    (∀ w, 0 < w → w < Real.pi / 2 → dir.real (Event G T x v) ≤
      (through T v).card * lossBase w + beaters G T v * lossBeater w) ∧
    (¬Shared T v → dir.real (Event G T x v) ≤ P (beaters G T v))

/-- **Charging** in space: the bounds of all covered rays together are at least 1.  Any list of bases. -/
def Charging : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x → (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T →
    1 ≤ ∑ v with Covered T v, if Shared T v then F (through T v).card (beaters G T v)
      else P (beaters G T v)

/-- **The theorem (math-model 019).**  `x` a finite set of rays, `T` eleven triples of pairwise
orthogonal rays that cover at least 29 rays, and no set of rays without a right angle meets every
triple.  Then no ray lies in four or more of the triples.  There may be further bases, listed or
not, further rays and any number of further right angles. -/
def NoFourfoldTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    T.card = 11 → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → 29 ≤ (T.biUnion id).card →
    GraphUncolourable (orthGraph x) T → ∀ v, (through T v).card ≤ 3

end NoFourfold
