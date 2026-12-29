import TakeOver.Main

/-!
# The cap rule: definitions and statements

Only definitions and statements (as `Prop`s).  Proofs: `Main.lean` (the rule), `Areas.lean`,
`Lens.lean`, `Exact.lean` (the numbers), `Checker.lean` (certificates), `Order25.lean` (31 graphs),
`InsideCap.lean` (take-over inside a cap); controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`, `orthGraph x` (`lean-rules`); `Near p v`:
the line of `v` is less than 45 degrees from the line of `p`; `sh A`: the share of the sphere taken by
a cone `A`; `gap a b c`: the directions near none of `a, b, c`; `g = 3/√2 - 2` (`StarBases`);
`Indep G D` (no right angle in `D`), `Misses t D` (the base `t` fails for `D`), `capSet x p` (the rays
near `p`), `dir` (the uniform probability measure on directions), `IsPosition G x` (nonzero vectors,
joined vertices orthogonal; lines may coincide), `Charge` (a base and 0, 1 or 2 neighbours)
(`PatternRule`).
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace CapRule

open TriangleRules StarBases PatternRule

/-- The share of the cap of a ray (both sides): `c = 1 - 1/√2 = 0.2928…` -/
noncomputable def c : ℝ := 1 - 1 / √2

section Rule
variable {V : Type}

/-- **Condition (∗v)**: for every set `D` without two joined vertices that CONTAINS `v`, the weights
of the `t ∈ T` that miss `D` add up to at least 1.  (Weights may be negative, and may look at all
of `D`.) -/
def StarAt (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) (φ : Finset V → Set V → ℝ) : Prop :=
  ∀ D : Set V, Indep G D → v ∈ D → 1 ≤ ∑ t ∈ T with Misses t D, φ t D

/-- The average of `φ t` over the directions near `x v` at which `t` fails (0 at all others). -/
noncomputable def averageAt (x : V → E) (v : V) (φ : Finset V → Set V → ℝ) (t : Finset V) : ℝ :=
  ∫ p in {p | Near p (x v) ∧ Misses t (capSet x p)}, φ t (capSet x p) ∂dir

/-- The average of `φ t` over all directions at which `t` fails (0 at all others). -/
noncomputable def averageAll (x : V → E) (φ : Finset V → Set V → ℝ) (t : Finset V) : ℝ :=
  ∫ p in {p | Misses t (capSet x p)}, φ t (capSet x p) ∂dir

end Rule

/-- **The cap has share exactly `c`.** -/
def CapShare : Prop := ∀ v : E, v ≠ 0 → dir.real {p | Near p v} = c

/-- **Theorem R** (`rule_inside`), the pattern rule inside an event.  `A` is any property of sets of
rays, `F i` the event of the row `i`, with `P(F i) ≤ u i` and weight `y i ≥ 0`.  If for every
independent `D` with the property `A` the weights of the events that occur add up to at least 1, then
`P(A) ≤ ∑ y i * u i`; so `l ≤ ∑ y i * u i` for every lower bound `l` of `P(A)`. -/
def InsideRule : Prop :=
  ∀ {V ι : Type} [Finite V] (G : SimpleGraph V) (x : V → E) (A : Set (Set V)) (S : Finset ι)
    (F : ι → Set (Set V)) (y u : ι → ℝ) (l : ℝ), IsPosition G x → (∀ i ∈ S, 0 ≤ y i) →
    (∀ i ∈ S, dir.real {p | capSet x p ∈ F i} ≤ u i) → l ≤ dir.real {p | capSet x p ∈ A} →
    (∀ D, Indep G D → D ∈ A → 1 ≤ ∑ i ∈ S with D ∈ F i, y i) → l ≤ ∑ i ∈ S, y i * u i

/-- **Theorem C, the cap rule** (`cap_rule`): any finite graph with a position, any finite list of
sets of vertices, any vertex `v`, any weights with (∗v): the averages inside the cap of `v` add up to
at least `c`. -/
def CapRuleTheorem : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V)
    (φ : Finset V → Set V → ℝ), IsPosition G x → StarAt G T v φ → c ≤ ∑ t ∈ T, averageAt x v φ t

/-- The same for weights `≥ 0` and averages over the whole sphere (`cap_rule_all`). -/
def CapRuleAll : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V)
    (φ : Finset V → Set V → ℝ), IsPosition G x → (∀ t ∈ T, ∀ D, 0 ≤ φ t D) → StarAt G T v φ →
    c ≤ ∑ t ∈ T, averageAll x φ t

/-! ### Numbers -/

/-- `k` and `h` are upper bounds, for every base `z, x, y`, of the share of its gap
* within 45 degrees of a ray `f ⟂ z`: at most `k`;
* within 45 degrees of a ray `a ⟂ x` and of a ray `b ⟂ y`: at most `h`. -/
structure Numbers (k h : ℝ) : Prop where
  one : ∀ z x y f : E, z ≠ 0 → x ≠ 0 → y ≠ 0 → f ≠ 0 → ⟪z, x⟫_ℝ = 0 → ⟪z, y⟫_ℝ = 0 →
    ⟪x, y⟫_ℝ = 0 → ⟪f, z⟫_ℝ = 0 → sh (gap z x y ∩ cap f) ≤ k
  two : ∀ z x y a b : E, z ≠ 0 → x ≠ 0 → y ≠ 0 → a ≠ 0 → b ≠ 0 → ⟪z, x⟫_ℝ = 0 → ⟪z, y⟫_ℝ = 0 →
    ⟪x, y⟫_ℝ = 0 → ⟪a, x⟫_ℝ = 0 → ⟪b, y⟫_ℝ = 0 → sh (gap z x y ∩ cap a ∩ cap b) ≤ h

/-- The number that belongs to a charge. -/
noncomputable def num (k h : ℝ) {V : Type} : Seen V → ℝ
  | .all => g
  | .one _ => k
  | .two _ _ => h

/-- **The cap rule with three numbers** (`cap_charges`): charges (weights `≥ 0` on a failing base, on
a failing base with a given neighbour near `p`, or with two given neighbours at different rays) of
which at least 1 is paid at every independent set that contains `v`, cost at least `c`. -/
def CapCharges : Prop :=
  ∀ {V ι : Type} [Finite V] [Fintype ι] (G : SimpleGraph V) (v : V) (R : ι → Charge V) (k h : ℝ),
    Numbers k h → (∀ i, (R i).Fits G) →
    (∀ D : Set V, Indep G D → v ∈ D → 1 ≤ ∑ i, if (R i).Paid D then (R i).c else 0) →
    (∃ x : V → E, IsPosition G x) → c ≤ ∑ i, (R i).c * num k h (R i).seen

/-- `q θ`: the share of the directions near both of two rays at the angle `θ ≤ 90°`. -/
noncomputable def q (θ : ℝ) : ℝ :=
  1 - 2 / Real.pi * Real.arcsin (√2 * Real.sin (θ / 2)) -
    √2 / Real.pi * Real.arccos (Real.tan (θ / 2))

/-- `kx = c - 2 q(45°) = 0.05071…` -/
noncomputable def kx : ℝ := c - 2 * q (Real.pi / 4)

/-- **The share near two rays** (`lens`). -/
def LensTheorem : Prop := ∀ v w : E, v ≠ 0 → w ≠ 0 →
  sh (cap v ∩ cap w) = q (Real.arccos (|⟪v, w⟫_ℝ| / (‖v‖ * ‖w‖)))

/-- **The exact number** (`k_exact`): `kx` is the largest share of the gap of a base within 45
degrees of a ray orthogonal to one of its rays; it is attained. -/
def KTheorem : Prop :=
  IsGreatest {s : ℝ | ∃ z x y f : E, z ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ f ≠ 0 ∧ ⟪z, x⟫_ℝ = 0 ∧
    ⟪z, y⟫_ℝ = 0 ∧ ⟪x, y⟫_ℝ = 0 ∧ ⟪f, z⟫_ℝ = 0 ∧ s = sh (gap z x y ∩ cap f)} kx

end CapRule
