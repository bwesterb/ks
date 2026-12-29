import StarBases.Triangle
import Smallest.Reduction

/-!
# The pattern rule: definitions and statements

Only definitions and statements (as `Prop`s).  Proofs: `Main.lean` (plain form), `Pairs.lean`
(certificates), `General.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`, `orthGraph x` (`lean-rules`);
`Near p v`: the line of `v` is less than 45 degrees from the line of `p` (`StarBases/Caps.lean`);
`ballMeasure`: Lebesgue measure on the unit ball (`lean-ten-bases`).

A *weight* is a function `φ t Y` of a base `t` and a set `Y` of rays (its *pattern*).
-/

open MeasureTheory
open scoped InnerProductSpace Classical

namespace PatternRule

open TriangleRules StarBases

/-! ### 1. The rule -/

section Rule
variable {V : Type}

/-- `D` contains no two joined vertices ("no right angle"). -/
def Indep (G : SimpleGraph V) (D : Set V) : Prop := ∀ v ∈ D, ∀ w ∈ D, ¬G.Adj v w

/-- `t` contains no vertex of `D` ("the base `t` fails for `D`"). -/
def Misses (t : Finset V) (D : Set V) : Prop := ∀ v ∈ t, v ∉ D

/-- `N(t)`: the vertices outside `t` joined to a vertex of `t`. -/
def outside (G : SimpleGraph V) (t : Finset V) : Set V := {v | v ∉ t ∧ ∃ a ∈ t, G.Adj a v}

/-- **Condition (∗)**: for every set `D` without two joined vertices, the weights
`φ t (D ∩ N(t))` of the `t ∈ T` that miss `D` add up to at least 1.  (Weights may be negative.) -/
def Star (G : SimpleGraph V) (T : Finset (Finset V)) (φ : Finset V → Set V → ℝ) : Prop :=
  ∀ D : Set V, Indep G D → 1 ≤ ∑ t ∈ T with Misses t D, φ t (D ∩ outside G t)

/-- The rays less than 45 degrees from the direction `p`. -/
def capSet (x : V → E) (p : E) : Set V := {v | Near p (x v)}

/-- The uniform probability measure on directions: Lebesgue measure on the unit ball, divided by
`4π/3`.  All sets measured here are cones, so this is the share of the sphere. -/
noncomputable def dir : Measure E := (ENNReal.ofReal (4 / 3 * Real.pi))⁻¹ • TenBases.ballMeasure

/-- `A(t)`: the average of `φ t (rays of N(t) near p)` over all directions `p`, where a `p` at which
`t` does not fail counts as 0. -/
noncomputable def average (G : SimpleGraph V) (x : V → E) (φ : Finset V → Set V → ℝ)
    (t : Finset V) : ℝ :=
  ∫ p in {p | Misses t (capSet x p)}, φ t (capSet x p ∩ outside G t) ∂dir

/-- `x` is a position of the graph `G`: nonzero vectors, joined vertices orthogonal.  Different
vertices may lie on the same line, and vertices that are not joined may be orthogonal. -/
structure IsPosition (G : SimpleGraph V) (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

end Rule

/-- **Pattern rule for systems** (`pattern_rule`): in a Kochen-Specker system, for all weights
with (∗), the averages of the bases are together at least 1. -/
def SystemRule : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (φ : Finset V → Set V → ℝ), IsKS x →
    Star (orthGraph x) ((orthGraph x).cliqueFinset 3) φ →
    1 ≤ ∑ t ∈ (orthGraph x).cliqueFinset 3, average (orthGraph x) x φ t

/-- **Pattern rule for graphs** (`pattern_rule_graph`): the same for every position of a graph `G`
and any finite list `T` of sets of vertices. -/
def GraphRule : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E)
    (φ : Finset V → Set V → ℝ), IsPosition G x → Star G T φ → 1 ≤ ∑ t ∈ T, average G x φ t

/-! ### 2. More right angles -/

section Mono
variable {V : Type}

/-- `x` respects the right angles of `G` among the vertices of `t` and `N(t)`. -/
structure IsLocalPosition (G : SimpleGraph V) (t : Finset V) (x : V → E) : Prop where
  ne_zero : ∀ v, (v ∈ t ∨ v ∈ outside G t) → x v ≠ 0
  orth : ∀ v w, (v ∈ t ∨ v ∈ outside G t) → (w ∈ t ∨ w ∈ outside G t) → G.Adj v w →
    ⟪x v, x w⟫_ℝ = 0

/-- The weights `φ` exclude `G`: (∗) holds, and there are numbers `z t` with sum less than 1 that
bound the average of each `t` over all positions of `t` and `N(t)` alone. -/
def Excludes (G : SimpleGraph V) (T : Finset (Finset V)) (φ : Finset V → Set V → ℝ) : Prop :=
  Star G T φ ∧ ∃ z : Finset V → ℝ, ∑ t ∈ T, z t < 1 ∧
    ∀ t ∈ T, ∀ x : V → E, IsLocalPosition G t x → average G x φ t ≤ z t

end Mono

/-- **Exclusion** (`excluded`): a graph excluded by some weights has no position. -/
def Excluded : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V))
    (φ : Finset V → Set V → ℝ), Excludes G T φ → ¬∃ x : V → E, IsPosition G x

/-- **Monotonicity** (`more_right_angles`): weights that exclude `G` exclude every graph with more
right angles on the same rays; new triples may be listed and get weight 0. -/
def MoreRightAngles : Prop :=
  ∀ {V : Type} [Fintype V] (G G' : SimpleGraph V) (T T' : Finset (Finset V))
    (φ : Finset V → Set V → ℝ), G ≤ G' → T ⊆ T' → Excludes G T φ →
    Excludes G' T' fun t Y => if t ∈ T then φ t (Y ∩ outside G t) else 0

/-! ### 3. Weights on pairs of angles -/

/-- The three axes. -/
noncomputable def ax (i : Fin 3) : E := EuclideanSpace.single i 1

/-- The line at the angle `s` in the plane orthogonal to the axis `a`:
`cos s · e(a+1) + sin s · e(a+2)`, indices mod 3. -/
noncomputable def ln (a : Fin 3) (s : ℝ) : E := Real.cos s • ax (a + 1) + Real.sin s • ax (a + 2)

/-- The gap of the axes. -/
def axGap : Set E := {p | ∀ i, ¬Near p (ax i)}

/-- The integral of a term: `ψ` looks at the lines at the angles `s₁`, `s₁ + 90°` for the axis `a₁`
and `s₂`, `s₂ + 90°` for the axis `a₂`; `true` means less than 45 degrees from `p`. -/
noncomputable def J (ψ : Bool → Bool → Bool → Bool → ℝ) (a₁ a₂ : Fin 3) (s₁ s₂ : ℝ) : ℝ :=
  ∫ p in axGap, ψ (decide (Near p (ln a₁ s₁))) (decide (Near p (ln a₁ (s₁ + Real.pi / 2))))
    (decide (Near p (ln a₂ s₂))) (decide (Near p (ln a₂ (s₂ + Real.pi / 2)))) ∂dir

/-- A term of a certificate: a base with an order of its rays, two axes `a₁`, `a₂` (numbers of rays
of the base, perhaps equal), for each axis a neighbour `v` and perhaps a second one `w`, and a
table `ψ`. -/
structure Term (V : Type) where
  base : Fin 3 → V
  a₁ : Fin 3
  a₂ : Fin 3
  v₁ : V
  w₁ : Option V
  v₂ : V
  w₂ : Option V
  ψ : Bool → Bool → Bool → Bool → ℝ

section Terms
variable {V : Type}

/-- The term describes right angles of `G`: `base` is a triangle, `v` is joined to its ray of the
base, `w` (if there is one) to that ray and to `v`.  If there is no `w`, `ψ` ignores its entry. -/
structure Term.Fits (G : SimpleGraph V) (r : Term V) : Prop where
  base : ∀ i j, i ≠ j → G.Adj (r.base i) (r.base j)
  v₁ : G.Adj (r.base r.a₁) r.v₁
  w₁ : ∀ w, r.w₁ = some w → G.Adj (r.base r.a₁) w ∧ G.Adj r.v₁ w
  v₂ : G.Adj (r.base r.a₂) r.v₂
  w₂ : ∀ w, r.w₂ = some w → G.Adj (r.base r.a₂) w ∧ G.Adj r.v₂ w
  none₁ : r.w₁ = none → ∀ i j k l, r.ψ i j k l = r.ψ i false k l
  none₂ : r.w₂ = none → ∀ i j k l, r.ψ i j k l = r.ψ i j k false

/-- The value of a term at `D`: 0 if `D` meets the base, else `ψ` of the pattern. -/
noncomputable def Term.value (r : Term V) (D : Set V) : ℝ :=
  if ∀ i, r.base i ∉ D then
    r.ψ (decide (r.v₁ ∈ D)) (decide (∃ w, r.w₁ = some w ∧ w ∈ D))
      (decide (r.v₂ ∈ D)) (decide (∃ w, r.w₂ = some w ∧ w ∈ D))
  else 0

/-- Condition (∗) for a family of terms. -/
def Covers {ι : Type} [Fintype ι] (G : SimpleGraph V) (R : ι → Term V) : Prop :=
  ∀ D : Set V, Indep G D → 1 ≤ ∑ r, (R r).value D

end Terms

/-- **Certificate theorem** (`certificate`).  Terms that fit `G` and satisfy (∗), and numbers `z r`
with sum less than 1 such that the integral of the term `r` is at most `z r`
* for `0 ≤ s₁, s₂ ≤ 90°` if its two axes are different,
* for `0 ≤ s₁ ≤ 90°`, `0 ≤ s₂ ≤ 180°` if they are equal:
then no nonzero vectors have all the right angles of `G`, not even if some lie on the same line. -/
def CertificateTheorem : Prop :=
  ∀ {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (R : ι → Term V) (z : ι → ℝ),
    (∀ r, (R r).Fits G) → Covers G R → ∑ r, z r < 1 →
    (∀ r, ∀ s₁ ∈ Set.Icc 0 (Real.pi / 2),
      ∀ s₂ ∈ Set.Icc 0 (if (R r).a₁ = (R r).a₂ then Real.pi else Real.pi / 2),
      J (R r).ψ (R r).a₁ (R r).a₂ s₁ s₂ ≤ z r) →
    ¬∃ x : V → E, IsPosition G x

/-! ### 4. Weights with three areas only -/

/-- What a charge looks at: nothing, one neighbour, or two neighbours of different rays. -/
inductive Seen (V : Type) where
  | all : Seen V
  | one (v : V) : Seen V
  | two (v w : V) : Seen V

/-- A charge `c` on the base `{p, q, r}`: it is paid when the base fails and the neighbours it
looks at are 1. -/
structure Charge (V : Type) where
  c : ℝ
  p : V
  q : V
  r : V
  seen : Seen V

section Charges
variable {V : Type}

/-- `{p, q, r}` is a triangle of `G`; `one v`: `v` is joined to `p`; `two v w`: `v` is joined to `p`
and `w` to `q`. -/
def Charge.Fits (G : SimpleGraph V) (k : Charge V) : Prop :=
  0 ≤ k.c ∧ G.Adj k.p k.q ∧ G.Adj k.p k.r ∧ G.Adj k.q k.r ∧
    match k.seen with
    | .all => True
    | .one v => G.Adj k.p v
    | .two v w => G.Adj k.p v ∧ G.Adj k.q w

/-- The charge is paid at `D`. -/
def Charge.Paid (k : Charge V) (D : Set V) : Prop :=
  k.p ∉ D ∧ k.q ∉ D ∧ k.r ∉ D ∧
    match k.seen with
    | .all => True
    | .one v => v ∈ D
    | .two v w => v ∈ D ∧ w ∈ D

/-- Upper bounds for the share of directions, proved in `StarBases`: a gap `g = 0.1213...`; the part
of a gap within 45 degrees of a line orthogonal to one of its rays, `kap < 0.05153`; the part
within 45 degrees of two lines, each orthogonal to another ray of the base, `g/4 = 0.0303...`. -/
noncomputable def Seen.area : Seen V → ℝ
  | .all => g
  | .one _ => kap
  | .two _ _ => g / 4

end Charges

/-- **Three areas** (`three_areas`).  Charges that fit `G` such that for every set `D` without two
joined vertices at least 1 is paid.  If the sum of `c · area` is less than 1, no nonzero vectors
have all the right angles of `G`, not even if some lie on the same line. -/
def ThreeAreas : Prop :=
  ∀ {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (R : ι → Charge V),
    (∀ i, (R i).Fits G) → (∀ D : Set V, Indep G D → 1 ≤ ∑ i, if (R i).Paid D then (R i).c else 0) →
    ∑ i, (R i).c * (R i).seen.area < 1 → ¬∃ x : V → E, IsPosition G x

end PatternRule
