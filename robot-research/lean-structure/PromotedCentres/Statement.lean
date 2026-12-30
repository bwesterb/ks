import WeightedWinners.Statement

/-!
# Changing who wins at the shared rays: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 043
(`winner-promotion/043-promoting-the-centres.md`), by another model.  Proofs: `Select.lean` (the winner rule),
`Cost.lean`, `Total.lean` (costs and counting), `Table.lean` (projections), `Arch.lean` to `Angular.lean` (areas),
`Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `GraphUncolourable G T` (every set of
vertices without two joined ones misses some `t ∈ T`); `TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`, the squared *strength*
of the ray `v` at the direction `p`; `TakeOver.Position G x`: nonzero vectors, joined vertices orthogonal;
`PatternRule.dir`: the uniform probability measure on directions; `Polygon.Frame a b c`: orthonormal;
`Mates.at' b c θ = cos θ b + sin θ c`; `SharedWinner.Shared T v`: `v` is in two bases of `T` or more;
`WeightedWinners.Sys G x`: four bow-ties and three loose bases on 29 rays, no colouring;
`ThreeLoose.Pieces x L W`; `ThreeLoose.numExtra G`: the number of right angles in no base.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace PromotedCentres

open TakeOver (share Position)
open SharedWinner (Shared)
open ThreeLoose (numExtra Pieces)
open Polygon (Frame)
open Mates (at')
open WeightedWinners (Sys)

/-! ### 1. The winner rule with two separate weights -/

section
variable {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **`v` wins the base `t` with the weights `ρ`**: `ρ v |cos (p, v)|` is larger than for the other rays of `t`. -/
def WinsW (ρ : V → ℝ) (x : V → H) (p : H) (t : Finset V) (v : V) : Prop :=
  v ∈ t ∧ ∀ w ∈ t, w ≠ v → ρ w ^ 2 * share p (x w) < ρ v ^ 2 * share p (x v)

/-- **Pairs in which one ray may be charged**: joined, and in no common base or both shared.  If no base has two
shared rays, these are the extra pairs. -/
def Rival (G : SimpleGraph V) (T : Finset (Finset V)) (v u : V) : Prop :=
  G.Adj v u ∧ ∀ t ∈ T, v ∈ t → u ∈ t → Shared T v ∧ Shared T u

/-- **The event of `v`**: `v` wins some base with the weights `ρ`, and is weaker than some rival `u` with the
weights `ω`: `ω v u |cos (p, v)| < ω u v |cos (p, u)|`.  The two families of weights have nothing to do with each
other. -/
def Charged (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (ρ : V → ℝ) (ω : V → V → ℝ) (v : V) : Set H :=
  {p | (∃ t ∈ T, WinsW ρ x p t v) ∧ ∃ u, Rival G T v u ∧ ω v u ^ 2 * share p (x v) < ω u v ^ 2 * share p (x u)}

end

/-- **The winner rule** (043, section 1), general form: any dimension, bases of any sizes, any number of them, any
number of shared rays in a base, any positive weights.  Almost every direction lies in the event of some ray. -/
def WinnerRule : Prop :=
  ∀ {V : Type} [Finite V] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → H) (ρ : V → ℝ)
    (ω : V → V → ℝ), (∀ v, 0 < ρ v) → (∀ v u, 0 < ω v u) → Position G x → GraphUncolourable G T →
    (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → ∀ᵐ p ∂(volume : Measure H), ∃ v, p ∈ Charged G T x ρ ω v

/-- **Inequality (1) of 043**, in 3-space: the probabilities add up to at least 1. -/
def WinnerSum : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (ρ : V → ℝ) (ω : V → V → ℝ),
    (∀ v, 0 < ρ v) → (∀ v u, 0 < ω v u) → Position G x → GraphUncolourable G T →
    (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → 1 ≤ ∑ v, PatternRule.dir.real (Charged G T x ρ ω v)

/-! ### 2. The angular allowances -/

/-- The event of a ray `a` in a frame `a b c`.  Its bases have their mates at the azimuths `Φ i`, `Φ i + 90°`, and `a`
wins if it is stronger than `ρ` times the first and `σ` times the second.  Blockers at the azimuths `Θ k`, with their
strengths multiplied by `s k`. -/
def Loss {ι κ : Type*} (a b c : E) (ρ σ : ℝ) (Φ : ι → ℝ) (Θ : κ → ℝ) (s : κ → ℝ) : Set E :=
  {p | (∃ i, ρ ^ 2 * ⟪p, at' b c (Φ i)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
      σ ^ 2 * ⟪p, at' b c (Φ i + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪p, a⟫_ℝ ^ 2 < s k ^ 2 * ⟪p, at' b c (Θ k)⟫_ℝ ^ 2}

/-- **The angular allowances** for `r = 189/200`, `λ = 219/200`, unit `10⁻⁸`.  A wing has its centre at azimuth 0. -/
structure Angular : Prop where
  /-- A wing, one ordinary blocker, with the penalty (2): `W = 1312090`. -/
  wing : ∀ {a b c : E}, Frame a b c → ∀ θ, 0 ≤ θ → θ ≤ Real.pi / 2 →
    PatternRule.dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 1) ≤
      (1312090 - 2000000 * (Real.cos θ ^ 2 - 438 / 1000) ^ 2) / 10 ^ 8
  /-- A wing, one centre as blocker, with the penalty (2): `S = 2155910`. -/
  wingC : ∀ {a b c : E}, Frame a b c → ∀ θ, 0 ≤ θ → θ ≤ Real.pi / 2 →
    PatternRule.dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 219 / 200) ≤
      (2155910 - 2000000 * (Real.cos θ ^ 2 - 413 / 1000) ^ 2) / 10 ^ 8
  /-- A loose ray, one centre as blocker: `L = 2462420`. -/
  looseC : ∀ {a b c : E}, Frame a b c → ∀ θ, 0 ≤ θ → θ ≤ Real.pi / 2 →
    PatternRule.dir.real (Loss a b c 1 1 (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => 219 / 200) ≤
      2462420 / 10 ^ 8
  /-- A wing, two ordinary blockers in one quarter: `P = 1507310`. -/
  wing2 : ∀ {a b c : E}, Frame a b c → ∀ Θ : Fin 2 → ℝ, (∀ k, 0 ≤ Θ k ∧ Θ k ≤ Real.pi / 2) →
    PatternRule.dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) Θ fun _ => 1) ≤ 1507310 / 10 ^ 8
  /-- A wing, a centre and two ordinary blockers in different quarters: `P + S`. -/
  wing3 : ∀ {a b c : E}, Frame a b c → ∀ Θ : Fin 3 → ℝ, 0 ≤ Θ 0 → Θ 0 ≤ Real.pi / 2 → 0 ≤ Θ 1 → Θ 1 ≤ Real.pi / 2 →
    Real.pi / 2 ≤ Θ 2 → Θ 2 ≤ Real.pi →
    PatternRule.dir.real (Loss a b c (200 / 189) 1 (fun _ : Fin 1 => 0) Θ ![219 / 200, 1, 1]) ≤ 3663220 / 10 ^ 8
  /-- The same for a loose ray: `A + B + L`. -/
  loose3 : ∀ {a b c : E}, Frame a b c → ∀ Θ : Fin 3 → ℝ, 0 ≤ Θ 0 → Θ 0 ≤ Real.pi / 2 → 0 ≤ Θ 1 → Θ 1 ≤ Real.pi / 2 →
    Real.pi / 2 ≤ Θ 2 → Θ 2 ≤ Real.pi →
    PatternRule.dir.real (Loss a b c 1 1 (fun _ : Fin 1 => 0) Θ ![219 / 200, 1, 1]) ≤ 4280060 / 10 ^ 8
  /-- A centre with two private blockers; one of them, or a third one, replaced by a centre; three private ones.
  The last number is `4497330` in the text. -/
  centre2 : ∀ {a b c : E}, Frame a b c → ∀ (Φ : Fin 2 → ℝ) (Θ : Fin 2 → ℝ),
    PatternRule.dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ fun _ => 200 / 219) ≤ 3972300 / 10 ^ 8
  centre2C : ∀ {a b c : E}, Frame a b c → ∀ (Φ : Fin 2 → ℝ) (Θ : Fin 2 → ℝ),
    PatternRule.dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ ![200 / 219, 1]) ≤ 5096000 / 10 ^ 8
  centre3 : ∀ {a b c : E}, Frame a b c → ∀ (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ),
    PatternRule.dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ fun _ => 200 / 219) ≤ 4498750 / 10 ^ 8
  centre3C : ∀ {a b c : E}, Frame a b c → ∀ (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ),
    PatternRule.dir.real (Loss a b c (189 / 200) (189 / 200) Φ Θ ![200 / 219, 200 / 219, 1]) ≤ 5682100 / 10 ^ 8

/-! ### 3. The projection table -/

/-- The square for an ordinary blocker, unit `10⁻⁶`. -/
noncomputable def qW (a : ℝ) : ℝ := 10 ^ 6 * (a - 438 / 1000) ^ 2
/-- The square for a centre as blocker. -/
noncomputable def qC (a : ℝ) : ℝ := 10 ^ 6 * (a - 413 / 1000) ^ 2

/-- **The projection table** of 043, section 4, for all real numbers with the relations of the text.  `s, x` and `z, y`
belong to the two ends of one right angle: `(1 - s) (1 - x) = c`.  More than in the text: two ends of the same right
angle may be omitted. -/
structure Projection : Prop where
  /-- One arrow, one WW. -/
  one : ∀ s z : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ z → z ≤ 1 → 5500 ≤ qC ((1 - s) * (1 - z)) + (qW s + qW z)
  /-- One arrow, two WW; `f` lists the four squares, `i` is the omitted one. -/
  two : ∀ s z x y : ℝ, 0 ≤ s → 0 ≤ z → s + z ≤ 1 → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * (1 - s) = z → y * (1 - z) = s →
    ∀ f : Fin 4 → ℝ, f = ![qW s, qW x, qW z, qW y] →
      32400 ≤ qC (1 - s - z) + ∑ i, f i ∧ ∀ i, 10100 ≤ qC (1 - s - z) + (∑ i, f i - f i)
  /-- Three WW, up to two omitted. -/
  three : ∀ s z x y : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ z → z ≤ 1 → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    x * (1 - (1 - s) * z) = s → y * (1 - (1 - z) * s) = z →
    ∀ f : Fin 6 → ℝ, f = ![qW s, qW z, qW ((1 - s) * z), qW x, qW ((1 - z) * s), qW y] →
      95000 ≤ ∑ i, f i ∧ (∀ i, 42000 ≤ ∑ i, f i - f i) ∧ ∀ i j, i ≠ j → 13000 ≤ ∑ i, f i - f i - f j

/-! ### 4. The theorem -/

/-- **math-model 043** for graphs: at least 35 extra pairs. -/
def ThirtyFiveGraph : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Sys G x → 35 ≤ numExtra G

/-- **math-model 043**: 29 real rays without a colouring whose bases are exactly four disjoint bow-ties and three
loose bases have at least 35 right angles in no base. -/
def ThirtyFive : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), Pieces x L W → 35 ≤ numExtra (orthGraph x)

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases. -/
def ThirtyFiveSmallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 → 35 ≤ numExtra (orthGraph x)

end PromotedCentres
