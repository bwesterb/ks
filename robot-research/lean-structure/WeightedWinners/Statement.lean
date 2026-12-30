import EndPrices.Statement
import Mates.Area

/-!
# Shared winners with weights: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 026 and 026d
(`flat-winners/026-weighted-conflicts.md`, `026d-no-33.md`), by another model.  Proofs: `Select.lean`
(selection), `Wave` to `Angular` and `Single` (angular bounds), `Local`, `Graph`, `Price`, `Count` (026),
`PairGeo`, `Pairs`, `Sums` (026d), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `IsSmallestKS x`, `orthGraph x`, `IsEmbedding G x`,
`GraphUncolourable G T`; `TakeOver.share p v = ⟪p, v⟫² / ‖v‖²`; `TakeOver.Position G x`: nonzero vectors,
joined vertices orthogonal; `PatternRule.dir`: the uniform probability measure on directions;
`Polygon.Frame a b c`: orthonormal; `Mates.at' b c θ = cos θ b + sin θ c`; `ThreeLoose.numExtra G`: the number
of right angles in no base; `ThreeLoose.Pieces x L W`: loose bases `L` and bow-ties `W` without common rays, and
no other bases; `SharedWinner.Extra G T v u`: a right angle in no base of `T`; `EndPrices.bases G`: the
triangles of `G`; `EndPrices.IsShared G v`: `v` is in two bases or more (the centre of a bow-tie);
`EndPrices.mm G v`: the number of its extra neighbours; `EndPrices.qq G v`: how many of them are shared.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace WeightedWinners

open TakeOver (share Position)
open SharedWinner (Shared Extra Wins)
open EndPrices (bases IsShared Flat mm qq)
open ThreeLoose (numExtra Pieces)
open Polygon (Frame)
open Mates (at')

/-! ### Definitions -/

/-- **The event of `v` with weights**: `v` wins some base, and for some extra neighbour `u`
`ω v u · |cos (p, v)| < ω u v · |cos (p, u)|`. -/
def BeatenW {V : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (G : SimpleGraph V)
    (T : Finset (Finset V)) (x : V → H) (ω : V → V → ℝ) (v : V) : Set H :=
  {p | (∃ t ∈ T, Wins x p t v) ∧ ∃ u, Extra G T v u ∧ ω v u ^ 2 * share p (x v) < ω u v ^ 2 * share p (x u)}

/-- The event of a ray `a`, in a frame `a b c`: its bases have their mates at the azimuths `Φ i` and
`Φ i + 90°`; its blockers are at the azimuths `Θ k` and have the factor `r k`. -/
def WLoss {ι κ : Type*} (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) : Set E :=
  {p | (∃ i, ⟪p, at' b c (Φ i)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
      ⟪p, at' b c (Φ i + Real.pi / 2)⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪p, a⟫_ℝ ^ 2 < r k ^ 2 * ⟪p, at' b c (Θ k)⟫_ℝ ^ 2}

/-- **A system of `s` bow-ties and `11 - 2 s` loose bases**, for a graph `G` (joined = at a right angle).
`G` may be the graph of all right angles, but further right angles of the vectors are allowed.  `33 - s` vertices,
exactly eleven triangles (the *bases*), an embedding in 3-space, no colouring; every vertex is in one or two bases,
and a base has at most one *shared* vertex.  Four bow-ties: 29 vertices; five: 28. -/
structure Bows {V : Type} [Fintype V] (s : ℕ) (G : SimpleGraph V) (x : V → E) : Prop where
  emb : IsEmbedding G x
  unc : GraphUncolourable G (bases G)
  flat : Flat G
  one : ∀ t ∈ bases G, {v ∈ t | IsShared G v}.card ≤ 1
  rays : Fintype.card V + s = 33
  eleven : (bases G).card = 11
  four : 4 ≤ s

/-- **Four bow-ties and three loose bases** on 29 rays. -/
abbrev Sys {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E) : Prop := Bows 4 G x

/-- **Protected**: a shared ray with three extra neighbours, all private. -/
def Prot {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Prop := IsShared G v ∧ mm G v = 3 ∧ qq G v = 0

/-- The numbers of extra neighbours of the shared rays are 3, 3, 3, 3; or 2, 3, 3, 3, and the ray with 2 is at a
right angle to one with 3. -/
def Degrees {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  (∀ v, IsShared G v → mm G v = 3) ∨
    ∃ v u, IsShared G v ∧ IsShared G u ∧ G.Adj v u ∧ mm G v = 2 ∧ ∀ w, IsShared G w → w ≠ v → mm G w = 3

/-! ### Statements -/

/-- **Selection with weights** (026, section 2).  Bases = triangles with at most one shared vertex each, in an
uncolourable graph; any positive weights.  Almost every direction lies in the event of some ray; so the shares
add up to at least 1.  (`Select.lean` has the first part in any dimension, for bases of any sizes.) -/
def SelectionTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (ω : V → V → ℝ),
    (∀ v u, 0 < ω v u) → Position G x → GraphUncolourable G T → (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, Shared T v → Shared T w → v = w) →
    (∀ᵐ p ∂PatternRule.dir, ∃ v, p ∈ BeatenW G T x ω v) ∧
      1 ≤ ∑ v, PatternRule.dir.real (BeatenW G T x ω v)

/-- **The angular bounds of 026**, for all positions.  (1) A ray in two bases, three blockers with the factor
`1/1.037`: at most `0.0437737` (text: `0.0438`).  (2) A ray in one base, one blocker with the factor `1.037`:
`0.01896`.  (3) A ray in one base, two blockers in the same closed quarter between its mates, factors `1.037`
and 1: `0.0210757`; factors 1 and 1: `0.0182032`. -/
def AngularTheorem : Prop :=
  ∀ a b c : E, Frame a b c →
    (∀ (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ),
      PatternRule.dir.real (WLoss a b c Φ Θ fun _ => (1000 : ℝ) / 1037) ≤ 437737 / 10 ^ 7) ∧
    (∀ θ : ℝ, PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => 0) (fun _ : Fin 1 => θ) fun _ => (1037 : ℝ) / 1000)
      ≤ 189600 / 10 ^ 7) ∧
    ∀ (φ : ℝ) (Θ : Fin 2 → ℝ), (∀ k, 0 ≤ Θ k - φ) → (∀ k, Θ k - φ ≤ Real.pi / 2) →
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![1037 / 1000, 1]) ≤ 210757 / 10 ^ 7 ∧
      PatternRule.dir.real (WLoss a b c (fun _ : Fin 1 => φ) Θ ![1, 1]) ≤ 182032 / 10 ^ 7

/-- **math-model 026** for graphs: at least 33 extra pairs, with equality only for the degrees 3333 or 2333. -/
def ThirtyThreeGraph : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Sys G x →
    33 ≤ numExtra G ∧ (numExtra G = 33 → Degrees G)

/-- **math-model 026**: 29 real rays without a colouring whose bases are exactly four disjoint bow-ties and
three loose bases have at least 33 right angles in no base, with equality only for the degrees 3333 or 2333. -/
def ThirtyThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), Pieces x L W →
      33 ≤ numExtra (orthGraph x) ∧ (numExtra (orthGraph x) = 33 → Degrees (orthGraph x))

/-- **math-model 026d** for graphs: at least 34 extra pairs. -/
def ThirtyFourGraph : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Sys G x → 34 ≤ numExtra G

/-- **math-model 026d**: at least 34 right angles in no base. -/
def ThirtyFour : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), Pieces x L W → 34 ≤ numExtra (orthGraph x)

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases. -/
def ThirtyFourSmallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 → 34 ≤ numExtra (orthGraph x)

/-- **math-model 026, five bow-ties and one loose base** (28 rays): at least 34 right angles in no base.
`x` are real rays without a colouring with exactly eleven bases, every ray in one or two of them, at most one
ray of each base in two. -/
def FiveBowTies : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 28 → (bases (orthGraph x)).card = 11 →
    Flat (orthGraph x) → (∀ t ∈ bases (orthGraph x), {v ∈ t | IsShared (orthGraph x) v}.card ≤ 1) →
      34 ≤ numExtra (orthGraph x)

end WeightedWinners
