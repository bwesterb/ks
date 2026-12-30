import Independent.Main
import OneMistake.Main

/-!
# Islands: how much of the sphere one of them can occupy, and how many are needed

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 038 (`islands/038-sharp-island-area.md`).

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `GraphUncolourable G T`
(`lean-rules`); `cap x p`: the rays less than 45 degrees from the direction `p`; `failing T D`: the
bases in `T` without a member in `D`; `bases x`: all orthogonal triples (`OneMistake`); `Near p v`: the
lines of `p` and `v` are less than 45 degrees apart; `gap a b c`: the directions near none of `a`, `b`,
`c`; `sh A`: the share of the sphere that the cone `A` takes; `g = 3/√2 - 2`: the share of a gap
(`StarBases`); `al t = arccos (1/√(2(1-t²)))`, `lo t = arccos (t/√(1-t²))`, both written with `arctan`
(`Independent`).

A direction is a nonzero vector; `p` and `-p` are the same direction.
-/

open MeasureTheory
open scoped InnerProductSpace Pointwise
open Classical TriangleRules OneMistake

namespace Islands

open StarBases (sh gap g)
open Independent (al lo)

/-! ### 1. The function `F` -/

/-- `w(t) = π/4 - arccos (t/√(1-t²))`: half the length of the arc at height `t` in which the first
coordinate is the largest one. -/
noncomputable def wd (t : ℝ) : ℝ := Real.pi / 4 - lo t

/-- `a(k) = (1/π) ∫ min (w t) (k β(t)) dt` over `1/√3 ≤ t ≤ 1/√2`, with `β = al`. -/
noncomputable def third (k : ℕ) : ℝ :=
  1 / Real.pi * ∫ t in (1 / √3)..(1 / √2), min (wd t) (k * al t)

/-- `F(k) = 3 a(k)`. -/
noncomputable def F (k : ℕ) : ℝ := 3 * third k

/-! ### 2. Islands -/

section System
variable {V : Type}

/-- `T` is a finite list of orthogonal triples of the nonzero vectors `x v`, and there is no
colouring for these bases: every set of rays without two orthogonal members misses a base of `T`.
`T` need not contain all orthogonal triples.  Rays in no base and repeated lines are allowed. -/
structure Uncolourable (x : V → E) (T : Finset (Finset V)) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  triples : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  uncol : GraphUncolourable (orthGraph x) T

/-- The directions at which exactly one base of `T` fails (has no ray at less than 45 degrees). -/
def single (x : V → E) (T : Finset (Finset V)) : Set E := {p | (failing T (cap x p)).card = 1}

/-- **The island of `p`**: the connected part of `single x T` that contains `p`, together with its
mirror image, because `p` and `-p` are the same direction.  (On an island the values of all rays in
bases are constant: `island_constant` in `Main.lean`.  It is not part of the definition.) -/
def island (x : V → E) (T : Finset (Finset V)) (p : E) : Set E :=
  connectedComponentIn (single x T) p ∪ -connectedComponentIn (single x T) p

/-- The set of all islands. -/
def islands (x : V → E) (T : Finset (Finset V)) : Set (Set E) :=
  {P | ∃ p ∈ single x T, P = island x T p}

/-- **The sector of `p` for the base `A`**: the directions `q` whose coordinates along the three axes
in `A` have the same signs as those of `p`, up to one common sign (none is 0).  A base has four. -/
def sector (x : V → E) (A : Finset V) (p : E) : Set E :=
  {q | ∀ a ∈ A, ∀ b ∈ A, 0 < (⟪p, x a⟫_ℝ * ⟪p, x b⟫_ℝ) * (⟪q, x a⟫_ℝ * ⟪q, x b⟫_ℝ)}

/-- `P` is an island in the sector `σ = (A, S)`: `A` is the base that fails on `P`, `S` is the
sector of `A` that contains `P`. -/
def InSector (x : V → E) (T : Finset (Finset V)) (P : Set E) (σ : Finset V × Set E) : Prop :=
  ∃ p ∈ single x T, P = island x T p ∧ failing T (cap x p) = {σ.1} ∧ σ.2 = sector x σ.1 p

/-- The occupied sectors: pairs (base, sector of this base) with an island in them. -/
def occupied (x : V → E) (T : Finset (Finset V)) : Set (Finset V × Set E) :=
  {σ | ∃ P, InSector x T P σ}

end System

/-! ### 3. Statements -/

/-- **The local bound**, inequality (1) of the text.  `a, b, c` a base, `r` any vector (it names the
sector), `A, B, C` finite sets of nonzero vectors orthogonal to `a`, to `b`, to `c`: the directions in
the gap and in the sector that are near a member of each of `A`, `B`, `C` have at most the share
`a(|A|) + a(|B|) + a(|C|)`. -/
def LocalBound : Prop :=
  ∀ (a b c r : E) (A B C : Finset E), a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 →
    (∀ u ∈ A, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0) → (∀ u ∈ B, u ≠ 0 ∧ ⟪u, b⟫_ℝ = 0) →
    (∀ u ∈ C, u ≠ 0 ∧ ⟪u, c⟫_ℝ = 0) →
    sh {p | p ∈ gap a b c ∧ 0 < (⟪r, a⟫_ℝ * ⟪r, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ∧
      0 < (⟪r, a⟫_ℝ * ⟪r, c⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) ∧ (∃ u ∈ A, StarBases.Near p u) ∧
      (∃ u ∈ B, StarBases.Near p u) ∧ ∃ u ∈ C, StarBases.Near p u} ≤
      third A.card + third B.card + third C.card

/-- **The value of `F`.**  For `k ≥ 1` there is exactly one `s > 0` with
`arctan (s/t) + k arctan s = π/4`, `t = √((1-s²)/2)`, and `F` has the closed form of the text. -/
def ClosedForm : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ s : ℝ, (0 < s ∧ s < 1) ∧
    Real.arctan (s / √((1 - s ^ 2) / 2)) + k * Real.arctan s = Real.pi / 4 ∧
    (∀ s' : ℝ, 0 < s' → s' < 1 →
      Real.arctan (s' / √((1 - s' ^ 2) / 2)) + k * Real.arctan s' = Real.pi / 4 → s' = s) ∧
    F k = 3 * (k / 4 - 1 / 6 - ((k ^ 2 - 1) * Real.arctan s + k * (Real.arcsin s / √2)) / Real.pi)

/-- `F(1) = 1/4 - 3 arcsin(1/3)/(π√2) < 0.02053`. -/
def ValueOne : Prop :=
  F 1 = 1 / 4 - 3 * Real.arcsin (1 / 3) / (Real.pi * √2) ∧ F 1 < 0.02053

/-- **One island** has at most the share `F(1)`. -/
def OneIsland : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T →
    ∀ P ∈ islands x T, sh P ≤ F 1

/-- **All islands in one sector** together have at most the share `F(h)`, `h` their number, and at most
`F(|T| - 1)` however many they are. -/
def OneSector : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T →
    ∀ σ, sh (⋃₀ {P | InSector x T P σ}) ≤ F {P | InSector x T P σ}.ncard ∧
      sh (⋃₀ {P | InSector x T P σ}) ≤ F (T.card - 1)

/-- **The count.**  The islands have at least the share `2 - g|T|`.  Hence this is at most `N F(1)` for
`N` islands and at most `L F(|T| - 1)` for `L` occupied sectors; both numbers are finite.  With
`N = qL + r` it is at most `(L - r) F(q) + r F(q+1)` (inequality (2); true for all `q`, `r` with
`N = qL + r`). -/
def Count : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T →
    (islands x T).Finite ∧ (occupied x T).Finite ∧
    2 - T.card * g ≤ sh (⋃₀ islands x T) ∧
    2 - T.card * g ≤ (islands x T).ncard * F 1 ∧
    2 - T.card * g ≤ (occupied x T).ncard * F (T.card - 1) ∧
    ∀ q r : ℕ, (islands x T).ncard = q * (occupied x T).ncard + r →
      2 - T.card * g ≤ ((occupied x T).ncard - r) * F q + r * F (q + 1)

/-- **The table**: least numbers of islands for 9 to 16 bases. -/
def Table : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T →
    (T.card = 9 → 45 ≤ (islands x T).ncard) ∧ (T.card = 10 → 39 ≤ (islands x T).ncard) ∧
    (T.card = 11 → 33 ≤ (islands x T).ncard) ∧ (T.card = 12 → 27 ≤ (islands x T).ncard) ∧
    (T.card = 13 → 21 ≤ (islands x T).ncard) ∧ (T.card = 14 → 15 ≤ (islands x T).ncard) ∧
    (T.card = 15 → 9 ≤ (islands x T).ncard) ∧ (T.card = 16 → 3 ≤ (islands x T).ncard)

/-- Different islands lie in different sectors. -/
def AllApart {V : Type} (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∀ P Q σ, InSector x T P σ → InSector x T Q σ → P = Q

/-- **Eleven bases**: at least 33 islands, at least 23 occupied sectors; if there are exactly 33
islands, they lie in 33 different sectors. -/
def ElevenBases : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 11 →
    33 ≤ (islands x T).ncard ∧ 23 ≤ (occupied x T).ncard ∧
    ((islands x T).ncard = 33 → AllApart x T ∧ (occupied x T).ncard = 33)

/-- **Ten bases**: at least 39 islands and 27 occupied sectors; if there are exactly 39 islands, they lie in
different sectors.  (The 27 is not in the text.) -/
def TenBases : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card = 10 →
    39 ≤ (islands x T).ncard ∧ 27 ≤ (occupied x T).ncard ∧
    ((islands x T).ncard = 39 → AllApart x T ∧ (occupied x T).ncard = 39)

/-- The same for a Kochen-Specker system whose orthogonal triples are exactly eleven. -/
def ElevenKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → (bases x).card = 11 →
    33 ≤ (islands x (bases x)).ncard ∧ 23 ≤ (occupied x (bases x)).ncard ∧
    ((islands x (bases x)).ncard = 33 →
      AllApart x (bases x) ∧ (occupied x (bases x)).ncard = 33)

end Islands
