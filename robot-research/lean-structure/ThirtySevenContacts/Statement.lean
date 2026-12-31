import ThirtyFiveContacts.Main
import SharedPair.Statement
import OneException.Statement

/-!
# Thirty-seven contacts on at most thirty rays: definitions and statements (math-model 063c)

Definitions and statements (as `Prop`s) only.  Main theorems: `Main.lean`; controls: `Examples.lean`.
Source: `math-model/winner-contact/063c-repeated-right-angles.md` with `pairs.cpp`, `heights.cpp`, `grid.hpp`, by another model.

From `ThirtyFiveContacts` (063b): `score p q u` = `|p·u| + ε cos 6φ`, `ε = 0.081`, for the ray of `u` in the frame with pole `p` and
second vector `q`; `frames`: the uniform random frame; `Test t ψ r`: a ray at height `t` and spin `ψ` scores more than its two mates, at the
relative angles `r` and `r - π/2`; `v`, `red`; `ClashBound c`, `cMax`: inequality (1) of 063b; `pairs G T`: the contacts (two disjoint
members of `T` with an edge between them); `Clash G f P`: the winners of the two members of `P` are joined.
From other libraries: `orthGraph x` (joined: different members, orthogonal), `GraphUncolourable G T`, `BowTies.IsRays x` (nonzero vectors on
different lines), `Turns.Bases x T` (the members of `T` are sets of three rays, orthogonal two by two), `Polygon.Frame a b c`
(orthonormal), `TwoWinners.numContacts x T` = `(pairs (orthGraph x) T).card`, `Partial.raysOf T` (the rays in the bases of `T`),
`OneException.marked T v` (the bases of `T` through `v`), `SharedPair.ThreeAlways` (041h with its predecessors).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal
open Classical TriangleRules

namespace ThirtySevenContacts

open TwoWinners (Winner Separate numContacts)
open ThirtyFiveContacts (score frames Test red v ε pairs Clash perp)
open Polygon (Frame)

/-! ### 1. Contacts counted jointly: any graph, any random ranking -/

section Graph
variable {V : Type}

/-- Some contact of the set `C` clashes for the scores `f`. -/
def SomeClash (G : SimpleGraph V) (f : V → ℝ) (C : Finset (Finset (Finset V))) : Prop := ∃ P ∈ C, Clash G f P

/-- **The joint average.**  Any probability space, any random scores that almost surely give different values to joined vertices.  If `T`
has no colouring and the finitely many sets `C i` contain all contacts, the chances "some contact of `C i` clashes" have sum at least 1. -/
def JointAverage : Prop :=
  ∀ {V Ω ι : Type} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : Ω → V → ℝ), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (∀ᵐ ω ∂μ, ∀ v u, G.Adj v u → f ω v ≠ f ω u) → GraphUncolourable G T →
    ∀ (s : Finset ι) (C : ι → Finset (Finset (Finset V))), (∀ P ∈ pairs G T, ∃ i ∈ s, P ∈ C i) →
      1 ≤ ∑ i ∈ s, μ.real {ω | SomeClash G (f ω) (C i)}

/-- The contacts supplied by the edge `e`: an end of `e` in each of the two members. -/
noncomputable def supplied (G : SimpleGraph V) (T : Finset (Finset V)) (e : Sym2 V) : Finset (Finset (Finset V)) :=
  (pairs G T).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b ∧ e = s(a, b)

/-- **Every edge pays once**, for all the contacts it supplies together. -/
def EdgeAverage : Prop :=
  ∀ {V Ω : Type} [Fintype V] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : Ω → V → ℝ), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (∀ᵐ ω ∂μ, ∀ v u, G.Adj v u → f ω v ≠ f ω u) → GraphUncolourable G T →
      1 ≤ ∑ e : Sym2 V, μ.real {ω | SomeClash G (f ω) (supplied G T e)}

/-- **Pieces and single contacts**: some disjoint sets `C i` of contacts are paid as a whole, every other contact costs at most `c`. -/
def JointCount : Prop :=
  ∀ {V Ω ι : Type} [Finite V] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (G : SimpleGraph V)
    (T : Finset (Finset V)) (f : Ω → V → ℝ) (c : ℝ), (∀ t ∈ T, t.Nonempty ∧ G.IsClique t) → Separate G T →
    (∀ᵐ ω ∂μ, ∀ v u, G.Adj v u → f ω v ≠ f ω u) → GraphUncolourable G T →
    (∀ P ∈ pairs G T, μ.real {ω | Clash G (f ω) P} ≤ c) →
    ∀ (s : Finset ι) (C : ι → Finset (Finset (Finset V))), (∀ i ∈ s, C i ⊆ pairs G T) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)) →
      1 ≤ ∑ i ∈ s, μ.real {ω | SomeClash G (f ω) (C i)} + c * ((pairs G T).card - ∑ i ∈ s, ((C i).card : ℝ))

end Graph

/-! ### 2. Section 1: spinning switches between two choices only -/

/-- **A winner is high**: a ray that scores more than its two mates has height at least `1/√3`. -/
def WinnerHigh : Prop := ∀ t ψ r : ℝ, 0 ≤ t → t ≤ 1 → r ∈ Icc 0 (Real.pi / 2) → Test t ψ r → 1 / √3 ≤ t

/-- **Two choices for the whole spin circle.**  A base `a, m, n`, a pole `p` in none of the three planes spanned by two of them, axes `e`, `f`
orthogonal to `p`, and `|p·n| < 1/√3`.  Turn the second vector, `q = cos θ e + sin θ f`: then `n` never wins, and there are `C`, `R`, `δ`
such that `a` wins exactly where `C + R cos (6θ - δ) > 0` and `m` wins exactly where it is `< 0`.  So each of the two wins on one arc of the
circle of `6θ` (perhaps empty or full). -/
def TwoChoices : Prop :=
  ∀ a m n p e f : E, Frame a m n → Frame p e f → ⟪p, a⟫_ℝ ≠ 0 → ⟪p, m⟫_ℝ ≠ 0 → ⟪p, n⟫_ℝ ≠ 0 → |⟪p, n⟫_ℝ| < 1 / √3 →
    ∃ C R δ : ℝ, ∀ θ : ℝ,
      let g := fun u => score p (Real.cos θ • e + Real.sin θ • f) u
      ((g m < g a ∧ g n < g a) ↔ 0 < C + R * Real.cos (6 * θ - δ)) ∧
      ((g a < g m ∧ g n < g m) ↔ C + R * Real.cos (6 * θ - δ) < 0) ∧ ¬(g a < g n ∧ g m < g n)

/-- For almost every pole the hypotheses of `TwoChoices` hold, for one of the three members in the place of `n`. -/
def AlmostEveryPole : Prop :=
  ∀ a m n : E, Frame a m n → ∀ᵐ p ∂PatternRule.dir, (⟪p, a⟫_ℝ ≠ 0 ∧ ⟪p, m⟫_ℝ ≠ 0 ∧ ⟪p, n⟫_ℝ ≠ 0) ∧
    (|⟪p, a⟫_ℝ| < ‖p‖ / √3 ∨ |⟪p, m⟫_ℝ| < ‖p‖ / √3 ∨ |⟪p, n⟫_ℝ| < ‖p‖ / √3)

/-! ### 3. The rectangle bounds: real numbers only -/

/-- The share of the box `(t, s, ψ) ∈ (0,1) × (0,π/2) × (0,2π)` (volume `π²`) on which `K` holds. -/
noncomputable def share (K : ℝ → ℝ → ℝ → Prop) : ℝ :=
  (volume : Measure (ℝ × ℝ × ℝ)).real
    {w | w.1 ∈ Ioo (0:ℝ) 1 ∧ w.2.1 ∈ Ioo (0:ℝ) (Real.pi / 2) ∧ w.2.2 ∈ Ioo 0 (2 * Real.pi) ∧ K w.1 w.2.1 w.2.2} / Real.pi ^ 2

/-- `Y = √(1-t²) cos s`, the height of `y`. -/
noncomputable def hY (t s : ℝ) : ℝ := √(1 - t ^ 2) * Real.cos s

/-- The test of 063b for `x`, with a mate at the angle `a`. -/
def TestX (a t s ψ : ℝ) : Prop := Test t ψ (red (a - s))

/-- The test of 063b for `y`, with a mate at the angle `b`, and with the shared spin.  (`ThirtyFiveContacts.Tests a b` is both together.) -/
def TestY (b t s ψ : ℝ) : Prop := Test (hY t s) (6 * v t s - ψ) (red (b - Complex.arg ⟨t, √(1 - t ^ 2) * Real.sin s⟩))

/-- `y` is high enough to win. -/
def High (t s : ℝ) : Prop := 1 / √3 ≤ hY t s

/-- `x` wins and `y` wins one of two bases, with mates at the angles `b`, `c`. -/
def K2 (a b c t s ψ : ℝ) : Prop := TestX a t s ψ ∧ (TestY b t s ψ ∨ TestY c t s ψ)

/-- **One base against two**: the mean over the sign of `α` and one common sign of `β`, `γ`. -/
noncomputable def prob2 (α β γ : ℝ) : ℝ :=
  (share (K2 α β γ) + share (K2 (-α) β γ) + share (K2 α (-β) (-γ)) + share (K2 (-α) (-β) (-γ))) / 4

/-- **One base against any number**: only the height of `y` is asked for. -/
noncomputable def probAny (α : ℝ) : ℝ :=
  (share (fun t s ψ => TestX α t s ψ ∧ High t s) + share (fun t s ψ => TestX (-α) t s ψ ∧ High t s)) / 2

/-- `(t, s)` lies in a cell of the `1024 × 1024` grid on `(0,1) × (0,π/2)` with the group number `q`. -/
def InGroup (g : ℕ → ℕ → Fin 128) (q : Fin 128) (t s : ℝ) : Prop := g ⌊1024 * t⌋₊ ⌊s / (Real.pi / 2048)⌋₊ = q

/-- `probAny` on the cells of group `q`. -/
noncomputable def capG (g : ℕ → ℕ → Fin 128) (q : Fin 128) (α : ℝ) : ℝ :=
  (share (fun t s ψ => (TestX α t s ψ ∧ High t s) ∧ InGroup g q t s) +
    share (fun t s ψ => (TestX (-α) t s ψ ∧ High t s) ∧ InGroup g q t s)) / 2

/-- `x` and `y` both win, on the cells of group `q`; mean over the four signs. -/
noncomputable def probG (g : ℕ → ℕ → Fin 128) (q : Fin 128) (α β : ℝ) : ℝ :=
  (share (fun t s ψ => (TestX α t s ψ ∧ TestY β t s ψ) ∧ InGroup g q t s) +
    share (fun t s ψ => (TestX (-α) t s ψ ∧ TestY β t s ψ) ∧ InGroup g q t s) +
    share (fun t s ψ => (TestX α t s ψ ∧ TestY (-β) t s ψ) ∧ InGroup g q t s) +
    share (fun t s ψ => (TestX (-α) t s ψ ∧ TestY (-β) t s ψ) ∧ InGroup g q t s)) / 4

/-- `θ` lies in the open bin number `i` of width `π/(2M)`: `M` equal bins on `(0, π/2)`. -/
def InBin (M i : ℕ) (θ : ℝ) : Prop := i * (Real.pi / (2 * M)) < θ ∧ θ < (i + 1) * (Real.pi / (2 * M))

/-- Row "1 by 2", as `pairs.cpp` calculates it: `M = 512` bins; `α`, `β` in the lower half, `γ` anywhere. -/
def TwoBound (c : ℝ) : Prop :=
  ∀ i < 256, ∀ j < 256, ∀ k < 512, ∀ α β γ, InBin 512 i α → InBin 512 j β → InBin 512 k γ → prob2 α β γ ≤ c

/-- Row "1 by `k`", as `heights.cpp` calculates it (`k = 3`): `M = 128` bins.  For some grouping `g` of the cells (the program takes the rounded
height of `y`): the sum over the groups of the smaller of `capG` and `k` times `probG`; the second angle may change from group to group. -/
def HeightBound (k : ℕ) (c : ℝ) : Prop :=
  ∃ g : ℕ → ℕ → Fin 128, ∀ i < 64, ∀ α, InBin 128 i α → ∀ β : Fin 128 → ℝ, (∀ q, ∃ j < 64, InBin 128 j (β q)) →
    ∑ q, min (capG g q α) (k * probG g q α (β q)) ≤ c

/-- Row "1 by any", as `pairs.cpp` calculates it. -/
def AnyBound (c : ℝ) : Prop := ∀ i < 256, ∀ α, InBin 512 i α → probAny α ≤ c

/-- **HYPOTHESIS: the three rectangle bounds of 063c.**  Only real numbers occur, no rays and no frames. -/
def RectBounds (c₂ c₃ cₐ : ℝ) : Prop := TwoBound c₂ ∧ HeightBound 3 c₃ ∧ AnyBound cₐ

/-- The number printed by `pairs.cpp` for one base against two: `2730335650 / 2^36`. -/
noncomputable def cTwo : ℝ := 2730335650 / 68719476736
/-- The number printed by `heights.cpp`: `53020460 / 2^30`. -/
noncomputable def cThree : ℝ := 53020460 / 1073741824
/-- The number printed by `pairs.cpp` for one base against any number: `3557362758 / 2^36`. -/
noncomputable def cAny : ℝ := 3557362758 / 68719476736

/-! ### 4. Section 2: a row of contacts -/

section Rays
variable {V : Type}

/-- A *row*: a base `A` through `a`, some bases `ℬ` through `b`, with `a ⟂ b`, `b` not in `A` and `a` in no member of `ℬ`. -/
structure IsRow (x : V → E) (T : Finset (Finset V)) (a b : V) (A : Finset V) (ℬ : Finset (Finset V)) : Prop where
  adj : (orthGraph x).Adj a b
  hA : A ∈ T
  ha : a ∈ A
  hb : b ∉ A
  sub : ℬ ⊆ T
  mem : ∀ B ∈ ℬ, b ∈ B
  nmem : ∀ B ∈ ℬ, a ∉ B

/-- The contacts of a row. -/
noncomputable def row (A : Finset V) (ℬ : Finset (Finset V)) : Finset (Finset (Finset V)) := ℬ.image fun B => {A, B}

/-- **A row is as many contacts as it has bases, and each is won only by `a` and `b`.** -/
def RowContacts : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → ∀ a b A ℬ, IsRow x T a b A ℬ →
    row A ℬ ⊆ pairs (orthGraph x) T ∧ (row A ℬ).card = ℬ.card ∧
      ∀ f : V → ℝ, SomeClash (orthGraph x) f (row A ℬ) → Winner f A a ∧ ∃ B ∈ ℬ, Winner f B b

/-- The chance that some contact of `C` clashes in the random frame. -/
noncomputable def chance (x : V → E) (C : Finset (Finset (Finset V))) : ℝ :=
  frames.real {f | SomeClash (orthGraph x) (fun u => score f.1 f.2 (x u)) C}

/-- **The table of section 2**, from the numbers: rows of two, of three and of any number of bases. -/
def RowTable (c₂ c₃ cₐ : ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → ∀ a b A ℬ, IsRow x T a b A ℬ →
    (ℬ.card = 2 → chance x (row A ℬ) ≤ c₂) ∧ (ℬ.card = 3 → chance x (row A ℬ) ≤ c₃) ∧ chance x (row A ℬ) ≤ cₐ

/-- **The rectangle**: the edge `ab` supplies exactly `#𝒜 · #ℬ` contacts, `𝒜` the bases through `a` and not `b`, `ℬ` those through `b` and
not `a`. -/
def Rectangle : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → ∀ a b, (orthGraph x).Adj a b →
    (supplied (orthGraph x) T s(a, b)).card = (T.filter fun A => a ∈ A ∧ b ∉ A).card * (T.filter fun B => b ∈ B ∧ a ∉ B).card

/-! ### 5. Section 3 -/

/-- **The three consequences at any order**: an uncolourable list with at most 36 contacts has no three disjoint rows of two, no row of three
beside a disjoint row of two, and no row of four or more. -/
def AnyOrder : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → numContacts x T ≤ 36 →
    (∀ (a b : Fin 3 → V) (A : Fin 3 → Finset V) (ℬ : Fin 3 → Finset (Finset V)), (∀ i, IsRow x T (a i) (b i) (A i) (ℬ i)) →
      (∀ i, (ℬ i).card = 2) → ∃ i j, i ≠ j ∧ ¬Disjoint (row (A i) (ℬ i)) (row (A j) (ℬ j))) ∧
    (∀ a b A ℬ a' b' A' ℬ', IsRow x T a b A ℬ → IsRow x T a' b' A' ℬ' → ℬ.card = 3 → ℬ'.card = 2 →
      ¬Disjoint (row A ℬ) (row A' ℬ')) ∧
    ∀ a b A ℬ, IsRow x T a b A ℬ → ℬ.card ≤ 3

/-- `w` is an *extra neighbour* of `v`: a ray of the list, orthogonal to `v`, in no common base of the list. -/
def ExtraN (x : V → E) (T : Finset (Finset V)) (v w : V) : Prop :=
  (orthGraph x).Adj v w ∧ w ∈ Partial.raysOf T ∧ ∀ A ∈ T, v ∈ A → w ∉ A

/-- `w` is a *shared mate* of `v`: in a common base of the list, and in at least two bases. -/
def SharedMate (T : Finset (Finset V)) (v w : V) : Prop :=
  w ≠ v ∧ (∃ A ∈ T, v ∈ A ∧ w ∈ A) ∧ 2 ≤ (OneException.marked T w).card

/-- **HYPOTHESIS: math-model 041i.**  A list of bases on at most 31 rays; `v` lies in at least three of them, every other shared ray in exactly
two and has no extra neighbour; `v` has at most two extra neighbours and shared mates together.  Then there is a colouring. -/
def OneHighRay : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    (Partial.raysOf T).card ≤ 31 → ∀ v, 3 ≤ (OneException.marked T v).card →
    (∀ w, w ≠ v → 2 ≤ (OneException.marked T w).card → (OneException.marked T w).card = 2 ∧ ∀ u, ¬ExtraN x T w u) →
    {u | ExtraN x T v u ∨ SharedMate T v u}.ncard ≤ 2 → ¬GraphUncolourable (orthGraph x) T

/-- **The remark on minimal lists in section 3**, for any graph: if every shorter list has a colouring, a vertex `v` of a member of `T` whose
neighbours all lie in common members with it has mates `y`, `y'` in two different members, each of them in at least two members. -/
def MatesInTwo : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)), (∀ t ∈ T, G.IsClique t) → GraphUncolourable G T →
    (∀ T₀ ⊂ T, ¬GraphUncolourable G T₀) → ∀ v, (OneException.marked T v).Nonempty →
    (∀ w, G.Adj v w → w ∈ Partial.raysOf T → ∃ A ∈ T, v ∈ A ∧ w ∈ A) →
    ∃ A ∈ T, ∃ A' ∈ T, A ≠ A' ∧ v ∈ A ∧ v ∈ A' ∧ (∃ y ∈ A, SharedMate T v y) ∧ ∃ y ∈ A', SharedMate T v y

/-- **What few contacts leave open, at any number of rays.**  `N`: an uncolourable list with at most `N` contacts.  It contains an uncolourable
list `T₀` in which either every ray lies in at most two bases and there are no three different extra ends, or some `v` lies in at least three
bases, has at most two extra neighbours and shared mates together, and every other shared ray lies in exactly two bases and has no extra
neighbour. -/
def Shape (N : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    GraphUncolourable (orthGraph x) T → numContacts x T ≤ N → ∃ T₀ ⊆ T, GraphUncolourable (orthGraph x) T₀ ∧
      (((∀ v, (OneException.marked T₀ v).card ≤ 2) ∧ ∀ e₁ e₂ e₃ : V × V, e₁ ≠ e₂ → e₁ ≠ e₃ → e₂ ≠ e₃ → TwoExtraEnds.IsEnd x T₀ e₁.1 e₁.2 →
          TwoExtraEnds.IsEnd x T₀ e₂.1 e₂.2 → ¬TwoExtraEnds.IsEnd x T₀ e₃.1 e₃.2) ∨
        ∃ v, 3 ≤ (OneException.marked T₀ v).card ∧
          (∀ w, w ≠ v → 2 ≤ (OneException.marked T₀ w).card → (OneException.marked T₀ w).card = 2 ∧ ∀ u, ¬ExtraN x T₀ w u) ∧
          {u | ExtraN x T₀ v u ∨ SharedMate T₀ v u}.ncard ≤ 2)

/-- **At least 37 contacts** on at most 30 rays. -/
def ThirtySeven : Prop :=
  ∀ {V : Type} [Finite V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    (Partial.raysOf T).card ≤ 30 → GraphUncolourable (orthGraph x) T → 37 ≤ numContacts x T

end Rays

end ThirtySevenContacts
