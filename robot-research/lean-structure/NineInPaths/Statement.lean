import FourMarksNine.Main
import NineRequired.Main

/-!
# Nine bases with repeated choices in paths and cycles (math-model 090g): statements

`Nine G B`: nine bases, all bases on their union; `M`: the marked rays; `nm B M`: the number of marks; `sz M t`: the size of the list at `t`; `times B v`; `av`, `rep`: the available rays, and those in two or
more lists (all from M632, 107w); `Repair G B M`, `NineLists G B M`, `Theorem090g` from M630 (107y). -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (Compatible marks)
open FewMarksThirty (times Repair NineLists Theorem090g)
open FourMarksNine

namespace NineInPaths

/-- **090d**: at most eight bases, all bases on their union, at most five marks: some independent set of unmarked rays meets all but at most one of them. -/
def EightBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (B : Finset (Finset V)) (M : Set V), B ⊆ bases (orthGraph x) → #B ≤ 8 →
  (∀ t ∈ bases (orthGraph x), (∀ v ∈ t, ∃ s ∈ B, v ∈ s) → t ∈ B) → nm B M ≤ 5 → ∃ I : Set V, (∀ v ∈ I, v ∉ M) ∧ (∀ u ∈ I, ∀ v ∈ I, ¬(orthGraph x).Adj u v) ∧ #B ≤ #{t ∈ B | ∃ v ∈ t, v ∈ I} + 1

section
variable {V : Type} [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V)

/-- `q(v)`: the weights of the available neighbours of `v`. -/
noncomputable def q (v : V) : ℕ := ∑ w ∈ av B M, if (orthGraph x).Adj v w then times B w else 0

/-- **The input of the runs** (sections 2 and 3): a failure with exactly five marks, no empty list, available rays in one or two lists, `q(v) ≥ 2 w(v) + 1` for every available ray, and an available neighbour outside
the list for a ray that occurs once, in a full list. -/
structure Input : Prop where
  rays : BowTies.IsRays x
  nine : Nine (orthGraph x) B
  fail : ¬Repair (orthGraph x) B M
  five : nm B M = 5
  full : ∀ t ∈ B, 1 ≤ sz M t
  twice : ∀ v, v ∉ M → times B v ≤ 2
  many : ∀ v ∈ av B M, 2 * times B v + 1 ≤ q x B M v
  outside : ∀ v ∉ M, times B v = 1 → ∀ t ∈ B, v ∈ t → sz M t = 3 → ∃ w ∈ av B M, (orthGraph x).Adj v w ∧ w ∉ t

end

/-- **A row of the table of 090g**: no input with `n` available rays, at least four of them in two lists, and no list with three such.  (That the diagrams of paths and cycles cover all of them is part of the
hypothesis.) -/
def Row (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (B : Finset (Finset V)) (M : Set V), Input x B M → #(av B M) = n → 4 ≤ #(rep B M) → ∃ t ∈ B, ∀ v ∈ t, v ∈ rep B M

/-- The six rows. -/
def Runs : Prop := ∀ n, 13 ≤ n → n ≤ 18 → Row n

/-- **Section 1**: a flat uncolourable family on 29 rays without a full base: EVERY compatible pair of ordinary rays with at most five marks is part of an independent set that meets twelve bases. -/
def HardPatterns : Prop := ∀ (V : Type) [Fintype V] (x : V → E), LooseFull.Flat x → (∀ t ∈ bases (orthGraph x), ¬LooseFull.Full (orthGraph x) t) →
  (∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t) → ∀ u v, Compatible (orthGraph x) u v → marks (orthGraph x) u v ≤ 5 →
  ∃ I : Set V, u ∈ I ∧ v ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, ¬(orthGraph x).Adj a b) ∧ 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ I}

end NineInPaths
