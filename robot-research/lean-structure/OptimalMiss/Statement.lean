import FewMarksFlat.Main
import SevenChoices.Main
import SharedPerpendiculars.Main
import SlidingBasis.Statement

/-!
# The smallest independent set that meets twelve of thirteen bases (math-model 097j): statements

From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases through `v`; `fulls G`: the number of
bases with three rays in two bases; `IsMatching x M`: the rays of `M` are in two bases each, no two in a common base; `Nu x n`: the greatest size of such a set is `n`.  A ray is ordinary if it is in two bases, private
if it is in one. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (fulls)
open FewMarksFlat (Nu)
open NoSharedExtra (IsMatching)
open LooseFull (Flat)
open OneCut (RayCritical)

namespace OptimalMiss

section
variable {V : Type} [Fintype V] (x : V → E)

/-- An independent set that meets (at least) twelve bases. -/
structure OneMiss (S : Finset V) : Prop where
  indep : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b
  twelve : 12 ≤ #{t ∈ bases (orthGraph x) | ∃ a ∈ t, a ∈ S}

/-- The bases that `M` misses. -/
noncomputable def vac (M : Finset V) : Finset (Finset V) := {t ∈ bases (orthGraph x) | ∀ v ∈ M, v ∉ t}

/-- **The choice of the theorem**: a greatest matching `M` of `n` ordinary rays and `12 - 2n` private rays `P`. -/
structure Best (n : ℕ) (M P : Finset V) : Prop where
  matching : IsMatching x M
  size : #M = n
  privates : ∀ p ∈ P, mul (orthGraph x) p = 1
  number : #P = 12 - 2 * n
  total : #(M ∪ P) = 12 - n
  miss : OneMiss x (M ∪ P)

/-- **The clauses of section 1**: for every matching of `n` rays, every missed base `F` and every choice of a private ray in each other missed base, two of the rays are at a right angle. -/
def Clauses (n : ℕ) : Prop := ∀ M : Finset V, IsMatching x M → #M = n → ∀ F ∈ vac x M, ∀ p : Finset V → V, (∀ t ∈ vac x M, t ≠ F → p t ∈ t ∧ mul (orthGraph x) (p t) = 1) →
  ∃ a ∈ M ∪ ((vac x M).erase F).image p, ∃ b ∈ M ∪ ((vac x M).erase F).image p, (orthGraph x).Adj a b

/-- The input of the runs: a ray-critical flat family with `f` full bases and greatest matching `n`, no extra pair of ordinary rays, and the clauses. -/
structure Input (f n : ℕ) : Prop where
  crit : RayCritical x
  flat : Flat x
  full : fulls (orthGraph x) = f
  nu : Nu x n
  noExtra : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  clauses : Clauses x n

end

/-- **A row of the table**: no candidate.  (That the patterns of 094h cover all families with these `f`, `n` is part of the hypothesis.) -/
def Row (f n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), ¬Input x f n

/-- The five rows. -/
structure Runs : Prop where
  r14 : Row 1 4
  r24 : Row 2 4
  r34 : Row 3 4
  r15 : Row 1 5
  r25 : Row 2 5

/-- **The theorem of 097j**: the smallest number of rays is `12 - ν`, and `ν` is 4 or 5 (5 if there is no full base). -/
def Theorem097j : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∃ n, Nu x n ∧ (n = 4 ∨ n = 5) ∧ (fulls (orthGraph x) = 0 → n = 5) ∧ (∀ S, OneMiss x S → 12 - n ≤ #S) ∧ ∃ M P, Best x n M P

/-- **The lower bound**, which needs no run. -/
def LowerBound : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ n, Nu x n → ∀ S, OneMiss x S → 12 ≤ #S + n

/-- **Section 1**: a greatest matching meets every full base, so each missed base has a private ray. -/
def FullMet : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ n, Nu x n → ∀ M, IsMatching x M → #M = n → ∀ t ∈ vac x M, ∃ p ∈ t, mul (orthGraph x) p = 1

end OptimalMiss
