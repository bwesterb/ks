import OptimalMiss.Main
import GeneratingClasses.Statement

/-!
# Smallest sets that generate all twenty-nine rays (math-model 097k): statements

From other libraries: `Flat`, `mul`, `bases`, `fulls`, `Nu`, `IsMatching` as in M635 (097j); `OptimalMiss.Best x n M P`: a greatest matching `M` of `n` ordinary rays and `12 - 2n` private rays `P`, together independent and
meeting twelve bases; `vac x M`: the bases that `M` misses; `SevenPairs.reached x S`: the closure of `S` (again and again each ray at a right angle to two different rays that are there);
`OneFailure.IsOneFailure G S F`: `S` is independent and meets every base except `F`; `TwoExceptions.JustF`: exactly `F` is not reached, its rays are private of degree three with three different neighbours outside. -/

open Classical Finset TriangleRules
open TwoThreefold (bases mul)
open FewMarksPair (fulls)
open FewMarksFlat (Nu)
open NoSharedExtra (IsMatching)
open LooseFull (Flat)
open OneCut (RayCritical)
open OptimalMiss (Best vac)
open SevenPairs (reached)

namespace GeneratingMinimum

/-- **107i**, as proved in M610 from its own hypotheses: an independent set that meets all bases but one generates everything, or all but three private rays of degree three. -/
def Theorem107i : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (S : Set V) (F : Fin 3 → V), RayCritical x → Fintype.card V ≤ 30 → #(Cutting.bases x) ≤ 14 → OneFailure.IsOneFailure (orthGraph x) S F →
  reached x S = Set.univ ∨ TwoExceptions.JustF x S F

section
variable {V : Type} [Fintype V] (x : V → E)

/-- **An exceptional base** `F` with its contacts `u`: three private rays, each with just one neighbour outside `F`; the three are different. -/
structure Exc (F u : Fin 3 → V) : Prop where
  base : ∀ i j, i ≠ j → (orthGraph x).Adj (F i) (F j)
  priv : ∀ i, mul (orthGraph x) (F i) = 1
  nbr : ∀ i w, (orthGraph x).Adj (F i) w ↔ w = u i ∨ ∃ j, j ≠ i ∧ F j = w
  inj : Function.Injective u

/-- The base as a set. -/
noncomputable def rg (F : Fin 3 → V) : Finset V := univ.image F

/-- **The input of the runs of section 2**: as in 097j, with a designated exceptional base `F` whose contacts are shared, different and pairwise compatible; and for every greatest matching, every missed base `F'` OTHER THAN `F` and every
choice of a private ray in each missed base except `F'` (so also in `F`, if `F` is missed), two of the rays are at a right angle. -/
structure Input (f n : ℕ) (F u : Fin 3 → V) : Prop where
  crit : RayCritical x
  flat : Flat x
  full : fulls (orthGraph x) = f
  nu : Nu x n
  noExtra : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → (orthGraph x).Adj u v → ∃ t ∈ bases (orthGraph x), u ∈ t ∧ v ∈ t
  exc : Exc x F u
  shared : ∀ i, mul (orthGraph x) (u i) = 2
  apart : ∀ i j, ¬(orthGraph x).Adj (u i) (u j)
  clauses : ∀ M : Finset V, IsMatching x M → #M = n → ∀ F' ∈ vac x M, F' ≠ rg F → ∀ p : Finset V → V, (∀ t ∈ vac x M, t ≠ F' → p t ∈ t ∧ mul (orthGraph x) (p t) = 1) →
    ∃ a ∈ M ∪ ((vac x M).erase F').image p, ∃ b ∈ M ∪ ((vac x M).erase F').image p, (orthGraph x).Adj a b

end

/-- **A row of the table**: no candidate.  (That the 36 patterns cover all families with these `f`, `n`, and that the first of two bases of private rays may be designated, is part of the hypothesis.) -/
def Row (f n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (F u : Fin 3 → V), ¬Input x f n F u

/-- The six rows. -/
structure Runs : Prop where
  r14 : Row 1 4
  r24 : Row 2 4
  r34 : Row 3 4
  r05 : Row 0 5
  r15 : Row 1 5
  r25 : Row 2 5

/-- **The theorem of 097k**: a choice of the smallest size `12 - ν` (7 or 8; 7 if there is no full base), with `ν` ordinary rays, that meets twelve bases and generates all rays. -/
def Theorem097k : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∃ n, Nu x n ∧ (n = 4 ∨ n = 5) ∧ (fulls (orthGraph x) = 0 → n = 5) ∧ (∀ S, OptimalMiss.OneMiss x S → 12 - n ≤ #S) ∧
  ∃ M P, Best x n M P ∧ reached x (↑(M ∪ P) : Set V) = Set.univ

/-- **Section 1, first step**: no right angle between two exceptional bases. -/
def NoContact : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ F u G v, Exc x F u → Exc x G v → rg F ≠ rg G → ∀ a b, ¬(orthGraph x).Adj (F a) (G b)

/-- **Section 1, last step**: two exceptional bases, each with shared pairwise compatible contacts, are the same. -/
def OneException : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ F u G v, Exc x F u → Exc x G v → (∀ i, mul (orthGraph x) (u i) = 2) → (∀ i, mul (orthGraph x) (v i) = 2) →
  (∀ i j, ¬(orthGraph x).Adj (u i) (u j)) → (∀ i j, ¬(orthGraph x).Adj (v i) (v j)) → rg F = rg G

end GeneratingMinimum
