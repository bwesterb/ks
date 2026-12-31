import ActiveProblem.LocalCuts

/-!
# Four pair contexts with one ordinary mate at 29 rays: definitions (math-model 056bf)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `ActiveProblem` (056ba, 056bb, 056bd): `Setting x o` (the ray `o` is the `X` of the text: twelve bases, `o` in three of them, ...); for triples `B` of labels,
slots `P` (the neighbours of `X`) and retained extra pairs `F`: `Mates B a b` (different labels of one triple), `times B a` (`r(a)`), `count B F a` (`k_F(a)`),
`Form B P F` (all rules of the finite problem, and numbers that pass the interval tests), `triples T` (the triples of a table).
From `CommonMate` and `TwoThreefold`: `Mate`, `Extra`: at a right angle and in a / in no common base; `mul G v`: the number of bases through `v`; `load G v`: `k(v)`;
`free G o`: the bases that contain no neighbour of `o` (the *full* bases of the text); `Twelve x`: no colouring, every ray needed, at most thirty rays, exactly
twelve bases.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem

namespace FourPairContexts

/-! ### 1. The table of section 1, for rays -/

section
variable {V : Type} [Fintype V] (x : V → E) (o : V)

/-- The ordinary mates of `h`: mates that lie in two bases. -/
noncomputable def ordinaryMates (h : V) : Finset V := Finset.univ.filter fun u => Mate (orthGraph x) h u ∧ mul (orthGraph x) u = 2

/-- **`q(h)`**: the number of ordinary mates of `h`.  For `Y` and the extra neighbours of `X` they are all active (`mates_active`). -/
noncomputable def q (h : V) : ℕ := (ordinaryMates x h).card

/-- The rays that occur in two of the *full* bases, those without a neighbour of `X`. -/
noncomputable def repeated : Finset V := Finset.univ.filter fun v => 2 ≤ ((free (orthGraph x) o).filter fun t => v ∈ t).card

/-- The extra neighbours of `X`. -/
noncomputable def extraNbrs : Finset V := Finset.univ.filter fun h => Extra (orthGraph x) o h

/-- **The case of the text**: `X = o` with exactly one ordinary neighbour `y`, a mate, and `k(X) = 4`; a ray-critical family of 29 rays with twelve bases. -/
structure Case (y : V) : Prop where
  twelve : Twelve x
  order : Fintype.card V = 29
  three : mul (orthGraph x) o = 3
  low : ∀ v, v ≠ o → mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2
  mate : Mate (orthGraph x) o y
  two : mul (orthGraph x) y = 2
  only : ∀ u, (orthGraph x).Adj o u → u ≠ y → mul (orthGraph x) u = 1
  four : load (orthGraph x) o = 4

end

/-! ### 2. The additional rules of 056bf for the finite problem -/

section
variable {L : Type} [Fintype L] (B : Finset (Finset L)) (P : Finset L) (F : SimpleGraph L)

/-- `q` for labels. -/
noncomputable def qL (h : L) : ℕ := (Finset.univ.filter fun b => Mates B h b ∧ times B b = 2).card

/-- **The rules of 056bf**; `y` is the slot of the ordinary mate `Y`.  A statement about a finite graph. -/
structure Contexts (y : L) : Prop where
  mem : y ∈ P
  /-- table: a private slot has at most one ordinary mate -/
  low : ∀ h ∈ P, h ≠ y → qL B h ≤ 1
  /-- table: at most one private slot has one -/
  one : ∀ h ∈ P, ∀ h' ∈ P, h ≠ y → h' ≠ y → qL B h = 1 → qL B h' = 1 → h = h'
  /-- table: `Y` has one or two -/
  mate : 1 ≤ qL B y ∧ qL B y ≤ 2
  /-- table: together at least two -/
  sum : 2 ≤ ∑ h ∈ P, qL B h
  /-- cut (1): an active label in two full triples has `k_F ≤ 2` -/
  full : ∀ a, a ∉ P → times B a = 2 → (∀ p ∈ P, ¬Mates B a p) → count B F a ≤ 2
  /-- cut (2): both active ends of a private slot with one ordinary mate -/
  slot : ∀ h ∈ P, h ≠ y → qL B h = 1 → ∀ u, Mates B h u → times B u + count B F u ≤ 5

end

/-- The four shapes that remain by hand: (3,10), (0,9), (2,9), (6,8) in the numbering of 056bd.  Components of the graph in which two triples are joined if they have
a common label: a path on five; paths on 3, 2, 2; on 4, 2; on 3, 3; and single triples.  (4,10) and (1,9), which contain a triple of three ordinary labels, are not needed. -/
def fourShapes : List (Fin 9 → Fin 3 → Fin 23) := [
  ![![0, 4, 5], ![0, 1, 6], ![1, 2, 7], ![2, 3, 8], ![3, 9, 10], ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 1, 7], ![2, 8, 9], ![2, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 2, 7], ![1, 2, 8], ![9, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 2, 3], ![1, 4, 5], ![0, 1, 6], ![7, 8, 9], ![10, 11, 12], ![13, 15, 16], ![14, 17, 18], ![13, 14, 19], ![20, 21, 22]]]

/-- **The search of 056bf** (`active_split.py ... four`, rows (3,10), (0,9), (2,9), (6,8)): on the four shapes there is no form with four slots that satisfies the
rules of 056bf.  The only hypothesis of this library that is a computation. -/
def FourSearch : Prop :=
  ∀ T ∈ fourShapes, ∀ (P : Finset (Fin 23)) (F : SimpleGraph (Fin 23)) (y : Fin 23), P.card = 4 → Form (triples T) P F → ¬Contexts (triples T) P F y

end FourPairContexts
