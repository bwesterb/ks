import FourPairContexts.Statement

/-!
# Four active ordinary rays at a threefold ray: definitions (math-model 056be)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `TwoThreefold` (056n): `bases G`: ALL triangles of the graph `G` of right angles; `mul G v`: the number of bases through `v`; `load G v`: `k(v)`;
`Twelve x`: distinct rays without a colouring, every ray needed, at most thirty rays, exactly twelve bases.  From `CommonMate` (056y): `Mate`, `Extra`: at a
right angle and in a / in no common base.  From `ActiveProblem` (056ba, 056bb, 056bd): `NoForm l`: on the tables of the list `l` (nine triples of labels each)
there is no `Form` with two or three slots, that is, no graph `F` of retained extra pairs that satisfies the rules of 056bd and has numbers in the support
intervals of 056bc; `splitFour`: the five tables with four ordinary labels in at least two components, in the order (5,7), (0,9), (1,9), (2,9), (6,8).
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate

namespace FourOrdinary

section
variable {V : Type} [Fintype V] (x : V → E) (o : V)

/-- **`H`**: the number of mates of `o` that occur in exactly two bases. -/
noncomputable def ordinaryMates : ℕ := (Finset.univ.filter fun u => Mate (orthGraph x) o u ∧ mul (orthGraph x) u = 2).card

/-- **The common problem of section 1**: twelve bases, `X = o` in three of them, every other ray in one or two, every neighbour of `X` outside its bases in
one, and `n + H = 30`: 30 rays and `H = 0`, or 29 rays and `H = 1`. -/
structure Case : Prop where
  twelve : Twelve x
  three : mul (orthGraph x) o = 3
  low : ∀ v, v ≠ o → mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2
  extra : ∀ v, Extra (orthGraph x) o v → mul (orthGraph x) v = 1
  order : 29 ≤ Fintype.card V
  sum : Fintype.card V + ordinaryMates x o = 30

end

/-- **The search of 056be** (`active_split.py`, `active_split.cpp`, run with `30`; the ten rows of the table): no form with two or three slots on the five
tables `splitFour`.  One finite statement for both orders, about graphs on 23 labels and real numbers, without rays.  The only new hypothesis of this library. -/
def SplitSearchFour : Prop := ActiveProblem.NoForm ActiveProblem.splitFour

end FourOrdinary
