import ActivePairs.Statement
import LastPattern.Statement
import TwoHighStars.Statement

/-!
# At most one low pair around a threefold ray: definitions (math-model 056ab)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors `x v` on different lines without a colouring;
`orthGraph x`: the graph of ALL right angles; `Needed G v`: without the vertex `v` and the triangles through it the graph has a colouring.
From `TwoThreefold`: `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `Together G v w`: in a common base;
`Twelve x`: `IsKS x`, every ray needed, at most thirty rays, exactly twelve bases.
From `CommonMate`: `Mate`, `Extra`: at a right angle and in a / in no common base; `Act G o u`: `u` is not `o` and not at a right angle to `o`;
`Around x o`: `IsKS x`, every ray in a base, every ray except `o` in one or two bases.
From `ActivePairs` (056aa): `off x o`: the bases that miss `o`; `pairs x o (off x o)`: those with a ray at a right angle to `o`, the **pair
contexts**; `deg`: the contact degree; `lowPairs x o (off x o)`: the pair contexts with an active ray of contact degree one; `contacts`: the
active contacts (number `m`); `gaps x o` (number `U`): the pairs of disjoint bases of `off x o` without an active contact; `doubled x o`
(number `M`); `twofoldMates x o` (number `H`).
From `LastPattern`: `EightBound`, the bound of 057k.  From `TwoHighStars`: `AtMostOne`, the result of 056v and its inputs: a ray-critical uncolourable family
of 29 or 30 rays with exactly twelve bases has at most one ray in three bases.

`o` is the ray `x` of the text.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold CommonMate ActivePairs

namespace OneLowPair

variable {V : Type}

section
variable [Fintype V] (x : V → E) (o : V)

/-- **The situation of the text**, `o` being its ray `x`: an uncolourable family of at most thirty rays, every ray in a base, exactly twelve
bases, `o` in three of them, all other rays in one or two; and the two further hypotheses.  Two things are weaker than in the text: no lower
bound on the number of rays, and only the private mates of `o` have to be needed (`setting_of` in `Main.lean` starts from the text). -/
structure Setting : Prop where
  around : Around x o
  critical : ∀ y, Mate (orthGraph x) o y → mul (orthGraph x) y = 1 → Needed (orthGraph x) y
  order : Fintype.card V ≤ 30
  twelve : (bases (orthGraph x)).card = 12
  three : mul (orthGraph x) o = 3
  /-- hypothesis 1: every ordinary (twofold) neighbour of `o` is a mate of `o` -/
  mates : ∀ y, (orthGraph x).Adj o y → mul (orthGraph x) y = 2 → Together (orthGraph x) o y
  /-- hypothesis 2: each base at `o` contains at most one ordinary mate -/
  single : ∀ t ∈ bases (orthGraph x), o ∈ t → ∀ y ∈ t, ∀ z ∈ t, mul (orthGraph x) y = 2 → mul (orthGraph x) z = 2 → y = z

/-! ### The counts of section 1 -/

/-- `G(F)`: the bases that are **untouched** by `F`: no common ray, no right angle. -/
noncomputable def away (F : Finset V) : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun t => Disjoint F t ∧ ∀ a ∈ F, ∀ b ∈ t, ¬(orthGraph x).Adj a b

/-- `l(F)`: the bases that miss `o` and contain an extra neighbour of the ray of `F` at a right angle to `o`. -/
noncomputable def loss (F : Finset V) : Finset (Finset V) :=
  (off x o).filter fun t => ∃ h ∈ F, (orthGraph x).Adj o h ∧ ∃ z ∈ t, Extra (orthGraph x) h z

/-- The **side rays** at `u ∈ F`: the extra neighbours of `u` and its twofold mates (or mates in more bases) outside `F`. -/
noncomputable def outer (F : Finset V) (u : V) : Finset V :=
  Finset.univ.filter fun s => (orthGraph x).Adj u s ∧ s ∉ F ∧ ¬(Together (orthGraph x) u s ∧ mul (orthGraph x) s = 1)

/-- The active ordinary rays; their number is `q` of the text. -/
noncomputable def active2 : Finset V := Finset.univ.filter fun v => Act (orthGraph x) o v ∧ mul (orthGraph x) v = 2

/-- The active extra neighbours of `s`. -/
noncomputable def activeExtra (s : V) : Finset V := Finset.univ.filter fun u => Act (orthGraph x) o u ∧ Extra (orthGraph x) u s

end

end OneLowPair
