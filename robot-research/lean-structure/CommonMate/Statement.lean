import TwoThreefold.Statement
import QuadrantSwitches.Statement

/-!
# A pair bound with the exact charge for each common mate: definitions (math-model 056y)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `BowTies.IsRays x`: `x : V → E` gives nonzero vectors on different lines;
`IsKS x`: such rays without a colouring; `Orth x v w`: right angle; `orthGraph x`: the graph of ALL right angles;
`QuadrantSwitches.CannotBeZero x v`: every colouring of all bases gives `v` the value 1 or fails.

From `TwoThreefold`, for a finite graph `G`:
* `bases G`: all triangles (so `T` is `(bases G).card`);
* `mul G v`: the number `r(v)` of bases through `v`;
* `Together G v w`: `v` and `w` are in a common base;
* `cost G v y`: what a neighbour `y` adds to `k(v)`: `r(y) - 1` if `y` is a mate of `v`, `r(y)` if not;
* `load G v`: the number `k(v)`, the sum of `cost G v y` over the neighbours `y` of `v`;
* `free G v`: the bases that contain neither `v` nor a neighbour of `v`, so `t(v)` is `(free G v).card`.
-/

open Classical TriangleRules BowTies TwoThreefold

namespace CommonMate

variable {V : Type}

section
variable [Fintype V] (G : SimpleGraph V)

/-- `y` is a **mate** of `v`: another ray in a common base. -/
def Mate (v y : V) : Prop := G.Adj v y ∧ Together G v y

/-- `y` is an **extra neighbour** of `v`: perpendicular, in no common base. -/
def Extra (v y : V) : Prop := G.Adj v y ∧ ¬Together G v y

/-- `[v, y are mates]` for the common perpendicular `y` of `v` and `z`; 0 if there is no common perpendicular in the family. -/
noncomputable def share (v z : V) : ℕ := if ∃ y, Mate G v y ∧ G.Adj z y then 1 else 0

/-- **The number `a`** of the text: `[v, y are mates] + [z, y are mates]`. -/
noncomputable def both (v z : V) : ℕ := share G v z + share G z v

/-- **Equality in the first inequality** `t(v) ≥ r(z) + 4 - a`, with the pole `v`. -/
def Tight (v z : V) : Prop := (free G v).card + both G v z = mul G z + 4

/-- `m(v)`: the number of extra neighbours. -/
noncomputable def extraDeg (v : V) : ℕ := (Finset.univ.filter fun y => Extra G v y).card

/-- **`C(v) = k(v) + r(v)`.** -/
noncomputable def total (v : V) : ℕ := load G v + mul G v

/-- `v` is active for `x`: another ray, not at a right angle to it. -/
def Act (x v : V) : Prop := v ≠ x ∧ ¬G.Adj x v

/-- The bound that inequality (3) allows to a neighbour `y` of `x`: a private mate 1 if it has exactly one extra neighbour, else 0;
another mate 3; a private extra neighbour 1 if it has exactly two extra neighbours, else 0; another extra neighbour 2. -/
noncomputable def allowance (x y : V) : ℕ :=
  if Together G x y then (if mul G y = 1 then (if extraDeg G y = 1 then 1 else 0) else 3)
  else (if mul G y = 1 then (if extraDeg G y = 2 then 1 else 0) else 2)

/-- **A contact of 056aa**: `u` and `s` are perpendicular, both active for `x`, and lie in two bases without a common ray, neither
of which contains `x`. -/
def Contact (x u s : V) : Prop := G.Adj u s ∧ Act G x u ∧ Act G x s ∧
  ∃ F ∈ bases G, ∃ S ∈ bases G, x ∉ F ∧ x ∉ S ∧ u ∈ F ∧ s ∈ S ∧ Disjoint F S

/-- The contact degree of `u`: the number of different partners in contacts. -/
noncomputable def contactDeg (x u : V) : ℕ := (Finset.univ.filter fun s => Contact G x u s).card

end

/-- **The families of section 4**: a Kochen-Specker system, all rays in bases, in which every ray other than `x` is in one or two
bases.  (In the text `T = 12` and `x` is in three bases.) -/
structure Around [Fintype V] (x : V → E) (o : V) : Prop where
  ks : IsKS x
  covered : ∀ v, 1 ≤ mul (orthGraph x) v
  others : ∀ v, v ≠ o → mul (orthGraph x) v ≤ 2

end CommonMate
