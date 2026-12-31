import SeparatedTargets.Statement
import ClosedNeighbourhood.Statement

/-!
# Following private cubic rays backwards: definitions (math-model 056bh)

Definitions only.  Theorems for Kochen-Specker systems: `Main.lean`; for lists of bases: `One.lean` (section 1), `Union.lean`, `Twelve.lean`
(section 2), `Mutual.lean` (section 3), `Equal.lean` (section 4); any graph: `Restore.lean`; controls: `Examples.lean`.

From earlier libraries.  `E` is Euclidean 3-space; `orthGraph x`: two different rays are joined iff their vectors are orthogonal;
`Colours G F c` (`TypeCosts`): `c`, the set of the 1s, has no two joined rays and has a ray in every base of the list `F`.  From
`SeparatedTargets`: `Listed x F`: `F` is a finite list of bases of the rays `x` (nonzero, on different lines) without a colouring; `mult F v`:
the number of bases of `F` that contain `v`; **`Source x F A a v`: the arrow `a → v`**: `a` lies in the base `A` and in no other base of `F`, it
has exactly one neighbour outside `A`, and that is `v`.

The number of bases is `T = F.card`.  In the text `F` is the list of all bases.  Deleting bases leaves all rays and right angles.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

/-! ### Any graph: bases that can be coloured again one after the other -/

section graph
variable {W : Type*}

/-- `P` is a set of bases of `F`, *marked one after the other*.  A base `A` may be marked if it has a ray `a` with these properties: `a` lies in
no other base of `F`; `a` is not in `S`; and every neighbour of `a` is in `A`, or in `S`, or lies only in bases marked before (possibly in
none at all).  The number of neighbours of `a` is free. -/
inductive Discharged (G : SimpleGraph W) (F : Finset (Finset W)) (S : Set W) : Finset (Finset W) → Prop
  | nil : Discharged G F S ∅
  | cons {P : Finset (Finset W)} {A : Finset W} {a : W} : Discharged G F S P → A ∈ F → a ∈ A → (∀ t ∈ F, a ∈ t → t = A) → a ∉ S →
      (∀ w, G.Adj a w → w ∈ A ∨ w ∈ S ∨ ∀ t ∈ F, w ∈ t → t ∈ P) → Discharged G F S (insert A P)

/-- The rays of the bases in `F`. -/
def cover (F : Finset (Finset W)) : Set W := {v | ∃ t ∈ F, v ∈ t}

/-- `w` is a private slot of the base `B`: it lies in `B` and in no other base of `F`. -/
def PrivateSlot (F : Finset (Finset W)) (B : Finset W) (w : W) : Prop := w ∈ B ∧ ∀ t ∈ F, w ∈ t → t = B

end graph

variable {V : Type}

/-! ### Section 1: predecessors -/

/-- **The marking of section 1**, for a set `S` of targets (`S = {y}` in section 1, several targets in section 2).  `direct`: the base of an
arrow to a member of `S` is marked.  `step`: a base with an arrow to a private slot of a marked base is marked.  No member of `S` is used as
the source of an arrow. -/
inductive Marked (x : V → E) (F : Finset (Finset V)) (S : Set V) : Finset V → Prop
  | direct {A : Finset V} {a y : V} : Source x F A a y → y ∈ S → a ∉ S → Marked x F S A
  | step {A B : Finset V} {a w : V} : Marked x F S B → Source x F A a w → PrivateSlot F B w → a ∉ S → Marked x F S A

/-- `P(S)`: the set of marked bases. -/
noncomputable def pred (x : V → E) (F : Finset (Finset V)) (S : Set V) : Finset (Finset V) := F.filter (Marked x F S)

/-- `y` is a **nonmutual target**: some arrow points to it, and it is not itself the source of an arrow. -/
def Nonmutual (x : V → E) (F : Finset (Finset V)) (y : V) : Prop := IsTarget x F y ∧ ∀ B z, ¬Source x F B y z

/-- What is used of "ray-critical": after deleting the base of any arrow there is a colouring. -/
def SourceCritical (x : V → E) (F : Finset (Finset V)) : Prop := ∀ A a v, Source x F A a v → ∃ c, Colours (orthGraph x) (F.erase A) c

/-! ### Section 2: two-base predecessor sets -/

/-- The different two-element predecessor sets of the nonmutual targets. -/
noncomputable def pairSets (x : V → E) (F : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  F.powerset.filter fun P => P.card = 2 ∧ ∃ y, Nonmutual x F y ∧ pred x F {y} = P

/-! ### Section 3: mutual pairs -/

/-- Two bases are linked if a mutual pair joins them: `a → b` from `A` and `b → a` from `B`. -/
def mutualGraph (x : V → E) (F : Finset (Finset V)) : SimpleGraph (Finset V) where
  Adj A B := ∃ a b, Source x F A a b ∧ Source x F B b a
  symm := ⟨fun _ _ ⟨a, b, h, k⟩ => ⟨b, a, k, h⟩⟩
  loopless := ⟨fun _ ⟨_, _, h, k⟩ => h.out k.mem⟩

/-- `D` is a set of at least two bases, connected by links.  (The links form a forest, `mutual_forest`, so this is a tree.) -/
structure MutualTree (x : V → E) (F D : Finset (Finset V)) : Prop where
  sub : D ⊆ F
  two : 2 ≤ D.card
  conn : ((mutualGraph x F).induce (D : Set (Finset V))).Connected

/-- `u` is an endpoint of a mutual pair between two bases of `D`. -/
def Endpoint (x : V → E) (F D : Finset (Finset V)) (u : V) : Prop := ∃ A ∈ D, ∃ B ∈ D, ∃ v, Source x F A u v ∧ Source x F B v u

/-- `U`: the rays of the bases of `D` that are not endpoints. -/
def free (x : V → E) (F D : Finset (Finset V)) : Set V := {u | u ∈ cover D ∧ ¬Endpoint x F D u}

end CubicArrows
