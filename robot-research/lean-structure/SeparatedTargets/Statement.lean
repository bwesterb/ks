import TypeCosts.Statement
import SevenApart.Statement

/-!
# Targets of private rays with three neighbours: definitions (math-model 055e)

Definitions only.  Theorems: `Main.lean` (all Kochen-Specker systems with eleven bases); `One.lean`, `Two.lean`, `Three.lean`, `Four.lean`
(lists of bases); controls: `Examples.lean`.

From earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines; `orthGraph x`: two
different rays are joined iff their vectors are orthogonal; `IsBase x t`: `t` consists of three rays, pairwise joined; `Colours G F c`
(`TypeCosts`): `c`, the set of the 1s, has no two joined rays and has a ray in every base of the list `F`; `NoColours G F`: there is no such `c`.

`F` is a finite list of bases: only these must contain a 1; all right angles count.  In the text `F` is the list of all bases.  `V` may be
infinite unless `Fintype V` is asked.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts

namespace SeparatedTargets

variable {V : Type}

/-- `F` is a list of bases of the rays `x` that has no colouring. -/
structure Listed (x : V → E) (F : Finset (Finset V)) : Prop where
  rays : IsRays x
  base : ∀ t ∈ F, IsBase x t
  none : NoColours (orthGraph x) F

/-- Every ray lies in a base of the list. -/
def Covered (F : Finset (Finset V)) : Prop := ∀ v, ∃ t ∈ F, v ∈ t

open Classical in
/-- The number of bases of the list that contain `v`.  A ray with 1 is *private*, a ray with 2 is a *centre*. -/
noncomputable def mult (F : Finset (Finset V)) (v : V) : ℕ := (F.filter fun t => v ∈ t).card

/-- The number of neighbours of `v` (all right angles count). -/
noncomputable def deg (x : V → E) (v : V) : ℕ := {w | (orthGraph x).Adj v w}.ncard

/-- **`a → v` with source base `A`**: `a` lies in `A` and in no other base of the list; its neighbours are its two mates in `A` and one more
ray, the *target* `v`, which is not in `A`.  (For finitely many rays: `a` is private and has three neighbours, see `source_iff`.) -/
structure Source (x : V → E) (F : Finset (Finset V)) (A : Finset V) (a v : V) : Prop where
  base : A ∈ F
  mem : a ∈ A
  only : ∀ t ∈ F, a ∈ t → t = A
  adj : (orthGraph x).Adj a v
  out : v ∉ A
  near : ∀ w, (orthGraph x).Adj a w → w ∈ A ∨ w = v

/-- `v` is the target of some source. -/
def IsTarget (x : V → E) (F : Finset (Finset V)) (v : V) : Prop := ∃ A a, Source x F A a v

/-- `v` and `w` are the targets of two different sources in the same base. -/
def SameSourceBase (x : V → E) (F : Finset (Finset V)) (v w : V) : Prop := ∃ A a b, a ≠ b ∧ Source x F A a v ∧ Source x F A b w

/-- **The exceptional position**, not excluded by the argument of the text: the source `a` is a mate of a target that is a centre. -/
def Exceptional (x : V → E) (F : Finset (Finset V)) (a : V) : Prop :=
  ∃ A v w, Source x F A a v ∧ w ∈ A ∧ IsTarget x F w ∧ mult F w = 2

/-! ### The numbers of section 3 -/

section numbers
variable [Fintype V] (x : V → E) (F : Finset (Finset V))
open Classical

/-- The sources. -/
noncomputable def sources : Finset V := {a | ∃ A v, Source x F A a v}
/-- The targets. -/
noncomputable def targets : Finset V := {v | IsTarget x F v}
/-- `d`: the number of sources. -/
noncomputable def numSources : ℕ := (sources x F).card
/-- `b`: the number of bases with (at least) two sources. -/
noncomputable def numDouble : ℕ := {A ∈ F | ∃ a b v w, a ≠ b ∧ Source x F A a v ∧ Source x F A b w}.card
/-- `t`: the number of targets that are centres. -/
noncomputable def numCentreTargets : ℕ := {v ∈ targets x F | mult F v = 2}.card
/-- `μ`: the number of unordered pairs `{a, v}` with `a → v` and `v → a`. -/
noncomputable def numMutual : ℕ :=
  ({p | ∃ a v, p = s(a, v) ∧ (∃ A, Source x F A a v) ∧ ∃ B, Source x F B v a} : Finset (Sym2 V)).card
/-- `L`: the number of bases without a centre. -/
noncomputable def numLoose : ℕ := {A ∈ F | ∀ v ∈ A, mult F v = 1}.card
/-- `P`: the number of private rays. -/
noncomputable def numPrivate : ℕ := ({v | mult F v = 1} : Finset V).card
/-- `e`: the number of sources in the exceptional position (not in the text). -/
noncomputable def numExceptional : ℕ := {a ∈ sources x F | Exceptional x F a}.card

end numbers

/-- **The statement of 055d for one list**: a base of three private rays has a ray with at least four neighbours. -/
def PrivateBaseFour (x : V → E) (F : Finset (Finset V)) : Prop :=
  ∀ t ∈ F, (∀ v ∈ t, mult F v = 1) → ∃ v ∈ t, 4 ≤ deg x v

/-- **Math-model 055d** (`N = 30`; 055f: `N = 31`): in every Kochen-Specker system of at most `N` rays with exactly eleven bases, every ray in
a base, a base of three private rays has a ray with at least four neighbours.  Only ever a hypothesis here. -/
def ThreeForced (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ N → (bases x).card = 11 → Covered (bases x) →
    PrivateBaseFour x (bases x)

end SeparatedTargets
