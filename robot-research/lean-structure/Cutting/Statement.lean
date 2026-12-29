import Exchange.Statement

/-!
# Cutting a system at a ray: definitions

Definitions only.  Main theorems: `Main.lean`; controls: `Examples.lean`; general forms:
`General.lean`.  Text: `notebook/32`, sections 1 and 2; `notebook/33`, sections 1 and 2.

Rays are given by `x : V → E`, a vector of ℝ³ for every member of `V`; `V` may be infinite unless
`Fintype V` is asked.  From `lean-rules` and `Exchange` we use

* `IsKS x`: nonzero vectors on different lines, without a colouring;
* `IsBase x t`: `t` consists of three different members of `V` with pairwise orthogonal vectors;
* `Near p v`: the line of `v` is less than 45 degrees from the line of `p`;
* `InGap x t p`: no ray of `t` is less than 45 degrees from `p` (`t` *takes care of* `p`; exactly 45
  degrees is allowed).

An assignment is a set `c` of rays: those with the value 1.
-/

open scoped InnerProductSpace
open TriangleRules Exchange

namespace Cutting

variable {V : Type}

/-- No two different members of `c` are orthogonal. -/
def NoRightAngle (x : V → E) (c : Set V) : Prop := ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0

/-- `c` (the 1s) is a colouring of the set of rays `S`: a part of `S`, no two members orthogonal,
exactly one member in every base that consists of rays of `S`.  Rays outside `S` play no part. -/
structure IsColouring (x : V → E) (S c : Set V) : Prop where
  subset : c ⊆ S
  noRightAngle : NoRightAngle x c
  base : ∀ t, IsBase x t → (∀ a ∈ t, a ∈ S) → ∃! a, a ∈ t ∧ a ∈ c

/-- `v` is 0 in every colouring of the set of rays `S`. -/
def AlwaysZero (x : V → E) (S : Set V) (v : V) : Prop := ∀ c, IsColouring x S c → v ∉ c

/-- The bases that miss `v`. -/
def basesOff (x : V → E) (v : V) : Set (Finset V) := {t | IsBase x t ∧ v ∉ t}

/-- The ray `v` and all rays of the bases that miss `v`. -/
def raysOff (x : V → E) (v : V) : Set V := {w | w = v ∨ ∃ t ∈ basesOff x v, w ∈ t}

/-- The bases in the list `F` force `v` to 0: every set of rays that contains `v` and has no right
angle misses some base of `F` completely.  (Only the bases in the list must have a 1.) -/
def Forces (x : V → E) (F : Set (Finset V)) (v : V) : Prop :=
  ∀ c, NoRightAngle x c → v ∈ c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

/-- The vectors stand for different rays: nonzero, on different lines. -/
structure IsRays (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- **A forced 0 needs `k` bases that miss it**: whenever a finite list of bases, none through `v`,
forces `v` to 0, the list has at least `k` members. -/
def BasePrice (k : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x →
    (∀ t ∈ F, IsBase x t ∧ v ∉ t) → Forces x F v → k ≤ F.card

/-- **A forced 0 needs `r` rays**: a finite set of rays in which `v` is always 0 has at least `r`
members (`v` counted). -/
def RayPrice (r : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (v : V) (S : Finset V), IsRays x → v ∈ S →
    AlwaysZero x (S : Set V) v → r ≤ S.card

open Classical in
/-- All bases of a finite set of rays. -/
noncomputable def bases [Fintype V] (x : V → E) : Finset (Finset V) := {t | IsBase x t}

open Classical in
/-- The bases through `v`. -/
noncomputable def through [Fintype V] (x : V → E) (v : V) : Finset (Finset V) :=
  {t ∈ bases x | v ∈ t}

/-- A *closed family* at `v` (Theorem E): a set `F'` of bases that miss `v`, with a selected ray
`y B` in every `B` of `F'`, such that
* a selected ray lies in no base outside `F'` (the text asks more: in no other base at all), and is
  not orthogonal to `v`;
* no two selected rays are orthogonal;
* every ray orthogonal to `y B` and outside `B` is orthogonal to `v` or lies only in bases of `F'`
  (or in no base). -/
structure IsClosedFamily (x : V → E) (v : V) (F' : Set (Finset V)) (y : Finset V → V) : Prop where
  base : ∀ B ∈ F', IsBase x B ∧ v ∉ B
  mem : ∀ B ∈ F', y B ∈ B
  only : ∀ B ∈ F', ∀ t, IsBase x t → y B ∈ t → t ∈ F'
  not_next : ∀ B ∈ F', ⟪x v, x (y B)⟫_ℝ ≠ 0
  apart : ∀ B ∈ F', ∀ B' ∈ F', y B ≠ y B' → ⟪x (y B), x (y B')⟫_ℝ ≠ 0
  neighbours : ∀ B ∈ F', ∀ z, z ∉ B → ⟪x (y B), x z⟫_ℝ = 0 →
    ⟪x v, x z⟫_ℝ = 0 ∨ ∀ t, IsBase x t → z ∈ t → t ∈ F'

/-- `c` is right everywhere except at the base `B`: no right angle inside `c`, a 1 in every other
base.  Such a `c` exists iff the base `B` is *needed*. -/
structure ColoursBut (x : V → E) (B : Finset V) (c : Set V) : Prop where
  noRightAngle : NoRightAngle x c
  base : ∀ t, IsBase x t → t ≠ B → ∃ a ∈ t, a ∈ c

/-- `B` is a loose base: no other base contains a ray of `B`. -/
def IsLooseBase (x : V → E) (B : Finset V) : Prop :=
  IsBase x B ∧ ∀ t, IsBase x t → ∀ a ∈ t, a ∈ B → t = B

end Cutting
