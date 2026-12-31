import ThreeExtraEnds.Statement

/-!
# A single ray in three or more bases: definitions and statements

Hand proof: math-model 041i (`matching/041i-one-high-ray.md`), by another model.  Definitions and statements only; main theorems: `Main.lean`;
controls: `Examples.lean`.

From other libraries: `Exchange.IsBase x t` (three different, pairwise orthogonal rays), `Cutting.IsRays x` (nonzero vectors on different
lines), `Cutting.NoRightAngle x c` (no two different members of `c` orthogonal), `SevenCaps.Uncolourable x T` (no set of rays without a
right angle meets every base of the list `T`), `Partial.raysOf T` (all rays of the bases in `T`), `OneException.marked T h` (the bases of the
list through `h`), `ThreeExtraEnds.Shared T v` (`v` lies in two bases of the list), `TwoExtraEnds.IsEnd x T v w` (`v` lies in two bases
`A`, `B` of the list and the ray `w` of the list is orthogonal to `v` and in neither of the two).

`V` is the type of rays; it may be infinite, only the rays in the bases of the list count.  A list need not contain all orthogonal triples.
-/

open TriangleRules Exchange
open scoped InnerProductSpace

namespace OneHighRay
variable {V : Type}

open Classical in
/-- The **extra neighbours** of `h`: the rays of the list orthogonal to `h` and in no base of the list with `h`. -/
noncomputable def extraNbrs (x : V → E) (T : Finset (Finset V)) (h : V) : Finset V :=
  (Partial.raysOf T).filter fun w => w ≠ h ∧ ⟪x h, x w⟫_ℝ = 0 ∧ ∀ A ∈ T, h ∈ A → w ∉ A

open Classical in
/-- The **shared mates** of `h`: the other rays in a base of the list with `h` that lie in two bases of the list. -/
noncomputable def sharedMates (T : Finset (Finset V)) (h : V) : Finset V :=
  (Partial.raysOf T).filter fun w => w ≠ h ∧ (∃ A ∈ T, h ∈ A ∧ w ∈ A) ∧ ThreeExtraEnds.Shared T w

/-- **Every shared ray except `h` lies in exactly two bases and has no extra neighbour**: every extra end is at `h`.  (A ray in three bases
has extra ends, `Main.lean`, `at_most_two`.) -/
def OnlyAt (x : V → E) (T : Finset (Finset V)) (h : V) : Prop := ∀ v w, TwoExtraEnds.IsEnd x T v w → v = h

/-- **Math-model 041i**: a list of bases on at most 31 rays; `h` lies in at least three of them; every other shared ray lies in two bases and
has no extra neighbour; `h` has at most two extra neighbours and shared mates in all.  Then there is a colouring: a set `c` of rays without a
right angle with exactly one ray in every base of the list. -/
def OneHigh : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → (Partial.raysOf T).card ≤ 31 →
    3 ≤ (OneException.marked T h).card → OnlyAt x T h → (extraNbrs x T h).card + (sharedMates T h).card ≤ 2 →
    ∃ c : Set V, Cutting.NoRightAngle x c ∧ ∀ t ∈ T, ∃! a, a ∈ t ∧ a ∈ c

/-- **The form for uncolourable lists**: if `h` is the only shared ray with extra ends and lies in at least three bases, it has at least three
extra neighbours and shared mates in all. -/
def ThreeAtHigh : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → (Partial.raysOf T).card ≤ 31 →
    SevenCaps.Uncolourable x T → 3 ≤ (OneException.marked T h).card → OnlyAt x T h →
    3 ≤ (extraNbrs x T h).card + (sharedMates T h).card

open Classical in
/-- **The equivalent form of the text**: at least three bases of the list that miss `h` have a ray orthogonal to `h`. -/
def ThreeMeet : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (h : V), Cutting.IsRays x → (∀ t ∈ T, IsBase x t) → (Partial.raysOf T).card ≤ 31 →
    SevenCaps.Uncolourable x T → 3 ≤ (OneException.marked T h).card → OnlyAt x T h →
    3 ≤ (T.filter fun A => h ∉ A ∧ ∃ w ∈ A, ⟪x h, x w⟫_ℝ = 0).card

end OneHighRay
