import FiveOnAPlane.Main

/-!
# Five more rays still cannot force a one: definitions (math-model 051h and 051i)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space).  From `BowTies`: `IsRays y` (nonzero vectors on different lines),
`Orth y a b` (a right angle), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a right
angle, one in every base that consists of rays of `S`; all right angles and all bases count).  From `ThreeOnAPlane`:
`HasCopy y n X l` (the rays `y` contain the vectors `X 0, ..., X (n-1)` up to an orthogonal map and lengths; `l i` is the
ray with the label `i`).  From `ForcedOne`: `AlwaysOne y u` (`u` is 1 in every colouring).

The four starting systems:
* `FifteenActive.ex`, labels 0 to 19: the twenty rays with a forced 0 (the ray 19), 051e;
* `TwoZeros.vec20`, labels 0 to 19: the twenty rays that forbid 00 on 17 and 18, 051c;
* `ThreeOnAPlane.exB`, labels 0 to 19: the twenty rays with three rays of a plane that cannot all be 0, 053;
* `FiveOnAPlane.ex13`, labels 0 to 20: the 21 rays with five rays of a plane that cannot all be 0, 053b.
-/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeOnAPlane

namespace FiveMoreRays

/-- **Every ray of the set `S` can be 0**: for each `u` in `S` some colouring of the rays `S` gives 0 to `u`. -/
def EveryZero {Y : Type} (y : Y → E) (S : Set Y) : Prop := ∀ u ∈ S, ∃ c, IsColouring y S c ∧ u ∉ c

/-- **`m` more rays cannot force a one on the vectors `X 0, ..., X (n-1)`**: in every system of at most `n + m` rays that
contains a copy of these vectors, every ray, old or new, is 0 in some colouring of the whole system. -/
def StaysFree (m n : ℕ) (X : ℕ → E) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (l : ℕ → Y), IsRays y → HasCopy y n X l → Fintype.card Y ≤ n + m →
    ∀ u, ∃ c, IsColouring y Set.univ c ∧ u ∉ c

/-! ### A least counterexample and its extensions (051h, sections 1 and 2) -/

/-- **A least counterexample**: the set `M` of rays contains `S` and at most `m` more; `u` is 1 in every colouring of `M`;
but in every smaller set between `S` and `M` every ray can be 0. -/
structure Least {Y : Type} (y : Y → E) (S M : Set Y) (m : ℕ) (u : Y) : Prop where
  sub : S ⊆ M
  small : (M \ S).ncard ≤ m
  mem : u ∈ M
  stuck : ∀ c, IsColouring y M c → u ∈ c
  free : ∀ T, S ⊆ T → T ⊆ M → T ≠ M → EveryZero y T

/-- A ray outside `T` can be *constructed* from `T`: it is at a right angle to two rays of `T`. -/
def Constructible {Y : Type} (y : Y → E) (T : Set Y) (r : Y) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Orth y r a ∧ Orth y r b

/-- *At most two partners*: for each `u` in `T` there are no three rays of `T` that are all 1 whenever `u` is 0 (a weak form
of fact 3 and of the first half of fact 1 of the text). -/
def FewPartners {Y : Type} (y : Y → E) (T : Set Y) : Prop :=
  ∀ u ∈ T, ∀ a ∈ T, ∀ b ∈ T, ∀ d ∈ T, a ≠ b → a ≠ d → b ≠ d →
    ∃ c, IsColouring y T c ∧ u ∉ c ∧ (a ∉ c ∨ b ∉ c ∨ d ∉ c)

/-- What the text uses of facts 1 and 2 for five more rays.  *Two pairs*: from any two pairs of rays one can choose one ray of
each pair such that both can be 0.  *Three rays*: for `u` and `h`, some colouring with `u` at 0 has `h` at 0, or it has a 0 in
each of two given pairs that do not contain `h`. -/
structure TwoPairs {Y : Type} (y : Y → E) (T : Set Y) : Prop where
  both : ∀ a ∈ T, ∀ a' ∈ T, ∀ b ∈ T, ∀ b' ∈ T, a ≠ a' → b ≠ b' →
    ∃ c, IsColouring y T c ∧ (a ∉ c ∨ a' ∉ c) ∧ (b ∉ c ∨ b' ∉ c)
  prescribed : ∀ u ∈ T, ∀ h ∈ T, ∀ a ∈ T, ∀ a' ∈ T, ∀ b ∈ T, ∀ b' ∈ T, a ≠ a' → b ≠ b' → h ≠ a → h ≠ a' → h ≠ b → h ≠ b' →
    ∃ c, IsColouring y T c ∧ u ∉ c ∧ (h ∉ c ∨ (a ∉ c ∨ a' ∉ c) ∧ (b ∉ c ∨ b' ∉ c))

/-! ### Consequences for a system with a forced one (051h, 051i) -/

/-- **The ray `v` is forced to 0 by the rays `T` alone**: it is 0 in every colouring of `T`. -/
def ForcedIn {Y : Type} (y : Y → E) (T : Set Y) (v : Y) : Prop := ∀ c, IsColouring y T c → v ∉ c

/-- **The uniqueness of 051f**, only ever a hypothesis: twenty rays that forbid 00 on two of them are the twenty rays of 051c, up
to an orthogonal map and lengths.  (The text of 051f also says that the marked pair is the marked pair there; not needed.) -/
def OnlyOneTwoZeros : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (a b : Y), IsRays y → Fintype.card Y = 20 → a ≠ b → OneCut.ForbidsZeroZero y a b →
    ∃ l : ℕ → Y, HasCopy y 20 TwoZeros.vec20 l

end FiveMoreRays
