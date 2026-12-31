import TwentyFiveExtra.Statement

/-!
# The rows of 056t that are excluded

Text: `math-model/base-types/056t-twenty-five-extra-pairs.md`, sections 1, 2, 3 and 5.  Vocabulary of `TwentyFiveExtra.Statement` and `BlockedCandidates.Statement`:
`System x G T`: twelve bases `T` on 29 rays, each ray in one or two bases, uncolourable, critical, with the coordinates `x`; `numExtra G T` the number of right angles outside the
bases; a *centre* (`Shared T v`) is a ray in two bases; `ex G T v` (`m` of the text) the number of the right angles of `v` outside the bases; `OfType T v i j` the code `ij` of a centre
(`i` and `j` other centres in its two bases); `ones G T t` the number of the rays of the base `t` that are in no other base and have `m = 1`; `ends G T = (M, H)`;
`codes T` the numbers of centres of the codes `00, 10, 11, 20, 21, 22`; `FiveRing T` lines 1 and 2 of `flat12.txt`; `RowsExcluded`: none of the rows left by 056r occurs.
-/

namespace ExcludedRows

open TriangleRules SinksCandidates FlatBudget TwentyFiveExtra
open NoFourfold (Shared)
open ReflectedRepairs (ex OfType RayCritical)
open BlockedCandidates (FiveRing codes ones ThreeWinners jText)

/-- **Line 2 is excluded.** -/
def LineTwoExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T → numExtra G T = 24 →
  ¬(codes T = [0, 0, 1, 2, 4, 0] ∧ ends G T ∈ rows2)

/-- The first kind of row that is left, on line 1: `H = 0` and `M` is 6 or 7; both centres of code `11` have `m = 1`, the centres of code `2 j` have `m ≤ 2 - j`; a ray with `m = 1`
that is in one base only never lies in a base with a centre of code other than `11`, and for `M = 6` in no base with a centre. -/
def FewOnes {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (ends G T = (6, 0) ∨ ends G T = (7, 0)) ∧
    (∀ v, Shared T v → (OfType T v 1 1 → ex G T v = 1) ∧ ∀ j ≤ 2, OfType T v 2 j → ex G T v + j ≤ 2) ∧
    ∀ t ∈ T, (∃ v ∈ t, Shared T v ∧ (ends G T = (6, 0) ∨ ¬OfType T v 1 1)) → ones G T t = 0

/-- The second kind, on line 1: a base whose three rays are in no other base and have `m = 1`. -/
def ThreeOnes {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (ends G T = (6, 1) ∨ ends G T = (7, 0) ∨ ends G T = (8, 0)) ∧ ∃ t ∈ T, ones G T t = 3

/-- What is left at `E = 24`. -/
def Rest {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  FiveRing T ∧ codes T = [0, 0, 2, 2, 2, 1] ∧ (FewOnes G T ∨ ThreeOnes G T)

/-- **All rows but these two kinds are excluded.** -/
def OnlyRest : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T → numExtra G T = 24 → LastRow G T → Rest G T

/-- The hypothesis that is left of `RowsExcluded`. -/
def RestExcluded : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T → numExtra G T = 24 → ¬Rest G T

/-- 056t with these rows left. -/
def TwentyFiveOrRest : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), System x G T →
  25 ≤ numExtra G T ∨ (numExtra G T = 24 ∧ Rest G T)

end ExcludedRows
