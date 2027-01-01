import EqualPairs.Statement
import EqualPairs.OddStatement
import SelectionCode.FourBits
import BalancedCuts.Statement
import SingleBit.Statement
import ParityBlocks.Main

/-!
# Any two columns through 31 rays, and four bits across a balanced cut: definitions and statements (math-model 057zzbh, 057zzbi)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x`: all right angles between the
rays `x v`; `RealRays x`: nonzero vectors on different lines; `IsKS x`: such vectors without a colouring; `used T`, `mult T v`: the rays in some member of `T`, and the number of members with `v`; `mates T v`: the
other rays of the members with `v`; `excess T v`: the sum of `mult - 2` over these; `single T`, `privates T v`: the rays in one member only, and the number of these among the mates of `v`; `Bases x T`: the members of `T` are bases of the rays `x` (not always all); `boundary T`: the rays in an odd number of members;
`colourings x`: the sets of rays with one ray in every basis and no right angle; `rowOff v w t`: the row of `t` without the columns `v`, `w`; `RayCritical x`: `IsKS x`, and deleting any ray leaves a colouring;
`Sides x A B`: two proper sets of rays with union everything, and every right angle inside one of them; `SideCol x S c`: `c` is a colouring of the rays `S`; `bases G`: all triangles of `G`;
`lam T v`: the label of `v`; `rk T R`: the dimension of the span of the labels of `R`; `cutMatrix T K C D`: the matrix over `K` of the code of the parities across a cut `C`, `D` of the sites;
`strings T R`: the values on `R` of the words of the code.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases (mult used row mates numFour)
open ParityBlocks

namespace TwoColumns

/-! ### Two columns: 057zzbh -/

section
variable {V : Type} [DecidableEq V]

/-- **A smallest list with a boundary of two rays** (section 1, with 057zzbd, section 1, and 057zzbe, section 1): all that the generator of the lists uses.  `t = T.card` bases on `n = (used T).card` rays. -/
structure PairList (x : V → E) (T : Finset (Finset V)) : Prop where
  base : Bases x T
  two : (boundary T).card = 2
  /-- the smallest, over all pairs -/
  least : ∀ T', Bases x T' → (boundary T').card = 2 → T.card ≤ T'.card
  /-- no smaller sublist has a boundary of at most two rays -/
  inner : ∀ T' ⊆ T, T'.Nonempty → T' ≠ T → 3 ≤ (boundary T').card
  /-- no basis, listed or not, contains both terminals (a right angle of the two without its third ray is allowed) -/
  apart : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ t, (orthGraph x).IsNClique 3 t → ¬(v ∈ t ∧ w ∈ t)
  /-- the terminals have no common mate in the listed bases -/
  mates : ∀ v ∈ boundary T, ∀ w ∈ boundary T, v ≠ w → ∀ u, ¬(u ∈ EvenBases.mates T v ∧ u ∈ EvenBases.mates T w)
  /-- a terminal is in one or three of the bases, or in five if there are at least 31 rays -/
  terminal : ∀ v ∈ boundary T, mult T v = 1 ∨ mult T v = 3 ∨ mult T v = 5 ∧ 31 ≤ (used T).card
  /-- every other ray is twofold or fourfold -/
  rest : ∀ v ∈ used T, v ∉ boundary T → mult T v = 2 ∨ mult T v = 4
  even : Even T.card
  six : 6 ≤ T.card
  five : T.card + 5 ≤ (used T).card
  /-- `n = (3t - r - s + 4 - 2k)/2` -/
  count : 2 * (used T).card + ∑ v ∈ boundary T, mult T v + 2 * numFour T = 3 * T.card + 4
  /-- the two bounds for every ray `v`: `n ≥ 1 + 6r + 2d` and `t ≥ 5r + 2d - (p - m)`, the second strict for `p > m`; `p` rays are in one basis only, `m` of them mates of `v` -/
  star : ∀ v ∈ used T, 1 + 6 * (mult T v : ℤ) + 2 * SingleBit.excess T v ≤ (used T).card ∧
    5 * (mult T v : ℤ) + 2 * SingleBit.excess T v ≤ T.card + ((single T).card - privates T v) ∧
    (privates T v < (single T).card → 5 * (mult T v : ℤ) + 2 * SingleBit.excess T v < T.card + ((single T).card - privates T v))

/-- **What section 1 leaves**: 31 real rays with such a list, on all but `m` of them; every new ray is in a basis and has three right angles; without any one new ray there is a colouring. -/
structure Left [Fintype V] (x : V → E) (T : Finset (Finset V)) (m : ℕ) : Prop where
  rays : RealRays x
  card : Fintype.card V = 31
  list : PairList x T
  new : (used T).card + m = 31
  basis : ∀ y ∉ used T, ∃ t, (orthGraph x).IsNClique 3 t ∧ y ∈ t
  degree : ∀ y ∉ used T, 3 ≤ ((orthGraph x).neighborSet y).ncard
  others : ∀ y ∉ used T, ∃ S : Finset V, y ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) ∧ ∀ t, (orthGraph x).IsNClique 3 t → y ∉ t → ∃ a ∈ t, a ∈ S

/-- Section 3, first case: a new ray completes two old rays, not both terminals, to a basis. -/
def Completes (x : V → E) (T : Finset (Finset V)) : Prop := ∃ y ∉ used T, ∃ a ∈ used T, ∃ b ∈ used T, (orthGraph x).IsNClique 3 {y, a, b} ∧ ¬(a ∈ boundary T ∧ b ∈ boundary T)

/-- Section 3, second case: the three new rays are a basis, and it is the only basis with a new ray. -/
def NewBasis (x : V → E) (T : Finset (Finset V)) : Prop := ∃ t, (orthGraph x).IsNClique 3 t ∧ (∀ v, v ∈ t ↔ v ∉ used T) ∧ ∀ s, (orthGraph x).IsNClique 3 s → s = t ∨ ∀ v ∈ s, v ∈ used T

/-- Section 3, third case: a path `y, z, w` of new rays; the only bases with new rays are `a, y, z` and `b, z, w`; the anchors `a`, `b` are different, not at a right angle, and `z` is their only common neighbour. -/
def NewPath (x : V → E) (T : Finset (Finset V)) : Prop := ∃ y z w a b, (∀ v, v ∉ used T ↔ v = y ∨ v = z ∨ v = w) ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ a ∈ used T ∧ b ∈ used T ∧ a ≠ b ∧
  (orthGraph x).IsNClique 3 {a, y, z} ∧ (orthGraph x).IsNClique 3 {b, z, w} ∧ ¬(orthGraph x).Adj y w ∧ ¬(orthGraph x).Adj a b ∧ (∀ u, (orthGraph x).Adj a u → (orthGraph x).Adj b u → u = z) ∧
  ∀ s, (orthGraph x).IsNClique 3 s → s = {a, y, z} ∨ s = {b, z, w} ∨ ∀ v ∈ s, v ∈ used T

end

/-! ### The searches of 057zzbh, only ever hypotheses -/

/-- **057zzbe, section 1, the last sentence**: the sign and log tests exclude every list on 29 rays, for all real rays. -/
def List29 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → PairList x T → (used T).card ≠ 29

/-- **Section 2, full support**: a list on all 31 rays: there is a colouring. -/
def Full31 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Left x T 0 → (colourings x).Nonempty

/-- **Section 2, one new ray.** -/
def OneNew : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Left x T 1 → (colourings x).Nonempty

/-- **Section 3, one new ray completes two old rays.** -/
def ThreeNewCompletes : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Left x T 3 → Completes x T → (colourings x).Nonempty

/-- **Section 3, the three new rays form a basis.** -/
def ThreeNewBasis : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Left x T 3 → NewBasis x T → (colourings x).Nonempty

/-- **Section 3, a path of new rays.** -/
def ThreeNewPath : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Left x T 3 → NewPath x T → (colourings x).Nonempty

/-- **All that 057zzbh uses of other texts and of its own programs.** -/
structure PairInputs : Prop where
  /-- 057zzaq: full binary rank through 31 rays -/
  full : IntegralRank.FullBinary
  /-- 057zzbc: no boundary of one ray through 31 rays -/
  single : EqualPairs.NoSingleton
  /-- 057zzbd: boundaries of two rays on at most 27 rays -/
  first : EqualPairs.FirstPairs
  /-- 057zzbe: the same in uncolourable systems on at most 30 rays -/
  large : EqualPairs.LargePairs
  /-- 057zzbf: the extensions of the eight configurations -/
  extend : EqualPairs.ComponentBound
  list29 : List29
  full31 : Full31
  one : OneNew
  completes : ThreeNewCompletes
  basis : ThreeNewBasis
  path : ThreeNewPath

/-! ### The theorems of 057zzbh -/

/-- **057zzbh, the theorem**: in an uncolourable system on at most 31 rays the rows of any list of bases stay independent over two elements when any two columns are deleted. -/
def AnyTwo : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (T : Finset (Finset V)), Fintype.card V ≤ 31 → IsKS x → Bases x T → ∀ v w : V, LinearIndependent (ZMod 2) fun t : T => EqualPairs.rowOff v w t.1

/-- **Equivalently**: all parities of the bases and any two ray bits can be prescribed together. -/
def AnyTwoBits : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 31 → IsKS x → ∀ (c : Finset V → ZMod 2) (v w : V) (α β : ZMod 2), v ≠ w →
  ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ u ∈ t, g u = c t) ∧ g v = α ∧ g w = β

/-- **The labels of 082b are nonzero and pairwise different.** -/
def DistinctLabels : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Fintype.card V ≤ 31 → IsKS x →
  (∀ v, SelectionCode.lam (TwoThreefold.bases (orthGraph x)) v ≠ 0) ∧ Function.Injective (SelectionCode.lam (TwoThreefold.bases (orthGraph x)))

/-- **The corollary**: through 30 rays three different rays with labels of sum zero are a basis, or no two of them are at a right angle. -/
def ThreeLabels : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Fintype.card V ≤ 30 → IsKS x → ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r →
  SelectionCode.lam (TwoThreefold.bases (orthGraph x)) p + SelectionCode.lam (TwoThreefold.bases (orthGraph x)) q + SelectionCode.lam (TwoThreefold.bases (orthGraph x)) r = 0 →
  (orthGraph x).Adj p q ∧ (orthGraph x).Adj p r ∧ (orthGraph x).Adj q r ∨ ¬(orthGraph x).Adj p q ∧ ¬(orthGraph x).Adj p r ∧ ¬(orthGraph x).Adj q r

/-! ### Four bits: 057zzbi -/

/-- The six places of the table of section 5: the fourth mark `x`, and the end `j` of the triple that is one with it.  (`H` is 17.) -/
def six : List (Fin 18 × Fin 18) := [(5, 2), (8, 17), (9, 1), (14, 17), (15, 1), (16, 2)]

/-- **What section 5 leaves** (condition (1)): the side `A` is the eighteen rays `f` of 057zzaz; the common rays are its three terminals 1, 2, 17 and the ray `m`; whenever a colouring of `B` has an odd number of the three
terminals, it has exactly `j` and `m` of the four common rays.  All rays of `B` but the terminals other than `j` are in bases of `B`, and the rays of `B` outside `A` have three right angles there. -/
structure Opposite {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V) (f : Fin 18 → V) (m j : Fin 18) : Prop where
  rays : RealRays x
  inj : Function.Injective f
  placed : Placed eleven fun i => x (f i)
  left : A = Finset.univ.image f
  place : (m, j) ∈ six
  common : A ∩ B = {f 1, f 2, f 17, f m}
  small : B.card ≤ 17
  cross : ∀ a b, (orthGraph x).Adj a b → a ∈ A ∧ b ∈ A ∨ a ∈ B ∧ b ∈ B
  covered : ∀ v ∈ B, v ∉ A ∨ v = f m ∨ v = f j → ∃ t, (orthGraph x).IsNClique 3 t ∧ v ∈ t ∧ t ⊆ B
  degree : ∀ v ∈ B, v ∉ A → 3 ≤ ((orthGraph x).neighborSet v ∩ B).ncard
  one : ∀ c, SelectionCode.SideCol x B c → (f 1 ∈ c ↔ (f 2 ∈ c ↔ f 17 ∈ c)) → ∀ v ∈ A ∩ B, v ∈ c ↔ v = f j ∨ v = f m

/-- **The search of section 6** (`low_degree_mates.cpp`, `cut_opposite.cpp`, `cut_glue.py`, `three_separation.cpp`): there are no such two sides. -/
def OppositeSearch : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V) (f : Fin 18 → V) (m j : Fin 18), ¬Opposite x A B f m j

/-- **All that 057zzbi uses of other texts and of its own programs, besides 057zzbh.** -/
structure CutInputs : Prop where
  /-- 057zzay: the lists for boundaries of one or two rays through 24 rays -/
  pairs : PairLists
  /-- 057zzaz: the lists for boundaries of three or four rays through 18 rays -/
  prism : PrismLists
  /-- the searches behind 051c, 051e and 053 -/
  searches : ThreeOnAPlane.Searches
  /-- 073 and 073c, used by 057zzbg -/
  s16 : ThreeColours.Search16
  s17 : ThreeColours.Search17
  s18 : ThreeColours.Search18
  /-- 054d: at least four common rays -/
  common : SelectionCode.FourCommon
  /-- 054e: two rays with equal values in all colourings need 17 rays -/
  equal : BalancedCuts.EqualBits
  opposite : OppositeSearch

/-- **057zzbi, the theorem**: a ray-critical system of at most 31 rays, two sides with at most eighteen rays each, the common rays included: at least four of the labels of the common rays are independent. -/
def FourBits : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V), OneCut.RayCritical x → Fintype.card V ≤ 31 → SelectionCode.Sides x A B → A.card ≤ 18 → B.card ≤ 18 →
  4 ≤ SelectionCode.rk (TwoThreefold.bases (orthGraph x)) (A ∩ B)

/-- **In the words of the text**: some four common rays can be given any bits by words with even parity on every basis; and with all parities as prescribed. -/
def FourFree : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V), OneCut.RayCritical x → Fintype.card V ≤ 31 → SelectionCode.Sides x A B → A.card ≤ 18 → B.card ≤ 18 →
  ∃ U ⊆ A ∩ B, U.card = 4 ∧ ∀ (c : Finset V → ZMod 2) (s : V → ZMod 2), ∃ g : V → ZMod 2, (∀ t, (orthGraph x).IsNClique 3 t → ∑ v ∈ t, g v = c t) ∧ ∀ v ∈ U, g v = s v

/-- **The consequence for cuts of the sites** (082b): at most eighteen rays on each side: the matrix has rank at least sixteen over every field, and the common rays have at least sixteen strings. -/
def RankSixteen : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E) (C D : Finset (Finset V)), OneCut.RayCritical x → Fintype.card V ≤ 31 →
  C ∪ D = SelectionCode.sites (orthGraph x) (TwoThreefold.bases (orthGraph x)) → (C.biUnion id).card ≤ 18 → (D.biUnion id).card ≤ 18 →
  (∀ (K : Type) [Field K], 16 ≤ (SelectionCode.cutMatrix (TwoThreefold.bases (orthGraph x)) K C D).rank) ∧ 16 ≤ Nat.card (SelectionCode.strings (TwoThreefold.bases (orthGraph x)) (C.biUnion id ∩ D.biUnion id))

end TwoColumns
