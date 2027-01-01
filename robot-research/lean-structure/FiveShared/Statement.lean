import BalancedCuts.Main
import EqualPairs.Odd

/-!
# At least five common rays in every balanced separator: definitions, named inputs, statements (math-model 057zzbj)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `BowTies.IsRays x`: nonzero vectors on different lines; `Orth x a b`: the rays `a`, `b` are at a
right angle; `IsColouring x S c`: `c` is the set of the ones among the rays `S`: no two at a right angle, one in every base that consists of rays of `S`; `BalancedCuts.Base x a b c`: a base; `BalancedCuts.Covered x S v`: some base `v, a, b`
with `a`, `b` in `S`.  **Two sides** are two finite sets `A`, `B` of rays of one family `x`.  Only right angles and bases within `A` and within `B` are ever imposed; between `A \ B` and `B \ A` there may be others.  The common
rays `A ∩ B` are called marks.
-/

open TriangleRules BowTies BalancedCuts

namespace FiveShared

section
variable {V : Type} [DecidableEq V] (x : V → E)

/-- **The two sides agree**: a colouring of `A` and a colouring of `B` with the same values on all common rays. -/
def Agree (A B : Finset V) : Prop := ∃ c d, IsColouring x A c ∧ IsColouring x B d ∧ ∀ v ∈ A, v ∈ B → (v ∈ c ↔ v ∈ d)

/-- The sizes of the text: at most eighteen rays on a side, at most 31 together. -/
structure Fits (A B : Finset V) : Prop where
  left : A.card ≤ 18
  right : B.card ≤ 18
  both : (A ∪ B).card ≤ 31

/-- **The type** of the side `S` on the marks `F`: the sets of marks that are the ones of a colouring of `S`. -/
def typ (S F : Finset V) : Set (Finset V) := {W | W ⊆ F ∧ ∃ c, IsColouring x S c ∧ ∀ v ∈ F, v ∈ c ↔ v ∈ W}

open Classical in
/-- The **uncovered** marks of the side `S`. -/
noncomputable def bare (S F : Finset V) : Finset V := F.filter fun v => ¬Covered x S v

open Classical in
/-- The **covered graph** of the side `S`: its rays in some base of `S`. -/
noncomputable def core (S : Finset V) : Finset V := S.filter fun v => Covered x S v

open Classical in
/-- The unmarked rays of `S` at a right angle to `m`. -/
noncomputable def nbs (S F : Finset V) (m : V) : Finset V := (S \ F).filter fun n => Orth x m n

/-- `a`, `b` are at a right angle within one of the two sides. -/
def SideOrth (A B : Finset V) (a b : V) : Prop := Orth x a b ∧ (a ∈ A ∧ b ∈ A ∨ a ∈ B ∧ b ∈ B)

/-! ### Section 2: the test on one side -/

/-- A pair of marks whose right angle is **not specified** while the side `S` is built: one of them is uncovered on `S`. -/
def Deferred (S F : Finset V) (a b : V) : Prop := a ∈ F ∧ b ∈ F ∧ (¬Covered x S a ∨ ¬Covered x S b)

/-- **`L`**: the sets of marks that respect all specified right angles between marks. -/
def legal (S F : Finset V) : Set (Finset V) := {W | W ⊆ F ∧ ∀ a ∈ W, ∀ b ∈ W, Covered x S a → Covered x S b → ¬Orth x a b}

/-- **`T`**, for the rays `S' ⊆ S`: the sets of marks that are ones of a set `c` of rays of `S'` which meets every base in `S'` and has no specified right angle.  (`S' = S`, or `S` without one ray.) -/
def loose (S S' F : Finset V) : Set (Finset V) := {W | W ⊆ F ∧ ∃ c : Set V, (∀ v ∈ c, v ∈ S') ∧ (∀ a ∈ c, ∀ b ∈ c, Orth x a b → Deferred x S F a b) ∧
  (∀ a ∈ S', ∀ b ∈ S', ∀ d ∈ S', Base x a b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) ∧ ∀ v ∈ F, v ∈ c ↔ v ∈ W}

/-- **`D = L \ T`**. -/
def rest (S F : Finset V) : Set (Finset V) := {W | W ∈ legal x S F ∧ W ∉ loose x S S F}

/-- **`U`**: the words that remain in `D` under clearing any subset of `M`. -/
def upper (S F M : Finset V) : Set (Finset V) := {W | ∀ N ⊆ M, W \ N ∈ rest x S F}

/-- **All tests of section 2** on the side `S` with the marks `F`, if `M` is the set of the marks uncovered on the opposite side. -/
structure Tests (S F M : Finset V) : Prop where
  /-- each mark occurs in a word -/
  one : ∀ v ∈ F, ∃ W ∈ upper x S F M, v ∈ W
  /-- each pair is jointly zero in some word -/
  zero : ∀ v ∈ F, ∀ w ∈ F, ∃ W ∈ upper x S F M, v ∉ W ∧ w ∉ W
  /-- an odd number of words, repetitions allowed, have binary sum 1111 -/
  odd : ∃ L : List (Finset V), Odd L.length ∧ (∀ W ∈ L, W ∈ upper x S F M) ∧ ∀ v ∈ F, Odd (EqualPairs.times L v)
  /-- three words partition the marks outside `M`, each zero on `M`; or `M` is empty and all singletons occur -/
  three : (∃ W : Fin 3 → Finset V, (∀ i, W i ∈ upper x S F M ∧ Disjoint (W i) M) ∧ ∀ v ∈ F, v ∉ M → ∃! i, v ∈ W i) ∨ M = ∅ ∧ ∀ v ∈ F, {v} ∈ upper x S F M
  /-- without any one unmarked ray the side admits a word of `D` -/
  delete : ∀ v ∈ S, v ∉ F → ∃ W ∈ loose x S (S.erase v) F, W ∈ rest x S F

/-! ### Section 3: uncovered marks -/

/-- **The neighbour sets** of the marks among the unmarked rays of the side `S`. -/
structure Neighbours (S F : Finset V) : Prop where
  nonempty : ∀ m ∈ F, (nbs x S F m).Nonempty
  /-- pairwise distance at least three -/
  apart : ∀ m ∈ bare x S F, ∀ n ∈ nbs x S F m, ∀ n' ∈ nbs x S F m, n ≠ n' → ¬Orth x n n' ∧ ∀ w ∈ S, w ≠ m → ¬(Orth x w n ∧ Orth x w n')
  meet : ∀ m ∈ F, ∀ m' ∈ F, m ≠ m' → (nbs x S F m ∩ nbs x S F m').card ≤ 1
  /-- together they contain every unmarked ray of degree two in the covered graph -/
  low : ∀ v ∈ S, v ∉ F → LowDegree x (core x S) v → ∃ m ∈ bare x S F, Orth x m v
  /-- at most one third of the covered order -/
  third : ∀ m ∈ bare x S F, 3 * (nbs x S F m).card ≤ (core x S).card

/-- **What section 3 says for at least two uncovered marks** on the side `S`, if the opposite side is `S'`. -/
structure Several (S S' F : Finset V) : Prop where
  zero : ∅ ∈ typ x S F
  noZero : ∅ ∉ typ x S' F
  other : (bare x S' F).card ≤ 1
  single : ∃ v ∈ F, ∃ w ∈ F, v ≠ w ∧ {v} ∈ typ x S' F ∧ {w} ∈ typ x S' F
  three : (bare x S F).card ≤ 3
  /-- `u = 3`: two of the uncovered marks are singleton choices on the opposite side -/
  ofThree : (bare x S F).card = 3 → ∃ v ∈ bare x S F, ∃ w ∈ bare x S F, v ≠ w ∧ {v} ∈ typ x S' F ∧ {w} ∈ typ x S' F
  /-- `u = 2`, with the covered pair `p`, `q` -/
  ofTwo : ∀ p q, p ≠ q → F \ bare x S F = {p, q} → ¬Orth x p q ∧ ({p} ∈ typ x S F ∨ {q} ∈ typ x S F) ∧ (∃ m ∈ bare x S F, {m} ∈ typ x S' F) ∧
    ({p} ∈ typ x S F → {q} ∈ typ x S F → ∀ m ∈ bare x S F, {m} ∈ typ x S' F)

/-- **The neighbour set of an uncovered mark hits every colouring of the covered graph** with all covered marks zero, if the mark alone is a word of the opposite side. -/
def Hits (S S' F : Finset V) : Prop := ∀ m ∈ bare x S F, {m} ∈ typ x S' F → ∀ c, IsColouring x (core x S) c → (∀ v ∈ F, v ∉ c) → ∃ n ∈ nbs x S F m, n ∈ c

/-! ### What the searches list -/

/-- What sections 1 to 3 show on one side `S` with the opposite side `S'`, for the four marks `F`. -/
structure Side (S S' F : Finset V) : Prop where
  covered : ∀ v ∈ S, v ∉ F → Covered x S v
  neighbours : Neighbours x S F
  tests : Tests x S F (bare x S' F)
  hits : Hits x S S' F
  several : 2 ≤ (bare x S F).card → Several x S S' F

/-- **The pairs of sides that the program for four marks looks for.** -/
structure FourListed (A B : Finset V) : Prop where
  rays : IsRays x
  fits : Fits A B
  marks : (A ∩ B).card = 4
  /-- no common word -/
  apart : ¬Agree x A B
  /-- every ray has degree at least three in the union of the two side graphs -/
  degree : ∀ v ∈ A ∪ B, ¬∃ a b, ∀ w, SideOrth x A B v w → w = a ∨ w = b
  disjoint : Disjoint (bare x A (A ∩ B)) (bare x B (A ∩ B))
  noPlane : ¬∃ n, n ≠ 0 ∧ ∀ v ∈ A ∩ B, inner ℝ n (x v) = 0
  noBase : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ∀ r ∈ A ∩ B, ¬Base x p q r
  left : Side x A B (A ∩ B)
  right : Side x B A (A ∩ B)

/-- **The pairs of sides with three marks that the tests of 054d look for**: `A` forbids all singletons, `B` forbids 000. -/
structure ThreeListed (A B : Finset V) : Prop where
  rays : IsRays x
  fits : Fits A B
  marks : (A ∩ B).card = 3
  apart : ¬Agree x A B
  degree : ∀ v ∈ A ∪ B, ¬∃ a b, ∀ w, SideOrth x A B v w → w = a ∨ w = b
  noPlane : ¬∃ n, n ≠ 0 ∧ ∀ v ∈ A ∩ B, inner ℝ n (x v) = 0
  noOrth : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, ¬Orth x p q
  coveredA : ∀ v ∈ A, v ∉ B → Covered x A v
  /-- all marks are covered on `B`, at most one is uncovered on `A` -/
  coveredB : ∀ v ∈ B, Covered x B v
  oneBare : (bare x A (A ∩ B)).card ≤ 1
  noSingle : ∀ v ∈ A ∩ B, {v} ∉ typ x A (A ∩ B)
  noZero : ∅ ∉ typ x B (A ∩ B)
  singles : ∀ v ∈ A ∩ B, {v} ∈ typ x B (A ∩ B)
  /-- without an uncovered mark of `A` the two others have equal values in every colouring -/
  equal : ∀ m ∈ bare x A (A ∩ B), ∀ c, IsColouring x (A.erase m) c → ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p ≠ m → q ≠ m → (p ∈ c ↔ q ∈ c)
end

/-! ### Computer results, only ever hypotheses -/

/-- **The search of 057zzbj** (`four_sides.cpp`, `four_joins.cpp`, then path signs and the interval test): no two sides with four marks have all the properties of `FourListed`. -/
def FourSearch : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (A B : Finset V), ¬FourListed x A B

/-- **The searches of 054d** (sections 2 and 3 there), in the setting of two sides: none with three marks has all the properties of `ThreeListed`.  057zzbj says that the tests of 054d use only the listed right angles and so
apply to two sides with further right angles between the exclusive parts. -/
def ThreeSearch : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (A B : Finset V), ¬ThreeListed x A B

/-- **Everything that is used and not proved here.** -/
structure Inputs : Prop where
  /-- the searches with 15, 16 and 17 rays behind 051c (00 needs 20 rays), 051e (a forced 0 needs 20 rays) and 053 (rays of one plane) -/
  searches : ThreeOnAPlane.Searches
  /-- 073 -/
  colours : ThreeColours16
  /-- the test of 084d on the graphs of 073 and 073c -/
  four : FourMarksTest
  /-- 057zzbg: an odd cover by colourings on at most eighteen rays (proved in the library EqualPairs from its searches) -/
  odd : EqualPairs.OddThrough18
  /-- 054e -/
  equal : EqualBits
  threeMarks : ThreeSearch
  fourMarks : FourSearch

/-! ### The statements -/

/-- **057zzbj, the theorem**: two sides of at most eighteen rays, at most 31 together, at most four common: some colourings of the sides agree on all common rays. -/
def AtMostFour : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (A B : Finset V), IsRays x → Fits A B → (A ∩ B).card ≤ 4 → Agree x A B

/-- **The separator**: two sides of at most eighteen rays cover a Kochen–Specker system of at most 31 rays, without right angles between the exclusive parts: at least five common rays; with 31 rays both sides have eighteen rays and
exactly five are common. -/
def Separator : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V), IsKS x → Fintype.card V ≤ 31 → A.card ≤ 18 → B.card ≤ 18 → (∀ v, v ∈ A ∨ v ∈ B) →
  (∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬Orth x a b) → 5 ≤ (A ∩ B).card ∧ (Fintype.card V = 31 → A.card = 18 ∧ B.card = 18 ∧ (A ∩ B).card = 5)

open Classical in
/-- **Expansion**: in a Kochen–Specker system of `n ≤ 31` rays every group of `n - 18` to fourteen rays has at least five neighbours outside. -/
def Expansion : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (X : Finset V), IsKS x → Fintype.card V ≤ 31 → Fintype.card V ≤ X.card + 18 → X.card ≤ 14 → 5 ≤ (Finset.univ.filter fun v => v ∉ X ∧ ∃ a ∈ X, Orth x a v).card

/-- **Two groups apart**: two disjoint groups of at least `n - 18` rays without a right angle between them leave at least five rays outside both. -/
def TwoGroups : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (X Y : Finset V), IsKS x → Fintype.card V ≤ 31 → Disjoint X Y → Fintype.card V ≤ X.card + 18 → Fintype.card V ≤ Y.card + 18 →
  (∀ a ∈ X, ∀ b ∈ Y, ¬Orth x a b) → 5 ≤ ((X ∪ Y)ᶜ).card

end FiveShared
