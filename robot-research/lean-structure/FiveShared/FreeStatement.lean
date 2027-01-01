import FiveShared.Statement
import EvenBases.Statement
import ParityBlocks.Statement

/-!
# At least five free bits after imposing the common bases: definitions, named input, statements (math-model 057zzbl)

Definitions only.  Theorems: `Form.lean`, `Free.lean`.  The setting is that of `Statement.lean`.  `R` is always the set of common rays, `T` a list of bases among them; `mult T v`: the number of members of `T` with `v`.
-/

open TriangleRules BowTies BalancedCuts
open EvenBases (mult)
open ParityBlocks (Bases)

namespace FiveShared

section
variable {V : Type} [DecidableEq V] (x : V → E)

/-- **Four marks are kept** (section 2): every omitted mark is in exactly one base of the list, whose two other rays are kept. -/
structure Kept (R : Finset V) (T : Finset (Finset V)) (F : Finset V) : Prop where
  sub : F ⊆ R
  card : F.card = 4
  omit' : ∀ o ∈ R, o ∉ F → mult T o = 1 ∧ ∃ a ∈ F, ∃ b ∈ F, {o, a, b} ∈ T

/-- **Five marks, one base `t`** (section 3): on the first side `A` exactly one base choice is possible with both free marks zero, and both free marks are covered; on `B` at most one mark is uncovered. -/
def ShapeFive (A B R : Finset V) (T : Finset (Finset V)) : Prop := ∃ t, T = {t} ∧ (∃ i ∈ t, ∀ j ∈ t, {j} ∈ typ x A R ↔ j = i) ∧ (∀ y ∈ R, y ∉ t → Covered x A y) ∧ (bare x B R).card ≤ 1

/-- **Six marks, two bases with the common ray `u`**, and the free mark `y` (section 3): on `A` the choice of `u` forces `y` to one, on `B` to zero; `y` is covered on `A` and not at a right angle to `u`. -/
def ShapeMeet (A B R : Finset V) (T : Finset (Finset V)) : Prop := ∃ t s u y, t ≠ s ∧ T = {t, s} ∧ t ∩ s = {u} ∧ y ∉ t ∪ s ∧ R = insert y (t ∪ s) ∧ (∀ c, IsColouring x A c → u ∈ c → y ∈ c) ∧
  (∀ d, IsColouring x B d → u ∈ d → y ∉ d) ∧ Covered x A y ∧ ¬Orth x u y

/-- **Six marks, two disjoint bases** (section 4): at most four words on the side `A`. -/
def ShapeApart (A R : Finset V) (T : Finset (Finset V)) : Prop := ∃ t s, t ≠ s ∧ T = {t, s} ∧ Disjoint t s ∧ R = t ∪ s ∧ (typ x A R).ncard ≤ 4

/-- **Seven marks, a path of three bases** (section 4): the base `{i, p, w}` meets the disjoint bases `t` and `s` in `i` and `p`; at most four words on the side `A`. -/
def ShapePath (A R : Finset V) (T : Finset (Finset V)) : Prop := ∃ t s m i p w, T = {t, s, m} ∧ Disjoint t s ∧ i ∈ t ∧ p ∈ s ∧ m = {i, p, w} ∧ w ∉ t ∪ s ∧ R = insert w (t ∪ s) ∧ (typ x A R).ncard ≤ 4

/-- One of the four cases. -/
def Shape (A B R : Finset V) (T : Finset (Finset V)) : Prop := ShapeFive x A B R T ∨ ShapeMeet x A B R T ∨ ShapeApart x A R T ∨ ShapePath x A R T

/-- **The pairs of sides that the programs of 057zzbl look for**; `A` is the first side of section 3, the chosen side of section 4. -/
structure FreeListed (A B R : Finset V) (T : Finset (Finset V)) : Prop where
  rays : IsRays x
  fits : Fits A B
  marks : A ∩ B = R
  bases : Bases x T
  sub : ∀ t ∈ T, t ⊆ R
  card : R.card = T.card + 4
  apart : ¬Agree x A B
  degree : ∀ v ∈ A ∪ B, v ∉ R → ¬∃ a b, ∀ w, SideOrth x A B v w → w = a ∨ w = b
  /-- a mark in at most one of the bases has an unmarked neighbour on each side -/
  contact : ∀ m ∈ R, mult T m ≤ 1 → (nbs x A R m).Nonempty ∧ (nbs x B R m).Nonempty
  /-- every projection to four marks passes all tests of 057zzbj, sections 1 to 3, on both sides -/
  projections : ∀ F, Kept R T F → Side x A B F ∧ Side x B A F ∧ (¬∃ n, n ≠ 0 ∧ ∀ v ∈ F, inner ℝ n (x v) = 0) ∧ ∀ p ∈ F, ∀ q ∈ F, ∀ r ∈ F, ¬Base x p q r
  shape : Shape x A B R T
end

/-- **The searches of 057zzbl** (`projected_cuts.cpp`, `paired_bases.cpp`, then path signs, the interval test and the forbidden fourteen rays of 054e; a hypothesis): no pair of sides has all the properties of `FreeListed`. -/
def FreeSearch : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (A B R : Finset V) (T : Finset (Finset V)), ¬FreeListed x A B R T

/-- **057zzbl, the theorem**: if the number of common rays is at most four more than the number of bases in a list `T` among them (for example all geometric bases), the two sides agree. -/
def FreeMarks : Prop := ∀ {V : Type} [DecidableEq V] (x : V → E) (A B : Finset V) (T : Finset (Finset V)), IsRays x → Fits A B → Bases x T → (∀ t ∈ T, t ⊆ A ∩ B) → (A ∩ B).card ≤ T.card + 4 → Agree x A B

/-- **The separator**: two sides of at most eighteen rays cover a Kochen–Specker system of at most 31 rays without right angles between the exclusive parts: `r - t ≥ 5`.  With 31 rays exactly five rays are common and no base; with 30 rays five
and no base, or six and at most one base. -/
def FreeSeparator : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] (x : V → E) (A B : Finset V) (T : Finset (Finset V)), IsKS x → Fintype.card V ≤ 31 → A.card ≤ 18 → B.card ≤ 18 → (∀ v, v ∈ A ∨ v ∈ B) →
  (∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬Orth x a b) → Bases x T → (∀ t ∈ T, t ⊆ A ∩ B) →
  T.card + 5 ≤ (A ∩ B).card ∧ (Fintype.card V = 31 → (A ∩ B).card = 5 ∧ T.card = 0) ∧ (Fintype.card V = 30 → (A ∩ B).card = 5 ∧ T.card = 0 ∨ (A ∩ B).card = 6 ∧ T.card ≤ 1)

end FiveShared
