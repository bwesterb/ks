import HeightSupports.Moving
import HeightSupports.Intervals
import TwoHighStars.Statement

/-!
# The active problem around a threefold ray at twelve bases: definitions (math-model 056ba, 056bb, 056bd)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` is Euclidean 3-space; `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph
of ALL right angles.  From `TwoThreefold` (056n): `bases G`: ALL triangles; `mul G v`: the number `r(v)` of bases through `v`; `load G v`: `k(v)`;
`Twelve x`: `IsKS x`, every ray needed, at most thirty rays, exactly twelve bases; `NoSquare`: no ring of four.
From `CommonMate` (056y): `Mate`, `Extra`: at a right angle and in a / in no common base; `Act G o v`: `v` is not `o` and not at a right angle to it.
From `HeightSupports` (056bc): `away G o`: the bases that miss `o`; `mulAway G o v`: how many of them contain `v`; `loadF G o F v`: the number `k_F(v)`;
`rulesOf g`: the three rules for squared cosines (sum over a base, sum over a pair, path); `forbidSize`, `forceSize`: the sizes `i(v)`, `j(v)` of the
least supports; `B`: the table of 027h.  From `TwoHighStars` (056v): `AtMostOne`.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports

namespace ActiveProblem

/-! ### 1. The systems -/

section
variable {V : Type} [Fintype V] (x : V → E) (o : V)

/-- **The situation**, `o` is the ray `X` of the texts: no colouring, twelve bases, `X` in three of them, every other ray in one or two.  A neighbour of `X`
is in at most one of the nine bases that miss `X`, and no two such neighbours are at a right angle to each other.  This covers the two cases of the
texts: all neighbours of `X` private (`Setting.of_private`), and exactly one ordinary neighbour, a mate (056bc section 4, `Setting.of_one_mate`). -/
structure Setting : Prop where
  ks : IsKS x
  twelve : (bases (orthGraph x)).card = 12
  three : mul (orthGraph x) o = 3
  low : ∀ v, v ≠ o → mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2
  once : ∀ h, (orthGraph x).Adj o h → mulAway (orthGraph x) o h ≤ 1
  apart : ∀ h h', (orthGraph x).Adj o h → (orthGraph x).Adj o h' → 1 ≤ mulAway (orthGraph x) o h → 1 ≤ mulAway (orthGraph x) o h' → ¬(orthGraph x).Adj h h'

/-- The *ordinary* rays of the nine bases: in two of the bases that miss `X`. -/
noncomputable def ordinary : Finset V := Finset.univ.filter fun v => mulAway (orthGraph x) o v = 2

/-- **All ordinary rays are in one component**: from each to each other there is a chain of ordinary rays, two successive ones in a common base that
misses `X`. -/
def Connected : Prop := ∀ u ∈ ordinary x o, ∀ v ∈ ordinary x o,
  Relation.ReflTransGen (fun a b => b ∈ ordinary x o ∧ ∃ t ∈ away (orthGraph x) o, a ∈ t ∧ b ∈ t) u v

/-- The *loose* bases: among the nine, those without an ordinary ray. -/
noncomputable def loose : Finset (Finset V) := (away (orthGraph x) o).filter fun t => ∀ v ∈ t, v ∉ ordinary x o

end

/-- The number `E` of *extra pairs*: right angles in no base. -/
noncomputable def extraPairs {V : Type} [Fintype V] (x : V → E) : ℕ :=
  ((orthGraph x).edgeFinset.filter fun e => ∀ t ∈ bases (orthGraph x), ¬∀ v ∈ e, v ∈ t).card

/-- **The code** of an ordinary ray: for each of its two bases the number of other ordinary rays in it.  (The text writes `ij` with `i ≥ j`.) -/
noncomputable def code {V : Type} [Fintype V] (x : V → E) (o : V) (v : V) : Multiset ℕ :=
  ((away (orthGraph x) o).filter fun t => v ∈ t).val.map fun t => (t.filter fun u => u ≠ v ∧ u ∈ ordinary x o).card

/-- **056z, as it is used** (computer-assisted there): in a ray-critical uncolourable family of 29 or 30 rays with exactly twelve bases a right angle in no
base does not have multiplicities three and two. -/
def NoExtraThreeTwo : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Twelve x → 29 ≤ Fintype.card V → ∀ v w, Extra (orthGraph x) v w → mul (orthGraph x) v = 3 →
    mul (orthGraph x) w ≠ 2

/-! ### 2. The active problem as a finite problem

`B`: triples of labels (the nine bases away from `X`); `P`: the inactive labels (*slots*: the neighbours of `X`); `F`: the retained extra pairs. -/

section
variable {L : Type} (B : Finset (Finset L)) (P : Finset L) (F : SimpleGraph L)

/-- Different labels of one triple. -/
def Mates (a b : L) : Prop := a ≠ b ∧ ∃ t ∈ B, a ∈ t ∧ b ∈ t

/-- `r(a)`: the number of triples with the label `a`. -/
noncomputable def times (a : L) : ℕ := (B.filter fun t => a ∈ t).card

/-- **`k_F(a)`**: the number of ordinary mates plus the sum of `r` over the partners in `F`. -/
noncomputable def count [Fintype L] (a : L) : ℕ :=
  (Finset.univ.filter fun b => Mates B a b ∧ times B b = 2).card + ∑ b with F.Adj a b, times B b

/-- A **choice**: active labels, exactly one in each triple. -/
def Choice (c : Set L) : Prop := (∀ a ∈ c, a ∉ P) ∧ ∀ t ∈ B, ∃! a, a ∈ t ∧ a ∈ c

/-- The **retained graph** on the labels and the pole `none` (`X`): the pairs in the triples, the pairs of `F`, and `X` with each slot. -/
def retained : SimpleGraph (Option L) where
  Adj
    | none, none => False
    | none, some a => a ∈ P
    | some a, none => a ∈ P
    | some a, some b => Mates B a b ∨ F.Adj a b
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact h.imp (fun ⟨h1, t, h2, h3, h4⟩ => ⟨h1.symm, t, h2, h4, h3⟩) fun h => h.symm⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact h.elim (fun h => h.1 rfl) fun h => F.loopless.irrefl a h⟩

/-- The triples as sets of vertices of the retained graph. -/
def lift : Finset (Finset (Option L)) := B.map ⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩

/-- **What the interval tests use** (`squared_intervals.hpp`, and `active_support.hpp` of 056bc): numbers `d(p,q)`, the squared cosines, between 0 and 1,
zero at retained pairs, with the sum, pair and path rules, and inside the support intervals `1 - B(j(v)) ≤ d(X,v) ≤ B(i(v))`. -/
structure Heights (d : Option L × Option L → ℝ) : Prop where
  rules : (rulesOf (retained B P F)).Solution d
  zero : ∀ p q, (retained B P F).Adj p q → d (p, q) = 0
  symm : ∀ p q, d (p, q) = d (q, p)
  supports : ∀ v, 1 - HeightSupports.B (forceSize (retained B P F) {a | ¬(retained B P F).Adj none a} (lift B) v) ≤ d (none, v) ∧
    d (none, v) ≤ HeightSupports.B (forbidSize (retained B P F) {a | ¬(retained B P F).Adj none a} (lift B) v)

/-- **The rules**: everything that the programs `active_components` (056bb) and `active_split` (056bd) use about the nine bases, the slots `P` and
the retained pairs `F` before the interval tests.  A statement about a finite graph. -/
structure Rules [Fintype L] : Prop where
  /-- `F` joins active labels that are in no common triple -/
  ends : ∀ a b, F.Adj a b → a ∉ P ∧ b ∉ P ∧ ¬Mates B a b
  /-- a slot is in one triple -/
  slots : ∀ p ∈ P, times B p = 1
  /-- "a new triangle would be an unlisted base": every triangle of the retained graph is one of the triples -/
  triangle : ∀ p q r, (retained B P F).Adj p q → (retained B P F).Adj p r → (retained B P F).Adj q r → {p, q, r} ∈ lift B
  /-- "a four-cycle would contradict uniqueness of the common perpendicular" -/
  square : NoSquare (retained B P F)
  /-- every choice contains a pair of `F` -/
  blocked : ∀ c, Choice B P c → ∃ a ∈ c, ∃ b ∈ c, F.Adj a b
  /-- `F` is minimal: every pair of `F` is the only one in some choice -/
  minimal : ∀ a b, F.Adj a b → ∃ c, Choice B P c ∧ a ∈ c ∧ b ∈ c ∧ ∀ a' ∈ c, ∀ b' ∈ c, F.Adj a' b' → s(a', b') = s(a, b)
  /-- 027c: at most eight triples can be met by active labels without a retained pair -/
  eight : ∀ S ⊆ B, S.card ≤ 8 → ∃ c : Set L, (∀ a ∈ c, a ∉ P) ∧ (∀ a ∈ c, ∀ b ∈ c, ¬Mates B a b ∧ ¬F.Adj a b) ∧ ∀ t ∈ S, ∃ a ∈ t, a ∈ c
  /-- an active private label has a pair in `F` -/
  private_needs : ∀ a, a ∉ P → times B a = 1 → ∃ b, F.Adj a b
  /-- so has an ordinary label with two private mates (slots allowed) in one of its triples -/
  ordinary_needs : ∀ a, times B a = 2 → ∀ t ∈ B, a ∈ t → (∀ b ∈ t, b ≠ a → times B b = 1) → ∃ b, F.Adj a b
  /-- inequality (1): `r(v) + k_F(v) ≤ 5 + [v has an inactive mate]` -/
  load_one : ∀ a, a ∉ P → times B a + count B F a ≤ 5 + if ∃ p ∈ P, Mates B a p then 1 else 0
  /-- inequality (1): `k_F(v) + k_F(u) ≤ 8` on `F` -/
  load_two : ∀ a b, F.Adj a b → count B F a + count B F b ≤ 8
  /-- inequality (2) of 056bd: in a triple `(h, v, w)` with inactive `h`, if `r(v) + k_F(v) = 6` then `k_F(w) ≤ r(v) + 1` -/
  load_pair : ∀ t ∈ B, ∀ h ∈ t, ∀ v ∈ t, ∀ w ∈ t, h ∈ P → v ≠ h → w ≠ h → v ≠ w → times B v + count B F v = 6 → count B F w ≤ times B v + 1

/-- **A form**: the rules, and numbers that pass the interval tests.  No field speaks of vectors. -/
structure Form [Fintype L] : Prop extends Rules B P F where
  numbers : ∃ d, Heights B P F d

end

/-! ### 3. The shapes, with the labels of the programs -/

/-- The triples of a table. -/
def triples {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) : Finset (Finset (Fin m)) := Finset.univ.image fun i => Finset.univ.image (T i)

/-- 056bb: the five shapes with five ordinary rays in one component (types 0 to 4). -/
def connectedFive : List (Fin 9 → Fin 3 → Fin 22) := [
  ![![0, 1, 5], ![1, 2, 6], ![2, 3, 7], ![3, 4, 8], ![4, 0, 9], ![10, 11, 12], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 5, 6], ![1, 7, 8], ![2, 9, 10], ![3, 11, 12], ![2, 3, 4], ![0, 1, 4], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 5, 6], ![1, 7, 8], ![2, 9, 10], ![3, 4, 11], ![2, 3, 12], ![0, 1, 4], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 5, 6], ![1, 7, 8], ![2, 9, 10], ![2, 3, 11], ![1, 4, 12], ![0, 3, 4], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 5, 6], ![1, 7, 8], ![2, 3, 9], ![2, 4, 10], ![1, 4, 11], ![0, 3, 12], ![13, 14, 15], ![16, 17, 18], ![19, 20, 21]]]

/-- 056bd: the eight shapes with five ordinary rays in at least two components, first the left part, then the right part; in the order of the table
in 056bd, section 4: (0,7), (1,7), (2,7), (0,8), (3,9), (4,9), (1,8), (2,8). -/
def splitFive : List (Fin 9 → Fin 3 → Fin 22) := [
  ![![0, 3, 4], ![1, 5, 6], ![0, 1, 7], ![2, 8, 9], ![2, 10, 11], ![12, 14, 15], ![12, 16, 17], ![13, 18, 19], ![13, 20, 21]],
  ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![0, 1, 2], ![9, 10, 11], ![12, 14, 15], ![12, 16, 17], ![13, 18, 19], ![13, 20, 21]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 2, 7], ![1, 2, 8], ![9, 10, 11], ![12, 14, 15], ![12, 16, 17], ![13, 18, 19], ![13, 20, 21]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 1, 7], ![2, 8, 9], ![2, 10, 11], ![12, 14, 15], ![13, 16, 17], ![12, 13, 18], ![19, 20, 21]],
  ![![0, 4, 5], ![0, 1, 6], ![1, 2, 7], ![2, 3, 8], ![3, 9, 10], ![11, 12, 13], ![11, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 1, 2], ![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![3, 9, 10], ![11, 12, 13], ![11, 14, 15], ![16, 17, 18], ![19, 20, 21]],
  ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![0, 1, 2], ![9, 10, 11], ![12, 14, 15], ![13, 16, 17], ![12, 13, 18], ![19, 20, 21]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 2, 7], ![1, 2, 8], ![9, 10, 11], ![12, 14, 15], ![13, 16, 17], ![12, 13, 18], ![19, 20, 21]]]

/-- 056bc, section 3: the two shapes with four ordinary rays in one component (types 5 and 6, path and fork). -/
def connectedFour : List (Fin 9 → Fin 3 → Fin 23) := [
  ![![0, 4, 5], ![0, 1, 6], ![1, 2, 7], ![2, 3, 8], ![3, 9, 10], ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 1, 2], ![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![3, 9, 10], ![11, 12, 13], ![14, 15, 16], ![17, 18, 19], ![20, 21, 22]]]

/-- The five shapes with four ordinary rays in at least two components: (5,7), (0,9), (1,9), (2,9), (6,8) in the numbering of 056bd. -/
def splitFour : List (Fin 9 → Fin 3 → Fin 23) := [
  ![![0, 2, 3], ![0, 4, 5], ![1, 6, 7], ![1, 8, 9], ![10, 11, 12], ![13, 15, 16], ![13, 17, 18], ![14, 19, 20], ![14, 21, 22]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 1, 7], ![2, 8, 9], ![2, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 3, 4], ![1, 5, 6], ![2, 7, 8], ![0, 1, 2], ![9, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 3, 4], ![1, 5, 6], ![0, 2, 7], ![1, 2, 8], ![9, 10, 11], ![12, 13, 14], ![12, 15, 16], ![17, 18, 19], ![20, 21, 22]],
  ![![0, 2, 3], ![1, 4, 5], ![0, 1, 6], ![7, 8, 9], ![10, 11, 12], ![13, 15, 16], ![14, 17, 18], ![13, 14, 19], ![20, 21, 22]]]

/-! ### 4. The computer searches, one hypothesis each -/

/-- No form on the listed shapes with two or three slots. -/
def NoForm {m : ℕ} (l : List (Fin 9 → Fin 3 → Fin m)) : Prop :=
  ∀ T ∈ l, ∀ (P : Finset (Fin m)) (F : SimpleGraph (Fin m)), P.card = 2 ∨ P.card = 3 → ¬Form (triples T) P F

/-- **The search of 056bb** (`active_components.py`, `active_components.cpp`, run with `29`). -/
def ConnectedSearch : Prop := NoForm connectedFive

/-- **The search of 056bd** (`active_split.py`, `active_split.cpp`, run with `29`). -/
def SplitSearch : Prop := NoForm splitFive

/-- **The search of 056bc** (`active_components.cpp` with `-DKS_ACTIVE_SUPPORT`, run with `30 5` and `30 6`). -/
def ConnectedSearchFour : Prop := NoForm connectedFour

/-- **The degree table of 056ba, section 2** (`isolated_star.py`, with the residuals (2) there, which rest on 046f, 056t, 056w): a threefold ray with private
neighbours only, 29 rays and at most 26 extra pairs, or 30 rays and at most 28: then the ordinary codes are those of the table.
This is not a statement about finite graphs only: it contains the angular inequalities (2). -/
def DegreeRecords : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (o : V), Twelve x → mul (orthGraph x) o = 3 → (∀ v, v ≠ o → mul (orthGraph x) v ≤ 2) →
    (∀ y, (orthGraph x).Adj o y → mul (orthGraph x) y = 1) →
    (Fintype.card V = 29 → extraPairs x ≤ 26 → (ordinary x o).val.map (code x o) = {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}} ∨
      (ordinary x o).val.map (code x o) = {{2, 0}, {2, 0}, {2, 0}, {2, 0}, {2, 2}}) ∧
    (Fintype.card V = 30 → extraPairs x ≤ 28 → (ordinary x o).val.map (code x o) = {{1, 0}, {1, 0}, {1, 1}, {1, 1}} ∨
      (ordinary x o).val.map (code x o) = {{1, 0}, {2, 0}, {2, 0}, {2, 1}})

end ActiveProblem
