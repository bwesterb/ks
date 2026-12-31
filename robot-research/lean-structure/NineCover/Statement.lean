import NineTransfer.Statement
import ForcedCosts.Statement
import TwoFullTriples.Statement
import TwoSidedRepairs.Statement
import EighteenActive.Statement
import ForcedOne.Statement
import TwoZeros.Statement

/-!
# Nine bases that forbid a ray at one cover 22 rays: definitions (math-model 056bm)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.  The theorem itself is `NineTransfer.ExternalNine`, stated in the library `NineTransfer`.

From other libraries: `E` is Euclidean 3-space; `IsRays y`: the vectors `y a` are nonzero and on different lines; `orthGraph y`: the graph of ALL right angles;
`TwoThreefold.bases G`: ALL its triangles.  From `ActiveProblem` (056ba, bb): for nine triples `B` of labels, a set `P` of labels and a graph `F`:
`Mates B a b`: different labels in a common triple; `times B a`: the number `r(a)` of triples with `a`; `Choice B P c`: `c` avoids `P` and has exactly one label in
each triple; `retained B P F`: the graph on the labels and the pole `none` with the pairs inside the triples, the pairs of `F`, and `none` joined to `P`;
`Heights B P F d`: `d` solves the rules of the two interval tests (squared_intervals.hpp; active_support.hpp).
`TwoSidedRepairs.table k f`: the table of 056ae.  `EighteenActive`: `Minimal N y p C`, `Case`, `Placement17`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open ActiveProblem (Mates times Choice retained lift Heights)

namespace NineCover

/-! ### 1. The situation -/

/-- **The situation of the theorem**: the rays `y` are covered by their nine bases (all right angles and all bases count), and the vector `X` cannot be selected.
`X` is any nonzero vector; nothing says that it is, or is not, one of the rays. -/
structure Blocks {Y : Type} [Fintype Y] (y : Y → E) (X : E) : Prop where
  rays : Cutting.IsRays y
  nine : (TwoThreefold.bases (orthGraph y)).card = 9
  covered : ∀ v, ∃ t ∈ TwoThreefold.bases (orthGraph y), v ∈ t
  pole : X ≠ 0
  blocks : ∀ c : Set Y, (∀ a ∈ c, ⟪X, y a⟫_ℝ ≠ 0) → (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph y).Adj a b) → ∃ t ∈ TwoThreefold.bases (orthGraph y), ∀ a ∈ t, a ∉ c

/-- **`H`**, the horizontal rays: the rays at a right angle to `X`. -/
noncomputable def flat {Y : Type} [Fintype Y] (y : Y → E) (X : E) : Finset Y := Finset.univ.filter fun a => ⟪X, y a⟫_ℝ = 0

/-! ### 2. The finite problem of `nine_cost.py` and `three_cost.py`

`B`: nine triples of labels.  `P`: the labels set to zero (the *terminals*; each names a group of pairs).  `F`: the retained extra pairs. -/

section
variable {L : Type} [Fintype L] (B : Finset (Finset L)) (P : Finset L) (F : SimpleGraph L)

/-- The **pair contexts**: the triples with a terminal.  Their number is `k`. -/
noncomputable def pairsOf : Finset (Finset L) := B.filter fun t => ∃ p ∈ t, p ∈ P

/-- **The directed degree** of the slot `a` of `t`: the variable mates of `a` outside `t` that are in two or more triples, and the partners of `a` in `F`. -/
noncomputable def degAt (t : Finset L) (a : L) : ℕ :=
  (Finset.univ.filter fun b => b ∉ P ∧ b ∉ t ∧ Mates B a b ∧ 2 ≤ times B b).card + (Finset.univ.filter fun b => F.Adj a b).card

/-- The **low** pair contexts: with an endpoint that has at most one directed blocker. -/
noncomputable def lowOf : Finset (Finset L) := (pairsOf B P).filter fun t => ∃ a ∈ t, a ∉ P ∧ degAt B P F t a ≤ 1

/-- **The contact budget** of 056bj section 3, doubled (sums over ordered pairs): twice
`36 - ∑ r(a)(r(a)-1)/2 - ∑ ((r(a)-1)(r(b)-1) - 1) - ∑ (r(a) r(b) - 1)`; the first sum over all labels, the second over the pairs of variable mates that are both in two
or more triples, the third over the pairs of `F`.  (`r(a) r(b) - 1` is the text's `(r(a)-1) + (r(b)-1) + (r(a)-1)(r(b)-1)`.) -/
noncomputable def budget2 : ℤ :=
  72 - ∑ a, (times B a : ℤ) * (times B a - 1)
    - ∑ p : L × L with p.1 ∉ P ∧ p.2 ∉ P ∧ Mates B p.1 p.2 ∧ 2 ≤ times B p.1 ∧ 2 ≤ times B p.2, (((times B p.1 : ℤ) - 1) * (times B p.2 - 1) - 1)
    - ∑ p : L × L with F.Adj p.1 p.2, ((times B p.1 : ℤ) * times B p.2 - 1)

/-- **The arrows of 028b** between endpoints of pair contexts: from `a` to `b` if `b` is joined to the mate `a'` of `a` in its pair context. -/
def Arrow (a b : L) : Prop :=
  a ≠ b ∧ a ∉ P ∧ b ∉ P ∧ (∃ s ∈ pairsOf B P, b ∈ s) ∧ ∃ t ∈ pairsOf B P, a ∈ t ∧ ∃ a' ∈ t, a' ∉ P ∧ a' ≠ a ∧ (retained B P F).Adj (some a') (some b)

/-- **A form**: everything that the two programs use about the nine bases, the terminals and the retained pairs.  A statement about a finite graph and numbers; no
field speaks of vectors. -/
structure Form : Prop where
  nine : B.card = 9
  three : ∀ t ∈ B, t.card = 3
  /-- every label is in a triple -/
  cover : ∀ a, ∃ t ∈ B, a ∈ t
  /-- a triple has at most one terminal: it leaves a pair or a triple of variables -/
  one_terminal : ∀ t ∈ B, ∀ p ∈ t, ∀ q ∈ t, p ∈ P → q ∈ P → p = q
  /-- "each terminal occurs at most three times" -/
  group : ∀ p ∈ P, times B p ≤ 3
  /-- `F` joins variables that are in no common triple -/
  ends : ∀ a b, F.Adj a b → a ∉ P ∧ b ∉ P ∧ ¬Mates B a b
  /-- every triangle of the retained graph is one of the nine triples -/
  triangle : ∀ p q r, (retained B P F).Adj p q → (retained B P F).Adj p r → (retained B P F).Adj q r → {p, q, r} ∈ lift B
  /-- no ring of four; so each variable has at most one neighbour in each group -/
  square : TwoThreefold.NoSquare (retained B P F)
  /-- every choice contains a pair of `F` -/
  blocked : ∀ c, Choice B P c → ∃ a ∈ c, ∃ b ∈ c, F.Adj a b
  /-- `F` is minimal: every pair of `F` is the only one in some choice -/
  minimal : ∀ a b, F.Adj a b → ∃ c, Choice B P c ∧ a ∈ c ∧ b ∈ c ∧ ∀ a' ∈ c, ∀ b' ∈ c, F.Adj a' b' → s(a', b') = s(a, b)
  /-- 027c: any eight of the triples can be met by variables without a retained pair (so every context and every variable is necessary) -/
  eight : ∀ S ⊆ B, S.card ≤ 8 → ∃ c : Set L, (∀ a ∈ c, a ∉ P) ∧ (∀ a ∈ c, ∀ b ∈ c, ¬Mates B a b ∧ ¬F.Adj a b) ∧ ∀ t ∈ S, ∃ a ∈ t, a ∈ c
  /-- the arrows have no cycle (`acyclic` in classify.cpp) -/
  acyclic : ∀ a, ¬Relation.TransGen (Arrow B P F) a a
  /-- every slot has a directed blocker -/
  blocker : ∀ t ∈ B, ∀ a ∈ t, a ∉ P → 1 ≤ degAt B P F t a
  /-- at most two pair contexts are low -/
  low_two : (lowOf B P F).card ≤ 2
  /-- 056ae: one or two low pair contexts need so many contacts, and the budget bounds the contacts -/
  low_price : 1 ≤ (lowOf B P F).card → 2 * (TwoSidedRepairs.table (pairsOf B P).card (lowOf B P F).card : ℤ) ≤ budget2 B P F
  /-- numbers that pass the interval tests -/
  numbers : ∃ d, Heights B P F d

end

/-! ### 3. The computer searches: only ever hypotheses -/

/-- **The search of 056bj** (`nine_cost.py`: 21 labels, two terminals, `k = 2, ..., 6` pair contexts): no form. -/
def TwoGroupSearch : Prop :=
  ∀ (B : Finset (Finset (Fin 21))) (P : Finset (Fin 21)) (F : SimpleGraph (Fin 21)), P.card = 2 → 2 ≤ (pairsOf B P).card → (pairsOf B P).card ≤ 6 → ¬Form B P F

/-- **The search of 056bm section 2** (`three_cost.py` without arguments: 21 labels, three terminals, `k = 5, 6` pair contexts): no form. -/
def ThreeGroupSearch : Prop :=
  ∀ (B : Finset (Finset (Fin 21))) (P : Finset (Fin 21)) (F : SimpleGraph (Fin 21)), P.card = 3 → 5 ≤ (pairsOf B P).card → (pairsOf B P).card ≤ 6 → ¬Form B P F

/-! **The search of 030c at 17 active rays** is `TwoZeros.Search17With EighteenActive.graphs17` (library `TwoZeros`): a minimal proof with 17 active rays is a placement of one
of the 57 graphs, *and the pairs kept are contexts of the proof*.  `EighteenActive.Search17` leaves the last part out, and it is needed here. -/

/-! ### 4. Section 3: a ray in all bases but nine -/

/-- **`h`**: the number of mates of `v` that are in another base too. -/
noncomputable def sharedMates {V : Type} [Fintype V] (x : V → E) (v : V) : Finset V :=
  Finset.univ.filter fun w => CommonMate.Mate (orthGraph x) v w ∧ 2 ≤ TwoThreefold.mul (orthGraph x) w

end NineCover
