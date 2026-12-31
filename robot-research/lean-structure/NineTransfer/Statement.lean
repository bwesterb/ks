import ActiveProblem.Statement

/-!
# Transferring the nine-base search to arbitrary multiplicity: definitions (math-model 056ar)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` is Euclidean 3-space; `IsKS x`: nonzero vectors `x v` on different lines without a colouring; `orthGraph x`: the graph of ALL
right angles; `bases G`: ALL its triangles, so `T = (bases G).card`; `mul G v`: the number `R(v)` of bases through `v`; `Mate G v w` / `Extra G v w`: at a right
angle and in a / in no common base; `Act G o v`: `v` is not `o` and not at a right angle to it; `away G o`: the bases that miss `o`; `load G v`: the
count `k(v)` of 056y over ALL neighbours.  From `ActiveProblem` (056bb, 056bd, 056bc): `Form B P F`, everything the programs use about nine triples `B` of labels,
the inactive labels `P` and the retained pairs `F`; `NoForm l`: no form with two or three inactive labels on the shapes of the list `l`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports ActiveProblem

namespace NineTransfer

/-! ### 1. Counting only among the bases that miss `X` -/

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (o : V)

/-- `P` is a set of *extra pairs between active rays*. -/
def Retained (P : SimpleGraph V) : Prop := ∀ a b, P.Adj a b → Extra G a b ∧ Act G o a ∧ Act G o b

/-- **`k_F(v)`** of section 1: the sum of `R(w) - 1` over the active mates `w` of `v`, plus the sum of `R(w)` over the partners in `F`. -/
noncomputable def kF (F : SimpleGraph V) (v : V) : ℕ := ∑ w with Mate G v w ∧ Act G o w, (mul G w - 1) + ∑ w with F.Adj v w, mul G w

/-- **`L(v)`**: the bases that miss `X` and contain `v` itself, an active mate of `v`, or a partner of `v` in `F`.  (For an active `v` the words "`v` itself"
can be left out: `mem_reach_text`.) -/
noncomputable def reach (F : SimpleGraph V) (v : V) : Finset (Finset V) :=
  (away G o).filter fun t => v ∈ t ∨ ∃ w ∈ t, (Mate G v w ∧ Act G o w) ∨ F.Adj v w

/-- The **pair contexts**: the bases that miss `X` and contain a ray at a right angle to `X`.  Their number is `b`. -/
noncomputable def contexts : Finset (Finset V) := (away G o).filter fun t => ∃ h ∈ t, G.Adj o h

/-- The active rays of the bases that miss `X`. -/
noncomputable def activeRays : Finset V := Finset.univ.filter fun v => Act G o v ∧ 1 ≤ mulAway G o v

/-- The inactive rays of the bases that miss `X`. -/
noncomputable def inactiveRays : Finset V := Finset.univ.filter fun v => G.Adj o v ∧ 1 ≤ mulAway G o v

/-- The active rays in two bases. -/
noncomputable def twofold : Finset V := Finset.univ.filter fun v => Act G o v ∧ mul G v = 2

end

/-! ### 2. The systems -/

/-- **The situation**, `o` is the ray `X`: an uncolourable family in which exactly nine bases miss `X` (`T = R(X) + 9`), and no active ray is in more than two
bases.  Nothing is said about `R(X)`, about the number of rays, or about the rays at a right angle to `X`. -/
structure Nine {V : Type} [Fintype V] (x : V → E) (o : V) : Prop where
  ks : IsKS x
  nine : (bases (orthGraph x)).card = mul (orthGraph x) o + 9
  low : ∀ v, Act (orthGraph x) o v → mul (orthGraph x) v ≤ 2

/-! ### 3. What is not proved here: only ever hypotheses -/

/-- **The theorem of 056bm** (computer-assisted there), in its own words: let the rays `y` be the union of their nine geometric bases (all right angles and all
bases count), and `X` any ray, possibly not among them.  If selecting `X` is impossible, there are at least `22` rays.  "Selecting `X`": a set `c` of
rays, no two at a right angle and none at a right angle to `X`, that meets all nine bases. -/
def ExternalNine : Prop :=
  ∀ {Y : Type} [Fintype Y] (y : Y → E) (X : E), Cutting.IsRays y → (bases (orthGraph y)).card = 9 → (∀ v, ∃ t ∈ bases (orthGraph y), v ∈ t) → X ≠ 0 →
    (∀ c : Set Y, (∀ a ∈ c, ⟪X, y a⟫_ℝ ≠ 0) → (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph y).Adj a b) → ∃ t ∈ bases (orthGraph y), ∀ a ∈ t, a ∉ c) →
    22 ≤ Fintype.card Y

/-- **The search of 056be** (`active_split.py`, `active_split.cpp`, run with `30`): the five shapes with four ordinary rays in at least two components.
Same predicate as the three searches of `ActiveProblem`; that library lists the shapes but does not need this search. -/
def SplitSearchFour : Prop := NoForm splitFour

/-- **The four searches of the table in section 2.**  The first three are literally the hypotheses of `ActiveProblem` at twelve bases. -/
structure Searches : Prop where
  /-- 056bb, `q = 5`, one component -/
  connected_five : ConnectedSearch
  /-- 056bd, `q = 5`, several components -/
  split_five : SplitSearch
  /-- 056bc, `q = 4`, one component -/
  connected_four : ConnectedSearchFour
  /-- 056be, `q = 4`, several components -/
  split_four : SplitSearchFour

end NineTransfer
