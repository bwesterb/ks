import TouchingIslands.Main

/-!
# Three perpendicular poles, each missing one base: definitions (math-model 085, section 1)

Definitions only; theorems in `Main.lean`, controls in `Examples.lean`.
Source: `three-poles/085-three-perpendicular-poles.md`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `GraphUncolourable G T` (`lean-rules`);
`failing T D`: the bases of the list `T` without a member in `D`; `Indep G D`: no two joined members; `cap x p`: the rays less than 45 degrees
from the line of `p`; `BowTies.IsRays x`: nonzero vectors on different lines; `TouchingIslands.used T`: the vertices in some base of `T`;
`TouchingIslands.mult T v`: the number `r(v)` of bases of `T` through `v`; `TouchingIslands.sel x T p`: the rays of `cap x p` that lie in a base.

`T` is a list of orthogonal triples; it need not contain all of them.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake
open TouchingIslands (used mult sel)

namespace ThreePoles

/-! ### 1. Graphs: three classes -/

section Graph
variable {V : Type}

/-- **Three classes** `L 0`, `L 1`, `L 2` of vertices in bases: no two members of a class are joined, no vertex is in two classes, and every
class misses exactly one base (the three missed bases may coincide). -/
structure ThreeClasses (G : SimpleGraph V) (T : Finset (Finset V)) (L : Fin 3 → Set V) : Prop where
  sub : ∀ i, L i ⊆ used T
  indep : ∀ i, Indep G (L i)
  disjoint : ∀ i j v, v ∈ L i → v ∈ L j → i = j
  one : ∀ i, (failing T (L i)).card = 1

/-- The rays in bases, as a finite set. -/
noncomputable def covered (T : Finset (Finset V)) : Finset V := T.biUnion id

/-- **The unlabelled rays**: in a base, but in none of the three classes. -/
noncomputable def unlabelled (T : Finset (Finset V)) (L : Fin 3 → Set V) : Finset V := {v ∈ covered T | ∀ i, v ∉ L i}

/-- The weight of a set of rays: every ray counts as often as it lies in a base. -/
noncomputable def weight (T : Finset (Finset V)) (D : Finset V) : ℕ := ∑ v ∈ D, mult T v

/-- **What 085 says about the labels**, for a list of `m = T.card` bases (12 in the text). -/
structure Pattern (G : SimpleGraph V) (T : Finset (Finset V)) (L : Fin 3 → Set V) : Prop where
  /-- each class has weight `m - 1` (11 in the text) -/
  class_weight : ∀ i, weight T {v ∈ covered T | v ∈ L i} + 1 = T.card
  /-- the unlabelled rays have total weight three ... -/
  rest_weight : weight T (unlabelled T L) = 3
  /-- ... so there are at most three -/
  rest_card : (unlabelled T L).card ≤ 3
  /-- without them the labels are a proper three-colouring of all right angles between the covered rays -/
  colouring : ∃ f : V → Fin 3, (∀ i, ∀ v ∈ L i, f v = i) ∧
    ∀ v ∈ covered T, ∀ w ∈ covered T, v ∉ unlabelled T L → w ∉ unlabelled T L → G.Adj v w → f v ≠ f w
  /-- all but at most three bases have a ray with each of the three labels (at least nine of twelve) -/
  full : T.card ≤ {t ∈ T | ∀ i, ∃ v ∈ t, v ∈ L i}.card + 3
  /-- the unlabelled rays: one in three bases, or one in two bases and one in a single base, or three in a single base each -/
  kinds : (∃ a, unlabelled T L = {a} ∧ mult T a = 3) ∨ (∃ a b, a ≠ b ∧ unlabelled T L = {a, b} ∧ mult T a = 2 ∧ mult T b = 1) ∨
    ((unlabelled T L).card = 3 ∧ ∀ v ∈ unlabelled T L, mult T v = 1)

/-- **Every unlabelled ray sees all three labels**: for each label it is joined to a ray with that label. -/
def SeesAll (G : SimpleGraph V) (T : Finset (Finset V)) (L : Fin 3 → Set V) : Prop := ∀ v ∈ unlabelled T L, ∀ i, ∃ w ∈ L i, G.Adj v w

/-- **Blockers in disjoint bases** (039, section 5): for each ray `a` of the base missed by class `i` some ray `y` of class `i` is joined to `a` and
lies in a base that misses `a`, and that base is disjoint from the missed one. -/
def DisjointBlockers (G : SimpleGraph V) (T : Finset (Finset V)) (L : Fin 3 → Set V) : Prop :=
  ∀ i, ∀ F ∈ failing T (L i), ∀ a ∈ F, ∃ y ∈ L i, G.Adj a y ∧ ∃ t ∈ T, y ∈ t ∧ Disjoint t F

end Graph

/-! ### 2. Space: frames of good poles -/

section Space
variable {V : Type}

/-- **An orthonormal frame of good poles**: for each axis exactly one base of `T` has no ray less than 45 degrees from it.  The axes need not be rays. -/
structure GoodFrame (x : V → E) (T : Finset (Finset V)) (p : Fin 3 → E) : Prop where
  orthonormal : Orthonormal ℝ p
  good : ∀ i, (failing T (cap x (p i))).card = 1

/-- **The labels**: ray `v` in a base has label `i` if it is less than 45 degrees from the axis `p i`. -/
def labels (x : V → E) (T : Finset (Finset V)) (p : Fin 3 → E) : Fin 3 → Set V := fun i => sel x T (p i)

/-- The orientation of the rays: towards the pole that selects them. -/
def Oriented (x : V → E) (T : Finset (Finset V)) (p : Fin 3 → E) (s : V → ℝ) : Prop :=
  (∀ v, s v = 1 ∨ s v = -1) ∧ (∀ i, ∀ v ∈ labels x T p i, 0 < ⟪p i, s v • x v⟫_ℝ) ∧
    ∀ i, ∀ v ∈ labels x T p i, ∀ w ∈ labels x T p i, 0 < ⟪s v • x v, s w • x w⟫_ℝ

/-- **The averaging part of 085 (sections 2 to 6), NOT proved here**: twelve orthogonal triples of rays that cover at most 32 rays, such that every
cap misses a base, have an orthonormal frame of good poles.  (The text proves more: a lower bound for the probability of such a frame.) -/
def FrameOfGoodPoles : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → T.card = 12 →
    (covered T).card ≤ 32 → (∀ p : E, p ≠ 0 → (failing T (cap x p)).Nonempty) → ∃ p, GoodFrame x T p

end Space

end ThreePoles
