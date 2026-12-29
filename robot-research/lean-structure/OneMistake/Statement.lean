import Exchange.Main
import BowTies.Main

/-!
# One mistake: definitions

Definitions only, no proofs.  Main theorems: `Main.lean` (moving the mistake, islands) and
`Rules.lean` (repair rules).  General forms: `General.lean`.  Controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `GraphUncolourable`, `Critical`, `IsKS`,
`IsSmallestKS`, `orthGraph`.  From `Exchange`: `Near p v` (the lines of `p` and `v` are less than
45 degrees apart).

`G` is a graph (joined = at a right angle), `T` a finite list of bases (finite sets of vertices).
`T` need not contain all triangles.  An assignment is the set of the vertices with the value 1.
-/

open scoped InnerProductSpace symmDiff
open Classical TriangleRules Exchange

namespace OneMistake

section Graph
variable {V : Type*}

/-- No right angle inside `D`. -/
def Indep (G : SimpleGraph V) (D : Set V) : Prop := ∀ v ∈ D, ∀ w ∈ D, ¬G.Adj v w

/-- The members of every base are pairwise joined. -/
def Cliques (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w

/-- The bases that fail: those without a 1. -/
noncomputable def failing (T : Finset (Finset V)) (D : Set V) : Finset (Finset V) :=
  {t ∈ T | ∀ v ∈ t, v ∉ D}

/-- The bases through `v`. -/
noncomputable def through (T : Finset (Finset V)) (v : V) : Finset (Finset V) := {t ∈ T | v ∈ t}

/-! ### 1. One mistake -/

/-- The assignment `I` has a single mistake: no two joined 1s, and `A` is the only base without
a 1.  (If bases are cliques, every other base has exactly one 1.) -/
structure OneMistakeAt (G : SimpleGraph V) (T : Finset (Finset V)) (I : Set V) (A : Finset V) :
    Prop where
  indep : Indep G I
  fails : failing T I = {A}

/-- The base `B` is needed: without it there is a colouring. -/
def NeededBase (G : SimpleGraph V) (T : Finset (Finset V)) (B : Finset V) : Prop :=
  ∃ I : Set V, Indep G I ∧ ∀ t ∈ T, t ≠ B → ∃ v ∈ t, v ∈ I

/-- A chain `a 0 — b 0 — a 1 — b 1 — ... — a k — b k` of joined vertices from the base `A` to the
base `B`.  The `a i` are 1 in `J` only, the `b i` are 1 in `I` only.  Values for `i > k` mean
nothing. -/
structure IsChain (G : SimpleGraph V) (I J : Set V) (A B : Finset V) (k : ℕ) (a b : ℕ → V) :
    Prop where
  start : a 0 ∈ A
  finish : b k ∈ B
  ones_J : ∀ i ≤ k, a i ∈ J ∧ a i ∉ I
  ones_I : ∀ i ≤ k, b i ∈ I ∧ b i ∉ J
  joined : ∀ i ≤ k, G.Adj (a i) (b i)
  next : ∀ i < k, G.Adj (b i) (a (i + 1))

/-- Everything that chains join to `a`: the connected part of `a` in the graph on the vertices
where `I` and `J` differ. -/
def joinedTo (G : SimpleGraph V) (I J : Set V) (a : V) : Set V :=
  {v | Relation.ReflTransGen (fun u w => G.Adj u w ∧ u ∈ I ∆ J ∧ w ∈ I ∆ J) a v}

/-! ### 3. Repair rules (`outside/RECIPE/PROOF.md`) -/

/-- No ring of four joined pairs.  True for the right angles of different rays in ℝ³. -/
def NoRing (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

/-- `a` is free: not in `D` and not joined to a member of `D`. -/
def Free (G : SimpleGraph V) (D : Set V) (a : V) : Prop := a ∉ D ∧ ∀ y ∈ D, ¬G.Adj a y

/-- No member of `t` is free. -/
def AllBlocked (G : SimpleGraph V) (D : Set V) (t : Finset V) : Prop := ∀ a ∈ t, ¬Free G D a

/-- `y` lies in a base other than `t`. -/
def InSecond (T : Finset (Finset V)) (t : Finset V) (y : V) : Prop := ∃ t' ∈ T, t' ≠ t ∧ y ∈ t'

/-- `a` has an opponent in the set `P`: a member `y` of `P` joined to `a` that lies outside `t` or
in a second base. -/
def HasOpponent (G : SimpleGraph V) (T : Finset (Finset V)) (P : Set V) (t : Finset V) (a : V) :
    Prop := ∃ y ∈ P, G.Adj a y ∧ (y ∉ t ∨ InSecond T t y)

/-- The rays outside `D` joined to at most one member of `D`. -/
def AtMostOne (G : SimpleGraph V) (D : Set V) : Set V :=
  {v | v ∉ D ∧ ∀ y ∈ D, ∀ y' ∈ D, G.Adj v y → G.Adj v y' → y = y'}

/-- A swap for `t`: a member `a` of `t` is joined to `y` and to no other member of `D`, and every
base through `y` without `a` has a member `z` joined to `y` and to no other member of `D`. -/
def Swap (G : SimpleGraph V) (T : Finset (Finset V)) (D : Set V) (t : Finset V) (a y : V) : Prop :=
  a ∈ t ∧ y ∈ D ∧ G.Adj a y ∧ (∀ y' ∈ D, G.Adj a y' → y' = y) ∧
    ∀ s ∈ T, y ∈ s → a ∉ s → ∃ z ∈ s, G.Adj z y ∧ ∀ y' ∈ D, G.Adj z y' → y' = y

/-- `t` is repairable: it has a free member or a swap.  Otherwise it is stuck. -/
def Repairable (G : SimpleGraph V) (T : Finset (Finset V)) (D : Set V) (t : Finset V) : Prop :=
  (∃ a ∈ t, Free G D a) ∨ ∃ a y, Swap G T D t a y

/-- A repair of `t`: take `R` out of `D` and put `Z` in.  The result has no right angle, contains a
member of `t`, and meets every base that `D` meets. -/
structure IsRepair (G : SimpleGraph V) (T : Finset (Finset V)) (D : Set V) (t : Finset V)
    (R Z : Set V) : Prop where
  out : R ⊆ D
  new : ∀ z ∈ Z, z ∉ D
  indep : Indep G ((D \ R) ∪ Z)
  meets : ∃ v ∈ t, v ∈ (D \ R) ∪ Z
  keeps : ∀ s ∈ T, (∃ v ∈ s, v ∈ D) → ∃ v ∈ s, v ∈ (D \ R) ∪ Z

/-- A chain of `k` swaps for `t`.  `S 0 ⊆ S 1 ⊆ ... ⊆ S k` are the sets of rays that have got the 1.
`S 0` is one member of `t`.  If a member of `S i` (`i < k`) is joined to `y ∈ D`, then `y` gives up
its 1, and every base through `y` gets a new 1 in `S (i + 1)`; nothing else is added.  The rays
added last force no further ray of `D` to give up its 1. -/
structure IsSwapChain (G : SimpleGraph V) (T : Finset (Finset V)) (D : Set V) (t : Finset V)
    (k : ℕ) (S : ℕ → Set V) : Prop where
  start : ∃ a ∈ t, S 0 = {a}
  mono : ∀ i < k, S i ⊆ S (i + 1)
  new : ∀ z ∈ S k, z ∉ D
  indep : Indep G (S k)
  refill : ∀ i < k, ∀ z ∈ S i, ∀ y ∈ D, G.Adj z y → ∀ s ∈ T, y ∈ s → ∃ v ∈ s, v ∈ S (i + 1)
  reason : ∀ i < k, ∀ v ∈ S (i + 1), v ∈ S i ∨
    ∃ z ∈ S i, ∃ y ∈ D, G.Adj z y ∧ ∃ s ∈ T, y ∈ s ∧ v ∈ s
  stop : ∀ z ∈ S k, ∀ y ∈ D, G.Adj z y → ∃ i < k, ∃ z' ∈ S i, G.Adj z' y

/-- Condition (∗) of `notebook/33`, section 4, for charges `φ t D ≥ 0` that may look at all of `D`:
for every set `D` without a right angle the charges of the bases that fail add up to at least 1. -/
def Star (G : SimpleGraph V) (T : Finset (Finset V)) (φ : Finset V → Set V → ℝ) : Prop :=
  (∀ t D, 0 ≤ φ t D) ∧ ∀ D, Indep G D → 1 ≤ ∑ t ∈ failing T D, φ t D

end Graph

/-! ### 2. Islands -/

section Space
variable {V : Type} [Fintype V]

/-- The bases of a finite set of rays: all orthogonal triples. -/
noncomputable def bases (x : V → E) : Finset (Finset V) := (orthGraph x).cliqueFinset 3

/-- The rays less than 45 degrees from `p`. -/
def cap (x : V → E) (p : E) : Set V := {v | Near p (x v)}

/-- `p` is exactly 45 degrees from the line of `v`: it lies on the circle of `v`. -/
def OnCircle (p v : E) : Prop := 2 * ⟪p, v⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ‖v‖ ^ 2

/-- The directions for which exactly one base fails. -/
def single (x : V → E) : Set E := {p | (failing (bases x) (cap x p)).card = 1}

/-- The island of `p`: the connected part of `single x` that contains `p`.  (Directions are
vectors, so an island is a cone; its trace on the sphere is the region of the text.) -/
def island (x : V → E) (p : E) : Set E := connectedComponentIn (single x) p

/-- `v` lies in a base. -/
def InBase (x : V → E) (v : V) : Prop := ∃ t ∈ bases x, v ∈ t

end Space

end OneMistake
