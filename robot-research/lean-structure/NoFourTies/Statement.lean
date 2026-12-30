import AtMost37.Statement
import StrictOrder.Statement
import Mathlib.Data.ZMod.Basic

/-!
# Four bow-ties and three loose bases: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 026f and 026g
(`flat-winners/026f-no-36.md`, `026g-no-four-bowties.md`), by another model.
Proofs: `Sign.lean` (the sign test), `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `IsEmbedding G x` (nonzero vectors, different vertices on
different lines, joined vertices orthogonal), `IsKS x`, `orthGraph x`, `GraphUncolourable G T` (every set of
vertices without two joined ones misses some `t ∈ T`); `ThreeLoose.Pieces x L W`: the rays are the loose bases
`L j` and the bow-ties `W i`, without common rays, and there are no other bases; `ThreeLoose.numExtra G`: the
number of right angles in no base; `AtMost37.P`: the 29 places (4 centres, 16 wings, 9 loose rays);
`AtMost37.Layout`; `StrictOrder.Arrow G v u w`: `u` is joined to some `y` whose mate at `v` is `w ≠ u`.
-/

namespace NoFourTies

open Classical TriangleRules
open AtMost37 (P Layout)
open ThreeLoose (numExtra)

/-! ### 1. The sign test, for any graph -/

/-- **The sign equations** of a graph, modulo 2.  Think of `σ a b = 1` as "the inner product of `a` and `b` is
negative" (the equations speak only of pairs that cannot be orthogonal).

* `four`: `u`, `v` joined; `a`, `a'` neighbours of `u` other than `v`; `b`, `b'` neighbours of `v` other than
  `u`.  The four signs between `a, a'` and `b, b'` have product `+`.
* `base`: `u`, `v` joined, `{a, b, c}` a triangle that contains neither, `u` joined to `c`.
  Then `(u·a)(a·v)` and `(u·b)(b·v)` have opposite signs. -/
structure SignRules {V : Type*} (G : SimpleGraph V) (σ : V → V → ZMod 2) : Prop where
  self : ∀ a, σ a a = 0
  symm : ∀ a b, σ a b = σ b a
  four : ∀ u v a a' b b', G.Adj u v → G.Adj u a → a ≠ v → G.Adj u a' → a' ≠ v →
    G.Adj v b → b ≠ u → G.Adj v b' → b' ≠ u → σ a b + σ a b' + σ a' b + σ a' b' = 0
  base : ∀ u v a b c, G.Adj u v → G.Adj a b → G.Adj a c → G.Adj b c → u ≠ a → u ≠ b →
    v ≠ a → v ≠ b → v ≠ c → G.Adj u c → σ u a + σ v a + σ u b + σ v b = 1

/-- **Sign contradiction**: the equations have no solution (for linear equations: `0 = 1` is a sum of some of
them). -/
def SignContradiction {V : Type*} (G : SimpleGraph V) : Prop := ¬∃ σ, SignRules G σ

/-- **The sign test**: a graph with a sign contradiction has no embedding.  Any graph, finite or not; it need
not contain all right angles of the rays. -/
def SignTest : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), SignContradiction G → ¬∃ x : V → E, IsEmbedding G x

/-- **Strict cycle**: around some vertex the arrows of the strict order (math-model 004) close up. -/
def StrictCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ v u, Relation.TransGen (StrictOrder.Arrow G v) u u

/-! ### 2. The finite statement -/

/-- The graph has a colouring: a set of vertices, no two joined, that meets every triangle. -/
def Colourable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) ∧
    ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → a ∈ c ∨ b ∈ c ∨ d ∈ c

/-- **The finite statement**, about graphs on the 29 places; no space, no reals.  A `Layout` graph with at
least `lo` and at most 37 extra pairs has a colouring, or a strict cycle, or a sign contradiction.
Here it is only ever a hypothesis. -/
def FiniteCheck (lo : ℕ) : Prop :=
  ∀ G : SimpleGraph P, Layout G (Equiv.refl P) → lo ≤ numExtra G → numExtra G ≤ 37 →
    Colourable G ∨ StrictCycle G ∨ SignContradiction G

/-- **The finite statement on a part of the graphs**: only for those with the property `R`.  The programs of the text
look only at graphs that also satisfy conditions proved with areas on the sphere (table of centre degrees, price
budget); those conditions are such an `R`. -/
def FiniteCheckOn (R : SimpleGraph P → Prop) : Prop :=
  ∀ G : SimpleGraph P, Layout G (Equiv.refl P) → R G → Colourable G ∨ StrictCycle G ∨ SignContradiction G

/-- Every system without a colouring on the 29 places (centre and wings of each bow-tie, three loose bases) has
the property `R`. -/
def HoldsForSystems (R : SimpleGraph P → Prop) : Prop :=
  ∀ y : P → E, IsKS y → ThreeLoose.Pieces y (fun j a => .l j a)
    (fun i => ![.c i, .w i 0 0, .w i 0 1, .w i 1 0, .w i 1 1]) → R (orthGraph y)

/-- **A stronger finite statement, without colourings** (a guess, supported by samples only): every `Layout` graph
with at least `lo` extra pairs has a strict cycle or a sign contradiction. -/
def Crowded (lo : ℕ) : Prop :=
  ∀ G : SimpleGraph P, Layout G (Equiv.refl P) → lo ≤ numExtra G → StrictCycle G ∨ SignContradiction G

/-- "At least `lo` extra right angles."  Known in Lean for 32 (`SharedWinner.ThirtyTwoPieces`); 34 is
math-model 026d. -/
def AtLeast (lo : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      lo ≤ numExtra (orthGraph x)

/-! ### 3. The theorems -/

/-- **math-model 026g**: rays that consist of three loose bases and four bow-ties, with no other bases, have a
colouring: a set `c` of rays, no two at a right angle, that meets every base. -/
def AlwaysColouring : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬BowTies.Orth x v w) ∧
        ∀ B : Fin 3 → V, BowTies.IsBase x B → ∃ i, B i ∈ c

/-- For a smallest system: 29 rays and 11 bases never come with exactly three loose bases. -/
def NotThreeLoose : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card ≠ 3

end NoFourTies
