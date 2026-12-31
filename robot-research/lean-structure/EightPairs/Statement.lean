import SevenPairs.Statement

/-!
# A set that meets every base generates seventeen further rays: definitions (math-model 059b)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

The process (`Recovered`, `reached`, `Order`) is that of `SevenPairs` (059); `RayCritical`, `MeetsBases`, `ForcedZeroRule` as there.
This file describes, in terms of finite graphs only, what the program `eight.py` / `eight.cpp` of the text checks:
sixteen vertices (the eight pairs outside), at most fourteen others, and the signs of the inner products.
-/

open OneCut

namespace EightPairs

/-! ### Graphs -/

/-- The whole graph: `R` on the known rays, `G` on the rays outside, and each outside ray `v` joined to its normal `h v`. -/
def joined {N P : Type} (R : SimpleGraph N) (G : SimpleGraph P) (h : P → N) : SimpleGraph (N ⊕ P) where
  Adj := fun
    | .inl a, .inl b => R.Adj a b
    | .inr v, .inr w => G.Adj v w
    | .inl a, .inr v => h v = a
    | .inr v, .inl a => h v = a
  symm := ⟨fun p q => by rcases p with a | v <;> rcases q with b | w <;> first | exact SimpleGraph.Adj.symm | exact id⟩
  loopless := ⟨fun p => by rcases p with a | v; exacts [R.loopless.irrefl a, G.loopless.irrefl v]⟩

/-- `a` lies in a triangle (a base) of `R`. -/
def InTriangle {N : Type} (R : SimpleGraph N) (a : N) : Prop := ∃ b c, R.Adj a b ∧ R.Adj a c ∧ R.Adj b c

/-- The **core** `H` of the text: the vertices of `R` in triangles of `R`, with all their edges. -/
def core {N : Type} (R : SimpleGraph N) : SimpleGraph {a // InTriangle R a} := R.comap Subtype.val

/-- `c` is the set of the 1s of a colouring: no two joined, one in every triangle. -/
structure Colours {N : Type} (R : SimpleGraph N) (c : Set N) : Prop where
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬R.Adj a b
  hits : ∀ a b d, R.Adj a b → R.Adj a d → R.Adj b d → a ∈ c ∨ b ∈ c ∨ d ∈ c

/-- **Independent representatives**: a set without joined vertices that contains `v` or `mu v` for every `v` whose normal is
neither `s` nor `t`. -/
def Served {N P : Type} (G : SimpleGraph P) (mu : P → P) (h : P → N) (s t : N) : Prop :=
  ∃ T : Set P, (∀ v ∈ T, ∀ w ∈ T, ¬G.Adj v w) ∧ ∀ v, h v ≠ s → h v ≠ t → v ∈ T ∨ mu v ∈ T

/-! ### The cases of the search -/

/-- **A case**: a graph `G` on sixteen outside rays in eight pairs `v`, `mu v`, a graph `R` on the other rays, and the normals `h`,
with the conditions that the program imposes.  (Section 1: `tri`, `degree`; section 2: `adj` to `normal`, `square`, `blocked`; section 3:
`bases`, `one`, `terminal`.) -/
structure Case {n : ℕ} (R : SimpleGraph (Fin n)) (G : SimpleGraph (Fin 16)) (mu : Fin 16 → Fin 16) (h : Fin 16 → Fin n) : Prop where
  /-- no triangle outside -/
  tri : ∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a
  /-- the pairs form a perfect matching of `G`, and both rays of a pair have the same normal -/
  adj : ∀ v, G.Adj v (mu v)
  inv : ∀ v, mu (mu v) = v
  normal : ∀ v, h (mu v) = h v
  /-- no ring of four in the whole graph (this contains all conditions on equal normals and on contacts) -/
  square : NoSquare (joined R G h)
  /-- at least three neighbours each in the whole graph -/
  degree : ∀ p, 3 ≤ {q | (joined R G h).Adj p q}.ncard
  /-- at least three triangles in `R` -/
  bases : 3 ≤ {t : Finset (Fin n) | R.IsNClique 3 t}.ncard
  /-- a ray in no base of `R` is a normal -/
  terminal : ∀ a, InTriangle R a ∨ ∃ v, h v = a
  /-- each ray of `R` is 1 in some colouring of `R` -/
  one : ∀ a, ∃ c, Colours R c ∧ a ∈ c
  /-- if one colouring of `R` has two normals `s`, `t` (perhaps equal) both 1, the pairs with other normals have no independent
  representatives -/
  blocked : ∀ c, Colours R c → ∀ v w, h v ∈ c → h w ∈ c → ¬Served G mu h (h v) (h w)

/-! ### The order in which the program builds the two graphs -/

/-- The labels of `G` are in the order of the first generator: vertex `i`, when it is added to the vertices before it, gets at most three
neighbours, and no vertex present has fewer neighbours than `i` at that moment. -/
def InOrder {k : ℕ} (G : SimpleGraph (Fin k)) : Prop :=
  ∀ i, {u | u ≤ i ∧ G.Adj i u}.ncard ≤ 3 ∧ ∀ j ≤ i, {u | u ≤ i ∧ G.Adj i u}.ncard ≤ {u | u ≤ i ∧ G.Adj j u}.ncard

/-- `i` and `j` are at distance at least four in `g`. -/
def Far {U : Type} (g : SimpleGraph U) (i j : U) : Prop :=
  i ≠ j ∧ ¬g.Adj i j ∧ (∀ a, g.Adj i a → ¬g.Adj a j) ∧ ∀ a b, g.Adj i a → g.Adj a b → ¬g.Adj b j

/-- First phase of the second generator (051g): triangles are added, the three corners at distance at least four from each other. -/
inductive TriangleUnion {U : Type} : SimpleGraph U → Prop
  | empty : TriangleUnion ⊥
  | add (g : SimpleGraph U) (i j k : U) (hg : TriangleUnion g) (h₁ : Far g i j) (h₂ : Far g i k) (h₃ : Far g j k) :
      TriangleUnion (g ⊔ (SimpleGraph.edge i j ⊔ SimpleGraph.edge i k ⊔ SimpleGraph.edge j k))

/-- Second phase: when each vertex lies in one of the triangles, further edges between vertices at distance at least four. -/
inductive Built {U : Type} : SimpleGraph U → Prop
  | start (g : SimpleGraph U) (hg : TriangleUnion g) (full : ∀ u, ∃ w, g.Adj u w) : Built g
  | add (g : SimpleGraph U) (i j : U) (hg : Built g) (h : Far g i j) : Built (g ⊔ SimpleGraph.edge i j)

/-! ### The signs -/

/-- `x` or `y` is at a right angle to `z`, so the product of `z` with `x` and `y` is 0. -/
def Zero {W : Type} (X : SimpleGraph W) (x y z : W) : Prop := X.Adj x z ∨ X.Adj y z

/-- **Signs exist.**  `s p q` stands for "the inner product of `p` and `q` is negative".  For a triangle `a, b, c` and two other vertices
`x, y` the sum `(x·a)(y·a) + (x·b)(y·b) + (x·c)(y·c) - x·y` of four numbers is 0: exactly one nonzero term is impossible, and exactly two
nonzero terms have opposite signs.  The conditions with more nonzero terms are not used.  (These are linear equations over the field
with two elements; the program finds by elimination that they have no solution.) -/
def SignsFit {W : Type} (X : SimpleGraph W) : Prop :=
  ∃ s : W → W → Bool, (∀ p q, s p q = s q p) ∧
    ∀ a b c x y, X.Adj a b → X.Adj a c → X.Adj b c → x ≠ a → x ≠ b → x ≠ c → y ≠ a → y ≠ b → y ≠ c → x ≠ y →
      Zero X x y c →
        (Zero X x y b → (X.Adj x y → Zero X x y a) ∧ (¬X.Adj x y → ¬Zero X x y a ∧ (s x a ^^ s y a) = s x y)) ∧
        (¬Zero X x y a → ¬Zero X x y b → X.Adj x y → (s x a ^^ s y a) ≠ (s x b ^^ s y b))

/-! ### The search -/

/-- **The search of the text**, the only new hypothesis: *in no case do signs exist*.  All cases with at most `N` rays in `R` (the program:
`N = 14`), `G` labelled in the order of the first generator, the core built by the second one.  Here it is only
ever a hypothesis. -/
def NoSigns (N : ℕ) : Prop :=
  ∀ n ≤ N, ∀ (R : SimpleGraph (Fin n)) (G : SimpleGraph (Fin 16)) (mu : Fin 16 → Fin 16) (h : Fin 16 → Fin n),
    InOrder G → Built (core R) → Case R G mu h → ¬SignsFit (joined R G h)

end EightPairs
