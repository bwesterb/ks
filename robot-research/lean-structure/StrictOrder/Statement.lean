import Cutting.Statement
import ThreeSquares.Statement

/-!
# The strict order around a ray, and a forced 0 with one untouched base: definitions and statements

Definitions and statements (as `Prop`s) only.  Proofs: `Order.lean`, `Checker.lean`, `Touched.lean`,
`Plane.lean`, `One.lean`; main theorems: `Main.lean`; controls: `Examples.lean`, `Force22.lean`.

Hand proofs: math-model 004, first lead (`math-model/review/004-research-map.md`), and math-model 006
(`math-model/forcing/006-one-untouched.md`).

Parts 1 and 2 hold for real and for complex vectors: `𝕜` is ℝ or ℂ.
-/

open scoped InnerProductSpace
open TriangleRules

namespace StrictOrder

/-! ### 1. The order around a ray -/

section Order
variable (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable {V : Type*}

/-- The overlap of two rays: the squared cosine `|⟨x, v⟩|² / (|x|² |v|²)`. -/
noncomputable def overlap (x v : F) : ℝ := ‖⟪x, v⟫_𝕜‖ ^ 2 / (‖x‖ ^ 2 * ‖v‖ ^ 2)

/-- `x` embeds the graph `G`: nonzero vectors, different vertices on different lines, joined vertices
orthogonal.  Vertices that are not joined may be orthogonal too.  For `𝕜 = ℝ` and ℝ³ this is
`TriangleRules.IsEmbedding` (`embeds_iff`). -/
structure Embeds (G : SimpleGraph V) (x : V → F) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : 𝕜, x w ≠ r • x v
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_𝕜 = 0

/-- `y` and `y'` are mates at `v`: a triangle `a y y'` of the graph, `v` joined to `a` and not in the
triangle. -/
def Mates (G : SimpleGraph V) (v y y' : V) : Prop :=
  v ≠ y ∧ v ≠ y' ∧ ∃ a, G.Adj a v ∧ G.Adj a y ∧ G.Adj a y' ∧ G.Adj y y'

/-- The arrow `x → x'` at `v`: `x` is joined to some `y` whose mate is `x'`, and `x` is not that mate
itself. -/
def Arrow (G : SimpleGraph V) (v x x' : V) : Prop :=
  x ≠ x' ∧ ∃ y, G.Adj x y ∧ Mates G v y x'

/-- **Mates share 1** (`matesSum`): their overlaps with `v` add up to 1. -/
def MatesSum : Prop :=
  ∀ {V F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (G : SimpleGraph V) (x : V → F),
    Module.finrank 𝕜 F = 3 → Embeds 𝕜 G x → ∀ v y y', Mates G v y y' →
      overlap 𝕜 (x y) (x v) + overlap 𝕜 (x y') (x v) = 1

/-- **A right angle between two that are no mates** (`crossSum`): less than 1.  Only `y` needs a mate. -/
def CrossSum : Prop :=
  ∀ {V F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (G : SimpleGraph V) (x : V → F),
    Module.finrank 𝕜 F = 3 → Embeds 𝕜 G x → ∀ v u y y', Mates G v y y' → G.Adj u y → u ≠ y' →
      overlap 𝕜 (x u) (x v) + overlap 𝕜 (x y) (x v) < 1

/-- **Arrows go up** (`arrowLt`). -/
def ArrowLt : Prop :=
  ∀ {V F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (G : SimpleGraph V) (x : V → F),
    Module.finrank 𝕜 F = 3 → Embeds 𝕜 G x → ∀ v u u', Arrow G v u u' →
      overlap 𝕜 (x u) (x v) < overlap 𝕜 (x u') (x v)

/-- **A closed walk of arrows excludes the graph** (`noCycle`).  Nothing is assumed about rings of
four, and `G` need not contain all right angles of `x`. -/
def NoCycle : Prop :=
  ∀ {V F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (G : SimpleGraph V) (v u : V),
    Module.finrank 𝕜 F = 3 → Relation.TransGen (Arrow G v) u u → ¬∃ x : V → F, Embeds 𝕜 G x

/-- **A vertex has at most one mate** (`mateUnique`), in every graph with an embedding. -/
def MateUnique : Prop :=
  ∀ {V F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (G : SimpleGraph V) (x : V → F),
    Module.finrank 𝕜 F = 3 → Embeds 𝕜 G x → ∀ v y y' y'', Mates G v y y' → Mates G v y y'' → y' = y''

/-- The graph of a graph6 string (`ThreeSquares.g6Graph`) has no embedding in `𝕜³`. -/
def NotEmbeddableOver (s : String) : Prop :=
  ¬∃ x : Fin (ThreeSquares.g6Order s) → EuclideanSpace 𝕜 (Fin 3), Embeds 𝕜 (ThreeSquares.g6Graph s) x

end Order

/-! ### 2. The same order as forcing

`Cutting.Forces x F v`: every set of rays (the 1s) that contains `v` and has no right angle misses some
base of `F` completely. -/

variable {V : Type}

/-- The base `t` is *touched* by `v`: a ray of `t` is orthogonal to `v`. -/
def Touched (x : V → E) (v : V) (t : Finset V) : Prop := ∃ a ∈ t, ⟪x a, x v⟫_ℝ = 0

/-- **Forcing goes up** (`forcingUp`).  `v` and `p` are 1, `p` is orthogonal to `y`, and `{a, y, q}` is
a base that needs a 1, with `a` orthogonal to `v`.  Then `q` is 1, and it is nearer to `v` than `p`. -/
def ForcingUp : Prop :=
  ∀ {V : Type} [DecidableEq V] (x : V → E) (v p a y q : V) (c : Set V), Cutting.IsRays x →
    Cutting.NoRightAngle x c → v ∈ c → p ∈ c → Exchange.IsBase x {a, y, q} → a ≠ y → a ≠ q → y ≠ q →
    v ∉ ({a, y, q} : Finset V) → ⟪x a, x v⟫_ℝ = 0 → ⟪x p, x y⟫_ℝ = 0 → p ≠ y → p ≠ q →
    (∃ b ∈ ({a, y, q} : Finset V), b ∈ c) →
      q ∈ c ∧ overlap ℝ (x p) (x v) < overlap ℝ (x q) (x v)

/-- **Touched bases alone force nothing** (`touchedNeverForce`), however many (also infinitely many). -/
def TouchedNeverForce : Prop :=
  ∀ {V : Type} (x : V → E) (v : V) (F : Set (Finset V)), Cutting.IsRays x →
    (∀ t ∈ F, Exchange.IsBase x t ∧ v ∉ t ∧ Touched x v t) → ¬Cutting.Forces x F v

/-! ### 3. One untouched base -/

open Classical in
/-- **One untouched base** (`oneUntouched`).  If a finite list `F` of bases that miss `v` forces `v` to 0,
and at most one of them is untouched, then `F` has at least ten members: the untouched one and nine
others. -/
def OneUntouched : Prop :=
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)), Cutting.IsRays x →
    (∀ t ∈ F, Exchange.IsBase x t ∧ v ∉ t) → {t ∈ F | ¬Touched x v t}.card ≤ 1 →
    Cutting.Forces x F v → 10 ≤ F.card

end StrictOrder
