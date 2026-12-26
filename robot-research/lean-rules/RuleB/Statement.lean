import TriangleRules.Statement

/-!
# Rule B (the frame is a base): definitions and statements

Statements only (as `Prop`s).  Proofs: `Base.lean` (twelve colourings), `Rule.lean` (rule B).
Written after a hand proof.  Definitions of `E`, `IsEmbedding`, `Realizes`,
`VectorUncolourable`, `GraphUncolourable`, `sg`, `InClass`, `IsFrame`, `OffPlanes`:
theory/check-L2/TriangleRules/Statement.lean.
-/

open scoped InnerProductSpace

namespace TriangleRules

variable {V : Type*}

/-- A listed triple of kind (i): no vector in a coordinate plane, none in class `k`. -/
def Kind1 (x : V → E) (T : Finset (Finset V)) (a b c : E) (k : Fin 4) : Prop :=
  ∃ t ∈ T, (∀ v ∈ t, OffPlanes a b c (x v)) ∧ ∀ v ∈ t, ¬InClass a b c k (x v)

/-- A listed triple of kind (ii) for the axis `a` (with the other axes `b`, `c`) and the sign
`s`: a member `u` orthogonal to `a` with `s (u·b)(u·c) > 0`, the other two members in no
coordinate plane.  (So `u` is on no axis and the triple does not contain a vector on the
axis `a`.) -/
def Kind2 (x : V → E) (T : Finset (Finset V)) (a b c : E) (s : ℝ) : Prop :=
  ∃ t ∈ T, ∃ u ∈ t, ⟪x u, a⟫_ℝ = 0 ∧ 0 < s * (⟪x u, b⟫_ℝ * ⟪x u, c⟫_ℝ) ∧
    ∀ v ∈ t, v ≠ u → OffPlanes a b c (x v)

/-- **Base lemma: twelve colourings** (`baseLemma`).  Any frame `a, b, c` (a listed triple or
not), any class `k` of octants, any of the three axes: there is a listed triple of kind (i)
for `k`, or one of kind (ii) for that axis, on the face of the octant `k`.
The signs `sg k i` are those of the octant: `+++`, `-++`, `+-+`, `++-` for `k = 0, 1, 2, 3`. -/
def BaseLemma : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (a b c : E),
    Realizes x T → VectorUncolourable x T → IsFrame a b c → ∀ k : Fin 4,
    (Kind1 x T a b c k ∨ Kind2 x T a b c (sg k 1 * sg k 2)) ∧
    (Kind1 x T a b c k ∨ Kind2 x T b a c (sg k 0 * sg k 2)) ∧
    (Kind1 x T a b c k ∨ Kind2 x T c a b (sg k 0 * sg k 1))

/-! ### Rule B for graphs -/

/-- All vertices with a vector orthogonal to that of `a` are joined to `a`. -/
def FullAt (G : SimpleGraph V) (x : V → E) (a : V) : Prop :=
  ∀ u, u ≠ a → ⟪x a, x u⟫_ℝ = 0 → G.Adj a u

/-- The whole graph is full: orthogonal implies joined. -/
def Full (G : SimpleGraph V) (x : V → E) : Prop := ∀ a, FullAt G x a

open Classical in
/-- `A`: the triangles of `G` without `p`, `q`, `r` and without a neighbour of one of them. -/
noncomputable def away [Fintype V] (G : SimpleGraph V) (p q r : V) : Finset (Finset V) :=
  {t ∈ G.cliqueFinset 3 | ∀ v ∈ t, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ ¬G.Adj p v ∧ ¬G.Adj q v ∧ ¬G.Adj r v}

/-- `U_a`: the neighbours `u` of `a` that lie in a triangle of `G` that does not contain `a`
and contains neither `b`, `c` nor a neighbour of `b` or `c`.  (Then `u` is not `b` or `c`.) -/
def side (G : SimpleGraph V) (a b c : V) : Set V :=
  {u | G.Adj a u ∧ ∃ t, G.IsNClique 3 t ∧ u ∈ t ∧ a ∉ t ∧
    ∀ v ∈ t, v ≠ b ∧ v ≠ c ∧ ¬G.Adj b v ∧ ¬G.Adj c v}

/-- The sign of this number is the type of `u` with respect to `b`, `c`. -/
noncomputable def tp (x : V → E) (u b c : V) : ℝ := ⟪x u, x b⟫_ℝ * ⟪x u, x c⟫_ℝ

/-- All vertices of `U_a` have the same type (weakly: no two have opposite types). -/
def OneType (G : SimpleGraph V) (x : V → E) (a b c : V) : Prop :=
  ∀ u ∈ side G a b c, ∀ u' ∈ side G a b c, 0 ≤ tp x u b c * tp x u' b c

open Classical in
/-- **Rule B, the twelve cells** (`ruleBCells`).  `{p, q, r}` a triangle of `G`.  Every
triangle of `A` can be given one class `m t` of octants such that for every class `k` and
every axis at which the graph is full: a triangle of `A` has class `k`, or a vertex of `U`
of that axis has the type of `k`. -/
def RuleBCells : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r →
    ∃ m : Finset V → Fin 4, ∀ k,
      (FullAt G x p → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G p q r, 0 < sg k 1 * sg k 2 * tp x u q r) ∧
      (FullAt G x q → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G q p r, 0 < sg k 0 * sg k 2 * tp x u p r) ∧
      (FullAt G x r → (∃ t ∈ away G p q r, m t = k) ∨
        ∃ u ∈ side G r p q, 0 < sg k 0 * sg k 1 * tp x u p q)

open Classical in
/-- **Rule B, `U_p` empty: four triangles** (`ruleB4`). -/
def RuleB4 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r → FullAt G x p →
    side G p q r = ∅ → 4 ≤ (away G p q r).card

open Classical in
/-- **Rule B, `U_p` of one type: two triangles** (`ruleB2`). -/
def RuleB2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r → FullAt G x p →
    OneType G x p q r → 2 ≤ (away G p q r).card

open Classical in
/-- **Rule B, `U_p` and `U_q` each of one type: three triangles** (`ruleB3`). -/
def RuleB3 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r → FullAt G x p → FullAt G x q →
    OneType G x p q r → OneType G x q p r → 3 ≤ (away G p q r).card

open Classical in
/-- **Rule B as the solver uses it** (`ruleBCount`): full graph, only the sizes of the three
sets `U`.  `{p, q, r}` any triangle, in any order. -/
def RuleBCount : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E),
    IsEmbedding G x → Full G x → GraphUncolourable G (G.cliqueFinset 3) →
    ∀ p q r, G.Adj p q → G.Adj p r → G.Adj q r →
    (side G p q r = ∅ → 4 ≤ (away G p q r).card) ∧
    ((side G p q r).Subsingleton → 2 ≤ (away G p q r).card) ∧
    ((side G p q r).Subsingleton → (side G q p r).Subsingleton → 3 ≤ (away G p q r).card)

end TriangleRules

namespace TriangleRules

variable {V : Type*}

/-! ### Rule B read off a partial graph

`F` is the full graph, `K` a part of it (the pairs known to a solver).  The triangles are
those of `F`; "untouched" is judged with the pairs of `K` only. -/

open Classical in
/-- The triangles of `F` without `p`, `q`, `r` and without a `K`-neighbour of one of them. -/
noncomputable def awayK [Fintype V] (F K : SimpleGraph V) (p q r : V) : Finset (Finset V) :=
  {t ∈ F.cliqueFinset 3 | ∀ v ∈ t, v ≠ p ∧ v ≠ q ∧ v ≠ r ∧ ¬K.Adj p v ∧ ¬K.Adj q v ∧ ¬K.Adj r v}

/-- The `F`-neighbours `u` of `a` that lie in a triangle of `F` that does not contain `a` and
contains neither `b`, `c` nor a `K`-neighbour of `b` or `c`. -/
def sideK (F K : SimpleGraph V) (a b c : V) : Set V :=
  {u | F.Adj a u ∧ ∃ t, F.IsNClique 3 t ∧ u ∈ t ∧ a ∉ t ∧
    ∀ v ∈ t, v ≠ b ∧ v ≠ c ∧ ¬K.Adj b v ∧ ¬K.Adj c v}

open Classical in
/-- **Rule B for a partial graph** (`ruleBPartial`).  `F` full and without colouring, `K` any
part of `F`, `{p, q, r}` a triangle of `F`.  With `K = F` this is `RuleBCount`. -/
def RuleBPartial : Prop :=
  ∀ {V : Type} [Fintype V] (F K : SimpleGraph V) (x : V → E),
    IsEmbedding F x → Full F x → GraphUncolourable F (F.cliqueFinset 3) →
    (∀ v w, K.Adj v w → F.Adj v w) →
    ∀ p q r, F.Adj p q → F.Adj p r → F.Adj q r →
    (sideK F K p q r = ∅ → 4 ≤ (awayK F K p q r).card) ∧
    ((sideK F K p q r).Subsingleton → 2 ≤ (awayK F K p q r).card) ∧
    ((sideK F K p q r).Subsingleton → (sideK F K q p r).Subsingleton →
      3 ≤ (awayK F K p q r).card)

end TriangleRules
