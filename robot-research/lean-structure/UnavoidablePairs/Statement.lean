import EightOutsiders.Statement
import LinearRelations.Statement

/-!
# Unavoidable pairs, and nine outsiders: definitions and statements (math-model 049zi, and 049zf section 6)

Definitions and statements only.  Proofs: `Main.lean`, `Nine.lean`, `Extend.lean` (peeling); controls: `Examples.lean`; axioms: `Ax.lean`.

From `EightOutsiders`: `NoFourCycle G`; `OneNeighbour G Q` (every vertex outside `Q` has at most one neighbour in `Q`); `IsColouring G W c`
(`c` is the set of the selected vertices of `W`); `Suffice G Q s` (some at most `s` vertices of `Q` can be named such that every colouring of `Q`
that avoids them extends to `G`); `ClosedPerp x Q` (a closed set of rays).  The vertices outside `Q` are the outsiders.
-/

open TriangleRules LinearRelations EightOutsiders
open scoped InnerProductSpace

namespace UnavoidablePairs

variable {V : Type}

/-- `F` is a family of colourings of `Q`, none of which extends to `G`; any at most `r` vertices of `Q` are omitted together by some member
(so `F` is not empty). -/
structure Family (G : SimpleGraph V) (Q : Set V) (r : ℕ) (F : Set (Set V)) : Prop where
  colours : ∀ c ∈ F, IsColouring G Q c
  omits : ∀ X ⊆ Q, X.encard ≤ r → ∃ c ∈ F, Disjoint c X
  none : ∀ c ∈ F, ¬∃ d, IsColouring G Set.univ d ∧ d ∩ Q = c

/-- The situation after peeling: every outsider has degree at least three in `G` and lies on a triangle of `G`. -/
structure Peeled (G : SimpleGraph V) (Q : Set V) : Prop where
  degree : ∀ v ∉ Q, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c
  triangle : ∀ v ∉ Q, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b

/-- Every member of the family selects `a` or `b`. -/
def Unavoidable (F : Set (Set V)) (a b : V) : Prop := ∀ c ∈ F, a ∈ c ∨ b ∈ c

/-- The unavoidable pairs of different vertices of `Q`. -/
def unavoidablePairs (Q : Set V) (F : Set (Set V)) : Set (Sym2 V) := {p | ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ Unavoidable F a b ∧ p = s(a, b)}

/-- Two unavoidable pairs without a common member. -/
def TwoDisjoint (Q : Set V) (F : Set (Set V)) : Prop :=
  ∃ a ∈ Q, ∃ b ∈ Q, ∃ a' ∈ Q, ∃ b' ∈ Q, a ≠ b ∧ a' ≠ b' ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' ∧ Unavoidable F a b ∧ Unavoidable F a' b'

/-- The outside edge `u w` lies on a triangle with the vertex `q` of `Q`. -/
def Matched (G : SimpleGraph V) (Q : Set V) (u w q : V) : Prop := u ∉ Q ∧ w ∉ Q ∧ q ∈ Q ∧ G.Adj u w ∧ G.Adj u q ∧ G.Adj w q

/-- The outsiders are eight vertices with the triangles `z a b`, `z c d`, `e f u` and precisely the two other edges `a e`, `c f`, and both of
these lie on triangles with a vertex of `Q`. -/
def Exceptional (G : SimpleGraph V) (Q : Set V) : Prop :=
  ∃ z a b c d e f u : V, [z, a, b, c, d, e, f, u].Nodup ∧ (∀ v, v ∉ Q ↔ v ∈ [z, a, b, c, d, e, f, u]) ∧
    (∀ v ∉ Q, ∀ w ∉ Q, G.Adj v w ↔ s(v, w) ∈ [s(z, a), s(z, b), s(a, b), s(z, c), s(z, d), s(c, d), s(e, f), s(e, u), s(f, u), s(a, e), s(c, f)]) ∧
    (∃ q, Matched G Q a e q) ∧ ∃ q, Matched G Q c f q

/-- **049zi, the table.**  At least six outsiders; 6, 7, 8 outsiders: at least 8, 4, 1 unavoidable pairs, two of them disjoint for 6 and 7; and
just one pair at eight outsiders only in the exceptional shape. -/
def PairsTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G → OneNeighbour G Q → Family G Q 1 F →
    6 ≤ Qᶜ.encard ∧ (Peeled G Q →
      (Qᶜ.encard = 6 → 8 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F) ∧
      (Qᶜ.encard = 7 → 4 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F) ∧
      (Qᶜ.encard = 8 → 1 ≤ (unavoidablePairs Q F).encard ∧ ((unavoidablePairs Q F).encard = 1 → Exceptional G Q)))

/-- **049zi, the stronger test**: with at most eight outsiders, if the vertex `q` of `Q` that supports an outside edge `u w` is never selected, then
there are eight outsiders, `u w` is the only such edge, and there are at least five unavoidable pairs, two of them disjoint. -/
def UnselectedTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G → OneNeighbour G Q → Family G Q 1 F → Peeled G Q →
    Qᶜ.encard ≤ 8 → ∀ u w q, Matched G Q u w q → (∀ c ∈ F, q ∉ c) →
      Qᶜ.encard = 8 ∧ (∀ u' w' q', Matched G Q u' w' q' → (∀ c ∈ F, q' ∉ c) → s(u', w') = s(u, w)) ∧
        5 ≤ (unavoidablePairs Q F).encard ∧ TwoDisjoint Q F

/-- **049zi, supports**: through seven outsiders each has a neighbour in `Q`; of eight at most one has none. -/
def SupportTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G → OneNeighbour G Q → Family G Q 1 F → Peeled G Q →
    (Qᶜ.encard ≤ 7 → ∀ v ∉ Q, ∃ q ∈ Q, G.Adj v q) ∧
    (Qᶜ.encard ≤ 8 → ∀ u ∉ Q, ∀ v ∉ Q, (∀ q ∈ Q, ¬G.Adj u q) → (∀ q ∈ Q, ¬G.Adj v q) → u = v)

/-- **Peeling**: if there are finitely many outsiders, some of them can be deleted such that the others (with `Q`: the set `W`) are peeled, and every
colouring of `W` extends to `G`. -/
def PeelingTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V), Qᶜ.Finite →
    ∃ W, Q ⊆ W ∧ Peeled (G.induce W) {v | (v : V) ∈ Q} ∧ ∀ c, IsColouring G W c → ∃ d, IsColouring G Set.univ d ∧ d ∩ W = c

/-! ### Coordinates -/

/-- `p` has coordinates in `K`: some multiple of `p ≠ 0` has all three (in the usual orthonormal basis). -/
def Over (K : Subfield ℝ) (p : E) : Prop := IsKRay K (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis p

/-- `L` is `K` or a quadratic extension of `K`. -/
def QuadStep (K L : Subfield ℝ) : Prop := ∃ u : ℝ, (∃ b ∈ K, ∃ c ∈ K, u ^ 2 + b * u + c = 0) ∧ L = Subfield.closure ((K : Set ℝ) ∪ {u})

/-- **049zi, the field bound**: rays in space, `Q` closed and with coordinates in `K`: with at most eight outsiders all rays have coordinates in a field that
arises from `K` by at most two quadratic extensions, one of them if there are seven outsiders. -/
def FieldTheorem : Prop :=
  ∀ (V : Type) (x : V → E) (Q : Set V) (F : Set (Set V)) (K : Subfield ℝ), BowTies.IsRays x → ClosedPerp x Q → Family (orthGraph x) Q 1 F →
    Peeled (orthGraph x) Q → (∀ v ∈ Q, Over K (x v)) →
      (Qᶜ.encard ≤ 8 → ∃ K₁ K₂, QuadStep K K₁ ∧ QuadStep K₁ K₂ ∧ ∀ v, Over K₂ (x v)) ∧
      (Qᶜ.encard = 7 → ∃ K₁, QuadStep K K₁ ∧ ∀ v, Over K₁ (x v))

/-! ### Nine outsiders (049zf, section 6) -/

/-- **At most nine outsiders: three omissions suffice.** -/
def NineTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V), NoFourCycle G → OneNeighbour G Q → Qᶜ.encard ≤ 9 → Suffice G Q 3

/-- The triangles of outsiders. -/
def outsideTriangles (G : SimpleGraph V) (Q : Set V) : Set (Finset V) := {t | G.IsNClique 3 t ∧ ∀ v ∈ t, v ∉ Q}

/-- **Nine outsiders and a family that omits any two vertices together** (no assumption of peeling: `Peeled` is a conclusion). -/
def NineFamilyTheorem : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (Q : Set V) (F : Set (Set V)), NoFourCycle G → OneNeighbour G Q → Family G Q 2 F → Qᶜ.encard = 9 →
    Peeled G Q ∧
    (∀ v ∉ Q, ∃ q ∈ Q, G.Adj v q ∧ ∃ c ∈ F, q ∈ c) ∧
    6 ≤ {q | q ∈ Q ∧ ∃ v ∉ Q, G.Adj v q}.encard ∧
    ((outsideTriangles G Q).encard = 3 ∨ (outsideTriangles G Q).encard = 4) ∧
    (∀ u w q, Matched G Q u w q → ∃ t ∈ outsideTriangles G Q, u ∈ t ∨ w ∈ t) ∧
    ((outsideTriangles G Q).encard = 3 → ∀ u ∉ Q, ∀ w ∉ Q, u ≠ w → ∀ q ∈ Q, G.Adj u q → G.Adj w q → G.Adj u w)

/-- **The field consequence for nine outsiders**: every component of the graph of the outsiders needs at most one quadratic extension. -/
def NineFieldTheorem : Prop :=
  ∀ (V : Type) (x : V → E) (Q : Set V) (F : Set (Set V)) (K : Subfield ℝ), BowTies.IsRays x → ClosedPerp x Q → Family (orthGraph x) Q 2 F →
    Qᶜ.encard = 9 → (∀ v ∈ Q, Over K (x v)) → ∀ v : ↥Qᶜ, ∃ K₁, QuadStep K K₁ ∧
      ∀ w : ↥Qᶜ, ((orthGraph x).induce Qᶜ).Reachable v w → Over K₁ (x w)

end UnavoidablePairs
