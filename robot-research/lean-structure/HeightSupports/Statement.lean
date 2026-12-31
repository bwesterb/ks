import NineCuts.Main

/-!
# Minimum supports and intervals for heights: definitions (math-model 056bc, sections 1 and 2)

Definitions only.  Theorems: `Bounds.lean` (section 1), `Records.lean` (section 2), `Intervals.lean` (section 3), `Moving.lean`
(section 4); controls: `Examples.lean`.

From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines;
`IsBase x t`: `t` consists of three rays, pairwise at a right angle; `orthGraph x`: the graph of ALL right angles;
`cosSq u w`: the squared cosine of the angle, `|u·w|²` for unit representatives, so `c(v) = cosSq X (x v)`;
`NineCuts.bud k`: the table of 027h, section 2, for `k ≤ 8` (0, 0, 1/9, 1/5, 0.558², 0.69², (7/8)², (31/33)², (1599/1600)²).

`V` is any type of rays, `F` a finite set of triples of `V` (repeating a triple changes no smallest size).
`H` is the graph of the *specified* perpendicular pairs, `S` the set of rays that may be selected (the *active* rays).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace HeightSupports

section
variable {V : Type} (H : SimpleGraph V) (S : Set V)

/-- `c` is an independent set of active rays for the specified pairs. -/
def Indep (c : Set V) : Prop := c ⊆ S ∧ ∀ a ∈ c, ∀ b ∈ c, ¬H.Adj a b

/-- `c` meets every triple of the subfamily `G`. -/
def Meets (G : Finset (Finset V)) (c : Set V) : Prop := ∀ t ∈ G, ∃ a ∈ t, a ∈ c

/-- `G` can be met with `v` selected. -/
def CanSelect (G : Finset (Finset V)) (v : V) : Prop := ∃ c, Indep H S c ∧ Meets G c ∧ v ∈ c

/-- `G` can be met with `v` omitted. -/
def CanOmit (G : Finset (Finset V)) (v : V) : Prop := ∃ c, Indep H S c ∧ Meets G c ∧ v ∉ c

/-- `G` requires selecting some member of `D`. -/
def Requires (G : Finset (Finset V)) (D : Set V) : Prop := ∀ c, Indep H S c → Meets G c → ∃ a ∈ D, a ∈ c

/-- **`i(v)`**: the smallest size of a subfamily of `F` that cannot be met with `v` selected; infinity if there is none. -/
noncomputable def forbidSize (F : Finset (Finset V)) (v : V) : ℕ∞ := ⨅ (G : Finset (Finset V)) (_ : G ⊆ F ∧ ¬CanSelect H S G v), (G.card : ℕ∞)

/-- **`j(v)`**: the smallest size of a subfamily of `F` that cannot be met with `v` omitted; infinity if there is none. -/
noncomputable def forceSize (F : Finset (Finset V)) (v : V) : ℕ∞ := ⨅ (G : Finset (Finset V)) (_ : G ⊆ F ∧ ¬CanOmit H S G v), (G.card : ℕ∞)

end

/-- **The table `B`**: the values of 027h up to 8, and 1 from 9 on and at infinity. -/
noncomputable def B (k : ℕ∞) : ℝ := if k ≤ 8 then NineCuts.bud k.toNat else 1

/-- **A realisation of the weakened problem**: `x` gives rays, `X` is the prescribed direction, the triples of `F` are bases, every
specified pair is really perpendicular, and every ray that is not perpendicular to `X` may be selected.
(`H` may miss right angles.  `S` may contain rays that are perpendicular to `X`; the text takes `S` = all rays not perpendicular to `X`,
its program takes all rays without a *specified* right angle to `X`.) -/
structure Realises {V : Type} (H : SimpleGraph V) (S : Set V) (F : Finset (Finset V)) (x : V → E) (X : E) : Prop where
  rays : IsRays x
  pole : X ≠ 0
  bases : ∀ t ∈ F, IsBase x t
  pairs : ∀ a b, H.Adj a b → ⟪x a, x b⟫_ℝ = 0
  active : ∀ a, ⟪X, x a⟫_ℝ ≠ 0 → a ∈ S

/-- All pairs inside the triples are specified. -/
def Full {V : Type} (H : SimpleGraph V) (F : Finset (Finset V)) : Prop := ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → H.Adj a b

end HeightSupports
