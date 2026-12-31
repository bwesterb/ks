import TwoFullTriples.Final

/-!
# Nine bases that keep one ray at 0: definitions (math-model 056ao, 056ao2, 056ao3)

Definitions only.  From other libraries: `E` (Euclidean 3-space), `IsEmbedding G x` (nonzero vectors on different lines, joined vertices at a right
angle, further right angles allowed) from `lean-rules`; `Cutting.IsRays`, `Cutting.Forces`, `Exchange.IsBase`.

**The 28 positions** of 056ao, in the numbering of its script: `f₀ f₁ f₂ = 0 1 2`, `m₀ m₁ m₂ = 3 4 5`, `g₀ g₁ g₂ = 6 7 8`,
`A … F = 9 … 14`, `Ā … F̄ = 15 … 20`, `H_A … H_F = 21 … 26`, `X = 27`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

/-- The nine triples. -/
def triples : List (Fin 28 × Fin 28 × Fin 28) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 15, 21), (10, 16, 22), (11, 17, 23), (12, 18, 24), (13, 19, 25), (14, 20, 26)]

/-- The table of 056ao, section 1, without the row `m₂ ⟂ D`: the right angles common to both patterns of 056ao3. -/
def contacts : List (Fin 28 × Fin 28) :=
  [(0, 15), (0, 16), (6, 16), (6, 17), (1, 18), (7, 18), (2, 8), (3, 15), (4, 17), (9, 19), (9, 14), (10, 19), (10, 20),
    (11, 13), (11, 20), (12, 13), (12, 14)]

/-- `X ⟂ H_U`. -/
def polar : List (Fin 28 × Fin 28) := [(21, 27), (22, 27), (23, 27), (24, 27), (25, 27), (26, 27)]

/-! ### The graph on 26 rays -/

/-- The 26 rays: `H_D` is `H_B` and `D̄` is `m₂`; the others keep their order. -/
def place : Fin 28 → Fin 26 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 5, 18, 19, 20, 21, 22, 21, 23, 24, 25]

/-- The nine bases: the nine triples at the 26 rays (`bases_eq`). -/
def bases : List (Fin 26 × Fin 26 × Fin 26) :=
  [(0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 15, 20), (10, 16, 21), (11, 17, 22), (12, 5, 21), (13, 18, 23), (14, 19, 24)]

/-- All right angles: inside the bases, the table, `X ⟂ H_U`. -/
def edges : List (Fin 26 × Fin 26) :=
  bases.flatMap (fun t => [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]) ++ (contacts ++ polar).map fun e => (place e.1, place e.2)

/-- The neighbours, as bits. -/
def nb : Fin 26 → ℕ := ![98310, 37, 259, 32816, 131112, 2101402, 196992, 352, 196, 1359872, 2949120, 4857856, 2121760, 8656896, 17306112, 1049097,
  2098241, 4196432, 8398336, 16796672, 33587712, 33625120, 33687552, 33824768, 34095104, 32505856]

/-- **The graph of 056ao on 26 rays**; that it is the one of the lists is `graph_adj`. -/
def G26 : SimpleGraph (Fin 26) where
  Adj v w := (nb v).testBit w = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel G26.Adj := fun v w => inferInstanceAs (Decidable ((nb v).testBit w = true))

/-- The marked ray. -/
def X : Fin 26 := 25

/-- **A placement without any further right angle**: nonzero vectors on different lines, orthogonal exactly along the edges. -/
structure IsExact {V : Type} (G : SimpleGraph V) (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  orth : ∀ v w, ⟪x v, x w⟫_ℝ = 0 ↔ G.Adj v w

/-- `y` is a rescaling of `x`. -/
def Par (y x : E) : Prop := ∃ r : ℝ, r ≠ 0 ∧ y = r • x

/-- The two placements are the same up to an orthogonal transformation, as systems of rays. -/
def Congruent {V : Type} (x y : V → E) : Prop := ∃ g : E ≃ₗᵢ[ℝ] E, ∀ v, Par (y v) (g (x v))

/-- Squared cosine of the angle between two rays. -/
noncomputable def cosSq (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ)

/-! ### The two quintics of 056ao2 -/

noncomputable def quinticR (v : ℝ) : ℝ := v ^ 5 + 9 * v ^ 4 + 62 * v ^ 3 + 62 * v ^ 2 - 39 * v - 79
noncomputable def quinticS (v : ℝ) : ℝ := v ^ 5 + 5 * v ^ 4 + 26 * v ^ 3 + 10 * v ^ 2 - 3 * v - 23

/-! ### Labelled positions, with possible coincidences (056ao3) -/

/-- **The common part of the two patterns of 056ao3**: nine orthogonal triples at the positions, the right angles of `contacts` and `polar`.  The first
three triples are full at `X`; in the six others the first two members are not perpendicular to `X`, and the unbarred one has squared cosine at most 1/2
with `X`.  Different triples are not the same three lines (stated for the triples of `E` and `F`, the only place where it is used). -/
structure Pattern (x : Fin 28 → E) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  triple : ∀ t ∈ triples, ⟪x t.1, x t.2.1⟫_ℝ = 0 ∧ ⟪x t.1, x t.2.2⟫_ℝ = 0 ∧ ⟪x t.2.1, x t.2.2⟫_ℝ = 0
  contact : ∀ e ∈ contacts ++ polar, ⟪x e.1, x e.2⟫_ℝ = 0
  active : ∀ i : Fin 28, i < 21 → ⟪x 27, x i⟫_ℝ ≠ 0
  low : ∀ i : Fin 28, 9 ≤ i → i < 15 → cosSq (x 27) (x i) ≤ 1 / 2
  differ : ¬(Par (x 13) (x 14) ∧ Par (x 19) (x 20) ∧ Par (x 25) (x 26))

end NineTriples
