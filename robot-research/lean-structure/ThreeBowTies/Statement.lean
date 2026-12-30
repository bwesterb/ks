import WeightedWinners.Statement

/-!
# Three bow-ties and five loose bases on thirty rays: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 042 (`three-bowties/042-thirty-rays.md`), by another
model.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: nonzero vectors on different lines, and no set of rays without
two orthogonal members meets every orthogonal triple; `orthGraph x`: the graph of all right angles;
`IsEmbedding G x`: nonzero vectors on different lines, joined vertices orthogonal; `GraphUncolourable G T`;
`EndPrices.bases G`: the triangles of `G` (the *bases*); `EndPrices.IsShared G v`: `v` is in two bases or more (the
*centre* of a bow-tie); `EndPrices.Flat G`: every ray is in one base or in two; `ThreeLoose.numExtra G`: the number of
right angles in no base (*extra pairs*, `E` in the text); `ThreeLoose.Pieces x L W`: the rays consist of the loose bases
`L j` and the bow-ties `W i` without common rays, and there are no other bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeBowTies

open EndPrices (bases IsShared Flat)
open ThreeLoose (numExtra Pieces)

/-- **A system of `s` bow-ties and `11 - 2 s` loose bases**, without a colouring; `G` is the graph of all right angles.
`33 - s` rays, exactly eleven bases, every ray in one base or two, at most one shared ray in a base. -/
structure Fam {V : Type} [Fintype V] (s : ℕ) (G : SimpleGraph V) (x : V → E) : Prop where
  emb : IsEmbedding G x
  full : ∀ v w, v ≠ w → ⟪x v, x w⟫_ℝ = 0 → G.Adj v w
  unc : GraphUncolourable G (bases G)
  flat : Flat G
  one : ∀ t ∈ bases G, {v ∈ t | IsShared G v}.card ≤ 1
  rays : Fintype.card V + s = 33
  eleven : (bases G).card = 11

/-! ### Statements -/

/-- **math-model 042**: thirty real rays without a colouring whose bases are exactly three disjoint bow-ties and five
loose bases have at least 33 right angles in no base. -/
def ThirtyThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 5 → Fin 3 → V) (W : Fin 3 → Fin 5 → V), Pieces x L W → 33 ≤ numExtra (orthGraph x)

/-- The same, all right angles counted: at least 66. -/
def SixtySix : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 5 → Fin 3 → V) (W : Fin 3 → Fin 5 → V), Pieces x L W → 66 ≤ (orthGraph x).edgeFinset.card

/-- The same with the structure given by counts: 30 rays, exactly eleven bases, every ray in one base or in two, at
most one ray of each base in two. -/
def ThirtyThreeFlat : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 30 → (bases (orthGraph x)).card = 11 →
    Flat (orthGraph x) → (∀ t ∈ bases (orthGraph x), {v ∈ t | IsShared (orthGraph x) v}.card ≤ 1) →
      33 ≤ numExtra (orthGraph x)

end ThreeBowTies
