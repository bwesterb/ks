import FourLoose.Main

/-!
# A density restriction at high base counts: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046e (`four-loose/046e-density-at-fifteen-bases.md`), by another model.  It builds on 046d (library `FourLoose`).

Words: `x : V → E` the rays (nonzero vectors on different lines, `IsRays`), `orthGraph x` all right angles among them, `T` a finite list of bases,
`Flat T`: every ray in at most two of them; `numShared T`: the number of rays in two bases ("centres", the edges of the graph of bases); for a part `S` of
the list, `inner T S`: the centres with both bases in `S` (the edges of the induced graph); `loose T`: the bases without a centre;
`GraphUncolourable G T`: no set of rays without a joined pair meets every base of `T`.
-/

open scoped InnerProductSpace

namespace DenseFifteen

open Classical TriangleRules
open FlatBudget (Flat numShared)
open SinksCandidates (inner)
open FourLoose (loose V3 form Par ray)

/-! ### 1. The table (section 1) -/

/-- **The table of section 1.**  Among 9, 10, 11, 12, 13 bases of a flat list of bases of space there are at most 11, 13, 15, 16, 18 centres.
No colouring, no number of rays is assumed. -/
def EdgeTable : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T S : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T → S ⊆ T →
    (S.card = 9 → (inner T S).card ≤ 11) ∧ (S.card = 10 → (inner T S).card ≤ 13) ∧ (S.card = 11 → (inner T S).card ≤ 15) ∧
    (S.card = 12 → (inner T S).card ≤ 16) ∧ (S.card = 13 → (inner T S).card ≤ 18)

/-- The table for the whole list, as least numbers of rays: 9, …, 13 bases of a flat list have at least 16, 17, 18, 20, 21 different rays. -/
def FewestRays : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    (T.card = 9 → 16 ≤ (T.biUnion id).card) ∧ (T.card = 10 → 17 ≤ (T.biUnion id).card) ∧ (T.card = 11 → 18 ≤ (T.biUnion id).card) ∧
    (T.card = 12 → 20 ≤ (T.biUnion id).card) ∧ (T.card = 13 → 21 ≤ (T.biUnion id).card)

/-! ### 2. The equality cases on ten and eleven bases -/

/-- The eleven bases, as places in the list of 18 rays: the ten of 046d and `{c, d, e}`. -/
def elevenBases : List (Fin 18 × Fin 18 × Fin 18) :=
  [(0, 5, 9), (0, 1, 11), (1, 2, 7), (2, 3, 6), (3, 4, 10), (4, 8, 12), (5, 6, 13), (7, 8, 14), (9, 10, 15), (11, 12, 16), (15, 16, 17)]

/-- `N(x, y)` of the text: the common normal in the coordinates of `form u`. -/
def normal (u : ℝ) (p q : V3) : V3 :=
  ((1 + u - u ^ 2) * (p.2.1 * q.2.2 - p.2.2 * q.2.1), (u ^ 2 - 1) * (1 + u - u ^ 2) * (p.2.2 * q.1 - p.1 * q.2.2), (u ^ 2 - 1) * (p.1 * q.2.1 - p.2.1 * q.1))

/-- The eighteen rays: the seventeen of 046d and `e = N(c, d)`. -/
noncomputable def ray18 (u : ℝ) (i : Fin 18) : V3 := if h : i.1 < 17 then ray u ⟨i.1, h⟩ else normal u (ray u 15) (ray u 16)

/-- The places `i`, `j` occur together in one of the eleven bases. -/
def Together (i j : Fin 18) : Prop := i ≠ j ∧ ∃ b ∈ elevenBases, (i = b.1 ∨ i = b.2.1 ∨ i = b.2.2) ∧ (j = b.1 ∨ j = b.2.1 ∨ j = b.2.2)

/-- The three rays of an entry of the list, as a set. -/
noncomputable def triple {V : Type} (r : Fin 18 → V) (b : Fin 18 × Fin 18 × Fin 18) : Finset V := {r b.1, r b.2.1, r b.2.2}

/-- **Equality on ten bases**: ten bases with 13 centres are the ten bases of 046d. -/
def EqualTen : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    T.card = 10 → numShared T = 13 → ∃ r : Fin 17 → V, Function.Injective r ∧ T = (FourLoose.tenBases.map fun b => {r b.1, r b.2.1, r b.2.2}).toFinset

/-- **Equality on eleven bases.**  Eleven bases with 15 centres are the ten bases of 046d and `{c, d, e}`; in suitable coordinates the 18 rays are the
rays `ray18 u i` for the root `u` of `u³ = u + 1`, and the only right angles among them are those in the eleven bases. -/
def EqualEleven : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    T.card = 11 → numShared T = 15 → ∃ r : Fin 18 → V, Function.Injective r ∧ T = (elevenBases.map (triple r)).toFinset ∧
      ∃ u : ℝ, 1 < u ∧ u ^ 3 = u + 1 ∧ (∃ L : E ≃ₗ[ℝ] V3, (∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q)) ∧ ∀ i, Par (L (x (r i))) (ray18 u i)) ∧
        ∀ i j, ⟪x (r i), x (r j)⟫_ℝ = 0 ↔ Together i j

/-! ### 3. The covering test (section 2) -/

/-- **The covering test of section 2.**  Eighteen different rays with the eleven bases and four more bases `y a`, all 30 rays different: there are a set
`s` of the eighteen rays that meets the eleven bases and a slot `c a` in each of the four bases, all these rays pairwise not at a right angle. -/
def CoverTest15 : Prop :=
  ∀ (x : Fin 18 → E) (y : Fin 4 → Fin 3 → E), (∀ i, x i ≠ 0) → (∀ a j, y a j ≠ 0) → (∀ i j, i ≠ j → ∀ r : ℝ, x j ≠ r • x i) →
    (∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j) → (∀ i a j, ∀ r : ℝ, y a j ≠ r • x i) →
    (∀ b ∈ elevenBases, ⟪x b.1, x b.2.1⟫_ℝ = 0 ∧ ⟪x b.1, x b.2.2⟫_ℝ = 0 ∧ ⟪x b.2.1, x b.2.2⟫_ℝ = 0) →
    (∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) →
    ∃ (s : Finset (Fin 18)) (c : Fin 4 → Fin 3), (∀ b ∈ elevenBases, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≠ 0) ∧ (∀ i ∈ s, ∀ a, ⟪x i, y a (c a)⟫_ℝ ≠ 0) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0

/-! ### 4. The theorem -/

/-- **The theorem of 046e.**  A flat list of bases on `n` different rays without a colouring has at most three loose bases if `n ≤ 30` and there are at
least 15 bases, and at most two if `n ≤ 29` and there are at least 16; and (with 046d) at most three if `n ≤ 29` and there are at least 14.  `G` may contain
fewer right angles than there are; `V` may contain more rays. -/
def TheTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → ((T.biUnion id).card ≤ 30 → 15 ≤ T.card → (loose T).card ≤ 3) ∧ ((T.biUnion id).card ≤ 29 → 16 ≤ T.card → (loose T).card ≤ 2) ∧
      ((T.biUnion id).card ≤ 29 → 14 ≤ T.card → (loose T).card ≤ 3)

/-- **What geometry alone gives** (section 3), for every flat list of bases, with or without a colouring: at most two loose bases for `n ≤ 29` and at least 16
bases; at most three for `n ≤ 31` and at least 16 bases (the text has `n ≤ 30`), for `n ≤ 29` and at least 15, for `n ≤ 28` and at least 14. -/
def GeometryAlone : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    ((T.biUnion id).card ≤ 29 → 16 ≤ T.card → (loose T).card ≤ 2) ∧ ((T.biUnion id).card ≤ 31 → 16 ≤ T.card → (loose T).card ≤ 3) ∧
      ((T.biUnion id).card ≤ 29 → 15 ≤ T.card → (loose T).card ≤ 3) ∧ ((T.biUnion id).card ≤ 28 → 14 ≤ T.card → (loose T).card ≤ 3)

end DenseFifteen
