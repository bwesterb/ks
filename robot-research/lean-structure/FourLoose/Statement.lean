import FourLoose.Space

/-!
# Four loose bases are impossible at 14 bases on 29 rays: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046d (`four-loose/046d-four-loose-bases.md`), by another model.

Words as in `SixCycles.Statement` (046c): `x : V → E` the rays (nonzero vectors on different lines, `IsRays`), `orthGraph x` all right angles among
them, `T` a finite list of bases, `Flat T`: every ray in at most two of them; a base is *loose* if none of its rays lies in a second base of the list;
`GraphUncolourable G T`: no set of rays without a joined pair meets every base of `T`; `numPairs T` = **W**.
-/

open scoped InnerProductSpace

namespace FourLoose

open Classical TriangleRules
open FlatBudget (Flat numPairs numShared sharedIn)

/-! ### 1. The theorem -/

/-- The loose bases of the list. -/
noncomputable def loose {V : Type} (T : Finset (Finset V)) : Finset (Finset V) := T.filter fun t => (sharedIn T t).card = 0

/-- **The theorem of 046d.**  14 bases of 29 different rays, each ray in one or two of them, at least four bases loose: there is a selection of one ray
from every base without a right angle, i.e. a set of rays without a right angle that meets every base. -/
def TheTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Flat T →
    T.card = 14 → (T.biUnion id).card = 29 → 4 ≤ (loose T).card → ¬GraphUncolourable (orthGraph x) T

/-- The same as a bound: a list as above without a colouring has at most three loose bases and `W ≤ 21`.  `G` may contain fewer right angles than there are. -/
def AtMostThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → Flat T →
    GraphUncolourable G T → T.card = 14 → (T.biUnion id).card = 29 → (loose T).card ≤ 3 ∧ numPairs T ≤ 21

/-! ### 2. The one-parameter family (section 2)

The seventeen active rays in the order `01, 12, 23, 34, 45, 06, 36, 27, 57, 08, 48, 19, 59, a, b, c, d` of the text. -/

/-- The inner product in the coordinates of section 2: `T x₁ y₁ + x₂ y₂ + V x₃ y₃` with `T = u² - 1`, `V = 1 + u - u²`. -/
def form (u : ℝ) (p q : V3) : ℝ := (u ^ 2 - 1) * p.1 * q.1 + p.2.1 * q.2.1 + (1 + u - u ^ 2) * p.2.2 * q.2.2

/-- The seventeen active rays for the parameter `u` (the table `RAYS` of `parameter.py`). -/
def ray (u : ℝ) : Fin 17 → V3 := ![
  (0, u, 1), (1, 0, 0), (0, 0, 1), (1, u ^ 2 - 1, 0), (-1, 1, -1),
  (-(1 + u - u ^ 2), -((u ^ 2 - 1) * (1 + u - u ^ 2)), u * (u ^ 2 - 1)), (-1, 1, 0), (0, 1, 0), (1 + u - u ^ 2, 0, -(u ^ 2 - 1)),
  (1 + u, -(1 + u - u ^ 2), u), (-(1 + u - u ^ 2), 1 + u - u ^ 2, u ^ 2), (0, -(1 + u - u ^ 2), u), (-1, -u, -1),
  (1, u ^ 2 - 1, u), (1, 0, 1), (1 + u - u ^ 2, 2 * u ^ 2 - u - 1, u - u ^ 2), (-1, u ^ 2 - u, u - 1)]

/-- The ten bases, as places in the list of active rays. -/
def tenBases : List (Fin 17 × Fin 17 × Fin 17) :=
  [(0, 5, 9), (0, 1, 11), (1, 2, 7), (2, 3, 6), (3, 4, 10), (4, 8, 12), (5, 6, 13), (7, 8, 14), (9, 10, 15), (11, 12, 16)]

/-- **Section 2.**  Seventeen different rays with the ten bases are, in suitable coordinates, the rays `ray u i` for a number `u` with
`1 < u < (1 + √5) / 2`, and orthogonality is that of `form u`. -/
def OneParameter : Prop :=
  ∀ x : Fin 17 → E, (∀ i, x i ≠ 0) → (∀ i j, i ≠ j → ∀ r : ℝ, x j ≠ r • x i) →
    (∀ b ∈ tenBases, ⟪x b.1, x b.2.1⟫_ℝ = 0 ∧ ⟪x b.1, x b.2.2⟫_ℝ = 0 ∧ ⟪x b.2.1, x b.2.2⟫_ℝ = 0) →
    ∃ u : ℝ, 1 < u ∧ u ^ 2 < 1 + u ∧ ∃ L : E ≃ₗ[ℝ] V3, (∀ p q, ⟪p, q⟫_ℝ = form u (L p) (L q)) ∧ ∀ i, Par (L (x i)) (ray u i)

/-! ### 3. What a failure needs (section 4) -/

/-- **Section 4.**  `n ≤ 4` disjoint bases (`y a j`, `a` the base, `j` the slot), all their rays different, and a set `forb` of forbidden slots.
If every choice of one slot per base contains a forbidden slot or a right angle, then at least three slots are forbidden, two of them in one base. -/
def FailureNeeds : Prop :=
  ∀ (y : Fin 4 → Fin 3 → E), (∀ a j, y a j ≠ 0) → (∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j) →
    (∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) → ∀ forb : Finset (Fin 4 × Fin 3),
    (∀ c : Fin 4 → Fin 3, (∃ a, (a, c a) ∈ forb) ∨ ∃ a b, a ≠ b ∧ ⟪y a (c a), y b (c b)⟫_ℝ = 0) →
    3 ≤ forb.card ∧ ∃ a, 2 ≤ (forb.filter fun p => p.1 = a).card

/-- **Section 4, the split 2 + 1.**  If two selections on the other bases both fail with exactly three forbidden slots, two of them in one base and the
third in another one, then the forbidden slots are the same. -/
def SplitSame : Prop :=
  ∀ (y : Fin 4 → Fin 3 → E), (∀ a j, y a j ≠ 0) → (∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j) →
    (∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) → ∀ forb forb' : Finset (Fin 4 × Fin 3),
    (∀ f ∈ [forb, forb'], (∀ c : Fin 4 → Fin 3, (∃ a, (a, c a) ∈ f) ∨ ∃ a b, a ≠ b ∧ ⟪y a (c a), y b (c b)⟫_ℝ = 0) ∧
      ∃ a b, a ≠ b ∧ (f.filter fun p => p.1 = a).card = 2 ∧ (f.filter fun p => p.1 = b).card = 1 ∧ f.card = 3) →
    forb = forb'

/-! ### 4. The covering test (sections 3 and 5) -/

/-- **The covering test.**  Seventeen different rays with the ten bases and four more bases `y a`, all 29 rays different: there are a set `s` of
active rays that meets the ten bases and a slot `c a` in each of the four bases, all these rays pairwise not at a right angle. -/
def CoverTest : Prop :=
  ∀ (x : Fin 17 → E) (y : Fin 4 → Fin 3 → E), (∀ i, x i ≠ 0) → (∀ a j, y a j ≠ 0) → (∀ i j, i ≠ j → ∀ r : ℝ, x j ≠ r • x i) →
    (∀ a j b k, (a, j) ≠ (b, k) → ∀ r : ℝ, y b k ≠ r • y a j) → (∀ i a j, ∀ r : ℝ, y a j ≠ r • x i) →
    (∀ b ∈ tenBases, ⟪x b.1, x b.2.1⟫_ℝ = 0 ∧ ⟪x b.1, x b.2.2⟫_ℝ = 0 ∧ ⟪x b.2.1, x b.2.2⟫_ℝ = 0) →
    (∀ a j k, j ≠ k → ⟪y a j, y a k⟫_ℝ = 0) →
    ∃ (s : Finset (Fin 17)) (c : Fin 4 → Fin 3), (∀ b ∈ tenBases, b.1 ∈ s ∨ b.2.1 ∈ s ∨ b.2.2 ∈ s) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪x i, x j⟫_ℝ ≠ 0) ∧ (∀ i ∈ s, ∀ a, ⟪x i, y a (c a)⟫_ℝ ≠ 0) ∧ ∀ a b, a ≠ b → ⟪y a (c a), y b (c b)⟫_ℝ ≠ 0

end FourLoose
