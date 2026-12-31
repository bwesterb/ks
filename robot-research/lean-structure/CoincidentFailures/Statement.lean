import ThreePoles.Statement

/-!
# Several good poles that miss the same base: definitions and statements (math-model 085d)

Definitions and statements (as `Prop`s) only.  Theorems: `Cost.lean` (section 2), `Main.lean`, `Examples.lean` (section 1, the two systems with 33 and 44 rays); axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `GraphUncolourable G T`; `cap x p`: the rays less than 45 degrees from the line of `p`; `failing T D`: the bases
of the list `T` without a member in `D`; `BowTies.IsRays x`: nonzero vectors on different lines.
`T` is a list of orthogonal triples; it need not contain all of them, but all right angles count.  The poles need not be rays, and need not be unit vectors.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake Finset

namespace CoincidentFailures

variable {V : Type}

/-- **An uncolourable list of real orthogonal triples.** -/
structure Setting (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  bases : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  uncolourable : GraphUncolourable (orthGraph x) T

/-- The pole `p` hits every base of the list except `F`. -/
def Misses (x : V → E) (T : Finset (Finset V)) (p : E) (F : Finset V) : Prop := failing T (cap x p) = {F}

/-- The listed bases disjoint from `F`. -/
noncomputable def away (T : Finset (Finset V)) (F : Finset V) : Finset (Finset V) := {t ∈ T | Disjoint t F}

/-- The **sides** at the ray `a` of `F`: they contain a ray in the coordinate plane orthogonal to `a`. -/
noncomputable def sidesAt (x : V → E) (T : Finset (Finset V)) (F : Finset V) (a : V) : Finset (Finset V) := {t ∈ away T F | ∃ y ∈ t, ⟪x a, x y⟫_ℝ = 0}

/-- All sides. -/
noncomputable def sides (x : V → E) (T : Finset (Finset V)) (F : Finset V) : Finset (Finset V) := {t ∈ away T F | ∃ a ∈ F, ∃ y ∈ t, ⟪x a, x y⟫_ℝ = 0}

/-- The **side normals** at `a`: the rays orthogonal to `a` in bases disjoint from `F`. -/
noncomputable def normals (x : V → E) (T : Finset (Finset V)) (F : Finset V) (a : V) : Finset V := {y ∈ (away T F).biUnion id | ⟪x a, x y⟫_ℝ = 0}

/-- The product of the two other coordinates of `y` in the frame `a, b, c`: its sign is the sign of the normal `y` at `a`. -/
noncomputable def signAt (x : V → E) (b c y : V) : ℝ := ⟪x b, x y⟫_ℝ * ⟪x c, x y⟫_ℝ

/-- **A side has one normal, at one axis**: so the sides are counted by the axes. -/
def OneNormal : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (F : Finset V), Setting x T → F ∈ T → (∀ t ∈ away T F, ∀ a ∈ F, ∀ b ∈ F, ∀ y ∈ t, ∀ z ∈ t, ⟪x a, x y⟫_ℝ = 0 → ⟪x b, x z⟫_ℝ = 0 → a = b ∧ y = z) ∧
  (sides x T F).card = ∑ a ∈ F, (sidesAt x T F a).card

/-- **085d, section 2, two poles**: two orthogonal poles that miss only `F`: at least six sides, two normals at each axis, at least seven bases disjoint from `F`, and at least eight if only six are sides. -/
def TwoPoles : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (F : Finset V) (p q : E), Setting x T → p ≠ 0 → q ≠ 0 → ⟪p, q⟫_ℝ = 0 → Misses x T p F → Misses x T q F →
  (∀ a ∈ F, 2 ≤ (normals x T F a).card ∧ 2 ≤ (sidesAt x T F a).card) ∧ 6 ≤ (sides x T F).card ∧ 7 ≤ (away T F).card ∧ ((sides x T F).card = 6 → 8 ≤ (away T F).card)

/-- **085d, section 2, three poles**: three orthogonal poles that miss only `F`: the rays of `F` are in no other base; at each axis at least three normals, of both signs, and three sides; so at least nine sides. -/
def ThreeSame : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (F : Finset V) (p : Fin 3 → E), Setting x T → (∀ i, p i ≠ 0) → (∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) → (∀ i, Misses x T (p i) F) →
  (∀ a ∈ F, ∀ t ∈ T, a ∈ t → t = F) ∧ (∀ a ∈ F, 3 ≤ (normals x T F a).card ∧ 3 ≤ (sidesAt x T F a).card) ∧
  (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, a ≠ b → a ≠ c → b ≠ c → (∃ y ∈ normals x T F a, 0 < signAt x b c y) ∧ ∃ y ∈ normals x T F a, signAt x b c y < 0) ∧ 9 ≤ (sides x T F).card

/-- **085d, twelve bases with three equal failures**: the four possible side counts. -/
def TwelveProfile : Prop := ∀ (V : Type) (x : V → E) (T : Finset (Finset V)) (F : Finset V) (p : Fin 3 → E), Setting x T → (∀ i, p i ≠ 0) → (∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) → (∀ i, Misses x T (p i) F) →
  T.card = 12 → F.val.map (fun a => (sidesAt x T F a).card) ∈ ({{3, 3, 3}, {3, 3, 4}, {3, 3, 5}, {3, 4, 4}} : Finset (Multiset ℕ))

end CoincidentFailures
