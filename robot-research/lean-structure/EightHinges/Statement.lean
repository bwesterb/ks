import Hinges.Statement
import ForcedOne24.Statement

/-!
# At least eight rays with a changing angle in their neighbourhood: definitions and statements (math-model 079b)

Definitions and statements only; the count of section 2 has its definitions in `Count.lean`, main theorems are in `Main.lean`.

From earlier libraries.  `E`: Euclidean 3-space.  `OneCut.RayCritical y`: the vectors `y v` are a Kochen-Specker system (no colouring; all right angles
and all bases count), and without any one ray there is a colouring.  `BowTies.Orth y v w`: a right angle.
`Hinges.Hinge x D v` (M392, 079 section 6): `D (x a · x b) ≠ 0` for two neighbours `a`, `b` of `v`.
Named inputs: `ThreeLoose.ZeroNeeds 20` (a ray that is 0 in every colouring needs 20 rays, 051e) and `ForcedOne.OneNeeds 24` (a ray that is 1 in every
colouring needs 24 rays, 057zzg).
-/

open Matrix
open scoped InnerProductSpace
open TriangleRules BowTies

namespace EightHinges

/-- **Unit coordinates in a field `L ⊆ ℝ` and a derivation of `L` that changes the Gram matrix** (079, section 6): `x v` are the coordinates of the unit
vector `y v`, they lie in `L`, and `D : L → L` is not zero on some inner product. -/
structure Position {V : Type} (y : V → E) (L : Subfield ℝ) (x : V → Fin 3 → L) (D : Derivation ℤ L L) : Prop where
  coord : ∀ v i, ((x v i : L) : ℝ) = y v i
  unit : ∀ v, ‖y v‖ = 1
  moves : ∃ u w, D (x u ⬝ᵥ x w) ≠ 0

/-- **The theorem for one derivation**: through 31 rays at least eight hinges. -/
def EightForDerivations : Prop :=
  ThreeLoose.ZeroNeeds 20 → ForcedOne.OneNeeds 24 → ∀ (V : Type) [Fintype V] (y : V → E), OneCut.RayCritical y → Fintype.card V ≤ 31 →
    ∀ (L : Subfield ℝ) (x : V → Fin 3 → L) (D : Derivation ℤ L L), Position y L x D → 8 ≤ {v | Hinges.Hinge x D v}.ncard

/-- **A hinge over the field `k`** (079, introduction; 079b, theorem): two neighbours `u`, `w` of `v` have a squared cosine that is transcendental
over `k` (for unit vectors `y`). -/
def FieldHinge {V : Type} (k : Subfield ℝ) (y : V → E) (v : V) : Prop :=
  ∃ u w, Orth y v u ∧ Orth y v w ∧ Transcendental k (⟪y u, y w⟫_ℝ ^ 2)

/-- **The theorem of 079b**: if one squared cosine is transcendental over `k`, then at least eight rays are hinges over `k`. -/
def EightForFields : Prop :=
  ThreeLoose.ZeroNeeds 20 → ForcedOne.OneNeeds 24 → ∀ (V : Type) [Fintype V] (y : V → E), OneCut.RayCritical y → Fintype.card V ≤ 31 →
    (∀ v, ‖y v‖ = 1) → ∀ k : Subfield ℝ, (∃ u w, Transcendental k (⟪y u, y w⟫_ℝ ^ 2)) → 8 ≤ {v | FieldHinge k y v}.ncard

end EightHinges
