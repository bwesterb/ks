import Smallest.Reduction
import TwoStarsOut.Statement

/-!
# Every ray leaves five untouched bases on at most 30 rays: definitions and statements

Source: math-model 024b, 024c, 024d (`single-centre/`), by another model.  Only definitions and statements here.

`x : V → E` with `TriangleRules.IsKS x`: different rays of ℝ³ (nonzero vectors on different lines) without a
colouring.  A base is a triangle of `TriangleRules.orthGraph x`, i.e. *every* triple of pairwise orthogonal
rays counts.  Nothing is assumed about criticality, rays in no base, or the number of bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FiveUntouched

/-- All bases of the set of rays `x`. -/
noncomputable def bases {V : Type} [Fintype V] (x : V → E) : Finset (Finset V) :=
  (orthGraph x).cliqueFinset 3

/-- The bases **untouched** by the ray `v`: none of their rays is orthogonal to `v`.  (Then `v` is not in the
base either: a base through `v` contains two rays orthogonal to `v`.) -/
noncomputable def untouched {V : Type} [Fintype V] (x : V → E) (v : V) : Finset (Finset V) :=
  {t ∈ bases x | ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0}

/-- The unit vector on the ray `v`. -/
noncomputable def hat {V : Type} (x : V → E) (v : V) : E := ‖x v‖⁻¹ • x v

/-- **The four untouched bases form a single orbit** (math-model 024d, first section), any number of rays, any
number of bases through `v`.  If exactly four bases are untouched by `v`, they are
`{w q 0, w q 1, w q 2}` for `q = 0, 1, 2, 3`, where `w (q+1) i` is on the line of `w q i` turned by a
quarter-turn about `v`; and there are three bases `{v, h i, h' i}`, different for different `i`, such that
`w q i` is orthogonal to `h i` for even `q` and to `h' i` for odd `q`. -/
def SingleOrbit : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ∀ v, (untouched x v).card = 4 →
    ∃ (w : Fin 4 → Fin 3 → V) (h h' : Fin 3 → V),
      (∀ t, t ∈ untouched x v ↔ ∃ q, t = {w q 0, w q 1, w q 2}) ∧
      (∀ q i, TwoStarsOut.Par (x (w (q + 1) i)) (TwoStarsOut.turn (hat x v) (x (w q i)))) ∧
      (∀ i, {v, h i, h' i} ∈ bases x) ∧
      (∀ i j, i ≠ j → h i ≠ h j ∧ h i ≠ h' j ∧ h' i ≠ h' j) ∧
      ∀ i, ⟪x (w 0 i), x (h i)⟫_ℝ = 0 ∧ ⟪x (w 1 i), x (h' i)⟫_ℝ = 0 ∧
        ⟪x (w 2 i), x (h i)⟫_ℝ = 0 ∧ ⟪x (w 3 i), x (h' i)⟫_ℝ = 0

/-- **math-model 024d**: on at most 30 rays every ray leaves at least five bases untouched. -/
def FiveUntouched30 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v, 5 ≤ (untouched x v).card

/-- **math-model 024c**, the part for `v`: on at most 30 rays a ray in at most three bases leaves at least five bases
untouched. -/
def FiveUntouchedThree : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v, ({t ∈ bases x | v ∈ t}).card ≤ 3 →
    5 ≤ (untouched x v).card

/-- **math-model 024b**: if `v` lies in exactly three bases and exactly four bases are untouched by `v`, then at
least two of the three bases have all their rays shared (in at least two bases).  Any number of rays. -/
def TwoShared : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ∀ v, ({t ∈ bases x | v ∈ t}).card = 3 → (untouched x v).card = 4 →
    2 ≤ ({t ∈ bases x | v ∈ t ∧ ∀ u ∈ t, 2 ≤ ({s ∈ bases x | u ∈ s}).card}).card

end FiveUntouched
