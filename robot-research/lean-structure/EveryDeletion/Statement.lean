import AnyDeletion.Signs
import FourAngles.Conic

/-!
# The ones of any deletion determine the field up to one square root: definitions (math-model 064l)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x` (nonzero vectors on different lines without a colouring), `orthGraph x` (joined: two different rays at a right angle), from
`lean-rules`; `OneCut.RayCritical x` (`IsKS x`, and a colouring as soon as any one ray is deleted); `OneFailure.Base G a b c` (three pairwise joined points);
`OneFailure.blockers G S w` (the neighbours of `w` in `S`); `SignField.DeletionColouring G S v` (**`S` is the set of ones of a colouring after deleting `v`**: independent, without `v`,
with a ray in every base that does not contain `v`); `SevenPairs.reached x Y` (**what `Y` generates**: again and again add each ray at a right angle to two different rays that are there);
`LinearRelations.MeetsBases x Y` (`Y` has a ray in every base); the fields `L = LinearRelations.partField x S` (squared cosines inside `S`), `E = SignField.signField L x S` (and all signed
products of three rays of `S`), `F = CosineField.cosField x` (all squared cosines), `LinearRelations.rootsField L {D} = L(√D)`; `SignField.OneRoot L F` (`F = L(s)` with `s² ∈ L`);
`RealEmbeddings.SameGraph x x'` (nonzero vectors on different lines with exactly the right angles of `x`); `FourAngles.con C D p = (C·p)(D·p) − (C·D)(p·p)` and its bilinear form
`FourAngles.pol C D`; for a basis `β` of the space `GramIn L β` (its inner products are in `L`), `KVec L β p` (`p` has coordinates in `L`).
-/

open scoped InnerProductSpace
open TriangleRules

namespace EveryDeletion

variable {V : Type}

/-- **The theorem of 059e, the only hypothesis here** (partly by computer in the text): at most 31 rays, none superfluous; a set that meets every base generates every ray, or leaves out at
least 20. -/
def LeavesTwenty31 : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 → ∀ Y : Set V, LinearRelations.MeetsBases x Y →
    SevenPairs.reached x Y = Set.univ ∨ 20 ≤ (SevenPairs.reached x Y)ᶜ.ncard

/-- The same rays with the same labels: the vectors differ by factors. -/
def SameRays (x y : V → E) : Prop := ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v

/-- **A labelled completion with the actual rays of `S` fixed**: a placement of the same labelled graph (all right angles and no others, different rays) that has every ray of `S` where it is. -/
structure Completion (x : V → E) (S : Set V) (y : V → E) : Prop where
  graph : RealEmbeddings.SameGraph x y
  fixed : ∀ s ∈ S, ∃ r : ℝ, r ≠ 0 ∧ y s = r • x s

/-- **A fully blocked missed base** `v, y, z` of section 2: none of its rays is in `S`, and each has exactly one blocker, `a`, `b`, `d` in this order. -/
structure Blocked (x : V → E) (S : Set V) (v y z a b d : V) : Prop where
  base : OneFailure.Base (orthGraph x) v y z
  out : v ∉ S ∧ y ∉ S ∧ z ∉ S
  first : ∀ s, s ∈ OneFailure.blockers (orthGraph x) S v ↔ s = a
  second : ∀ s, s ∈ OneFailure.blockers (orthGraph x) S y ↔ s = b
  third : ∀ s, s ∈ OneFailure.blockers (orthGraph x) S z ↔ s = d

/-- **`Δ`**, the discriminant `p₁² − 4p₀p₂` of the binary quadratic `(f·C)(f·D) − (C·D)(f·f) = p₀s² + p₁st + p₂t²` for `f = s e + t e'`. -/
noncomputable def Delta (C D e e' : E) : ℝ := (2 * FourAngles.pol C D e e') ^ 2 - 4 * FourAngles.con C D e * FourAngles.con C D e'

/-- **The data for `Δ`**: a basis `β` of the space with inner products in `L`, in which all rays of `S` have multiples with coordinates in `L`; vectors `A, C, D` with coordinates in `L`
along the rays `a, b, d`; and an `L`-basis `e, e'` of the plane at a right angle to `A`. -/
structure Coordinates (L : Subfield ℝ) (x : V → E) (S : Set V) (a b d : V) (β : Module.Basis (Fin 3) ℝ E) (A C D e e' : E) : Prop where
  gram : LinearRelations.GramIn L β
  rays : ∀ s ∈ S, LinearRelations.IsKRay L β (x s)
  vecs : LinearRelations.KVec L β A ∧ LinearRelations.KVec L β C ∧ LinearRelations.KVec L β D ∧ LinearRelations.KVec L β e ∧ LinearRelations.KVec L β e'
  along : (∃ r : ℝ, r ≠ 0 ∧ x a = r • A) ∧ (∃ r : ℝ, r ≠ 0 ∧ x b = r • C) ∧ ∃ r : ℝ, r ≠ 0 ∧ x d = r • D
  plane : ⟪A, e⟫_ℝ = 0 ∧ ⟪A, e'⟫_ℝ = 0
  indep : LinearRelations.Indep e e'

end EveryDeletion
