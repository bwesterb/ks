import OneCopy.Statement
import RigidFifteen.Statement
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Two disjoint failures of proper three-colouring need thirty rays: definitions and statements (math-model 049zzj, with 049zzh and 049zzi)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From `OneCopy`: `Ray`: the lines through 0 in space, `rep` a vector on each; a family is a `Finset Ray`; `Num`: the numbers `a + b √2`, `Vec`: vectors of them; `rays g L`: the lines with the coordinates `L` in the
frame of the orthogonal map `g`; `YV`: the thirteen Yu-Oh rays, `copy U = rays U YV`; `bodyV`: its four body diagonals; `loose U V W`: the body diagonals of both copies in no base of `W`; `Common U V r`: `r` is a
common normal, outside the copies, of two different bodies that are loose in the union; `First`, `Second`: the two descriptions of 049zze, section 1; `Colourable X`: a KS colouring exists.
From `BalancedCuts`: `Orth`, `Base rep p q r` (pairwise at right angles), `Covered rep X p` (`p` is in a base of rays of `X`), `AllCovered rep X`.
From `RigidFifteen`: `orthGraph` (all right angles), `part rep A` (the rays of `A` as a family), `Critical` (no proper three-colouring, but one after leaving out any vertex), `IsCopy`, `fifteen t`, `Enumeration`.
-/

open scoped Classical
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

/-- The graph of all right angles between the rays of `A`. -/
noncomputable abbrev graph (A : Finset Ray) : SimpleGraph A := orthGraph (RigidFifteen.part rep A)

/-- **A failure** ("obstruction"): no proper three-colouring. -/
def Failure (A : Finset Ray) : Prop := ¬(graph A).Colorable 3

/-- **A minimal failure**: every ray is needed. -/
def Minimal (A : Finset Ray) : Prop := RigidFifteen.Critical (graph A)

/-- Two disjoint failures inside `X`. -/
def TwoFailures (X : Finset Ray) : Prop := ∃ A ⊆ X, ∃ B ⊆ X, Disjoint A B ∧ Failure A ∧ Failure B

/-- The number of rays of `X` at a right angle to `p`. -/
noncomputable def degree (X : Finset Ray) (p : Ray) : ℕ := (X.filter fun q => Orth rep p q).card

/-- The rays of degree two. -/
noncomputable def degTwo (X : Finset Ray) : Finset Ray := X.filter fun p => degree X p = 2

/-! ### The ninety families -/

/-- `t = √2` or `-√2`. -/
def root (s : Bool) : OneCopy.Num := if s then ⟨0, 1⟩ else ⟨0, -1⟩

/-- `v = (t, 1, 2t - 3)`. -/
def axis (s : Bool) : Vec := (root s, ⟨1, 0⟩, if s then ⟨-3, 2⟩ else ⟨-3, -2⟩)

/-- `R` times `vᵀv`, for `R = 2 v vᵀ/(vᵀv) - I`. -/
def turned (s : Bool) (w : Vec) : Vec :=
  let d := (dot w (axis s)).add (dot w (axis s))
  let l := dot (axis s) (axis s)
  ((d.mul (axis s).1).sub (l.mul w.1), (d.mul (axis s).2.1).sub (l.mul w.2.1), (d.mul (axis s).2.2).sub (l.mul w.2.2))

/-- The coordinates of the copy `R Y`. -/
def YT (s : Bool) : List Vec := YV.map (turned s)

/-- The four bodies `(1,1,1)`, `(1,-1,1)`, `R(1,1,1)`, `R(1,-1,1)`. -/
def body (s : Bool) : Fin 4 → Vec := ![whole (1, 1, 1), whole (1, -1, 1), turned s (whole (1, 1, 1)), turned s (whole (1, -1, 1))]

/-- The new ray at the body `i`, where the coordinate `j` in the axes of its copy is multiplied by `-2`. -/
def cand (s : Bool) : Fin 4 → Fin 3 → Vec :=
  ![![whole (-2, 1, 1), whole (1, -2, 1), whole (1, 1, -2)], ![whole (-2, -1, 1), whole (1, 2, 1), whole (1, -1, -2)],
    ![turned s (whole (-2, 1, 1)), turned s (whole (1, -2, 1)), turned s (whole (1, 1, -2))], ![turned s (whole (-2, -1, 1)), turned s (whole (1, 2, 1)), turned s (whole (1, -1, -2))]]

/-- **The family of the sign `s` and the choice `c`.** -/
def family (s : Bool) (c : Fin 4 → Fin 3) : List Vec := YV ++ YT s ++ [cand s 0 (c 0), cand s 1 (c 1), cand s 2 (c 2), cand s 3 (c 3)]

/-- The half turn `R` about the line of `v`. -/
noncomputable def halfTurn (s : Bool) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ vec (axis s)).reflection

/-- **049zzj, section 1** (no hypothesis): each choice gives thirty rays, all in bases, with two disjoint copies of Yu-Oh; four rays have degree two, all others more. -/
def Families : Prop := ∀ (g : E ≃ₗᵢ[ℝ] E) (s : Bool) (c : Fin 4 → Fin 3), let X := rays g (family s c)
  X.card = 30 ∧ AllCovered rep X ∧ copy g ⊆ X ∧ copy ((halfTurn s).trans g) ⊆ X ∧ Disjoint (copy g) (copy ((halfTurn s).trans g)) ∧ (degTwo X).card = 4 ∧ ∀ p ∈ X, p ∈ degTwo X ∨ 3 ≤ degree X p

/-- Two choices give the same family up to an orthogonal map. -/
def Alike (a b : Bool × (Fin 4 → Fin 3)) : Prop := ∃ g : E ≃ₗᵢ[ℝ] E, rays g (family a.1 a.2) = rays (.refl ℝ E) (family b.1 b.2)

/-- **049zzj, section 3** (no hypothesis): the choices `a`, `b` are alike only if they are equal or differ by the exchange of the copies; so there are ninety families. -/
def Ninety : Prop := (∀ a b, Alike a b ↔ a.1 = b.1 ∧ (b.2 = a.2 ∨ b.2 = ![a.2 2, a.2 3, a.2 0, a.2 1])) ∧ ∃ h : Equivalence Alike, Nat.card (Quotient ⟨Alike, h⟩) = 90

/-! ### Computer results, only ever hypotheses -/

/-- **The table of 049zze, section 3, for disjoint copies** (`two_yu_oh.py`, as read by `critical_thirty.py`): with one of the two descriptions, and common normals `J`, there is room for a further ray
(`|W| + |F'| ≤ 30`) only without `J` and in the position `Y`, `R Y` for one of the two signs. -/
def Room : Prop := ∀ U V : E ≃ₗᵢ[ℝ] E, Disjoint (copy U) (copy V) → First U V ∨ Second U V → ∀ J : Finset Ray, (∀ r ∈ J, Common U V r) → ∀ W, W = copy U ∪ copy V ∪ J → W.card + (loose U V W).card ≤ 30 →
  J = ∅ ∧ ∃ g s, copy U = rays g YV ∧ copy V = rays g (YT s) ∨ copy V = rays g YV ∧ copy U = rays g (YT s)

/-- **The rows `s = 0` of the table in 049zzj, section 4** (`critical_thirty.py`): no room (`|W| + |F'| = 31`), and each further ray is a common normal of a loose body and a ray of `W`: if all 31 rays are in
bases, at least three have degree two. -/
def Tight : Prop := ∀ U V : E ≃ₗᵢ[ℝ] E, Disjoint (copy U) (copy V) → First U V ∨ Second U V → ∀ J : Finset Ray, (∀ r ∈ J, Common U V r) → ∀ W, W = copy U ∪ copy V ∪ J → W.card + (loose U V W).card = 31 →
  ∀ X, W ⊆ X → X.card = 31 → AllCovered rep X → (∀ r ∈ X, r ∈ W ∨ ∃ p ∈ loose U V W, ∃ w ∈ W, Base rep r p w) → 3 ≤ (degTwo X).card

/-- **049zzh, section 3, and 049zzi, section 3** (classification and coincidences): next to a disjoint minimal failure with 16 or 17 rays at least two bodies of a Yu-Oh copy are in no base of the union. -/
def TwoLoose : Prop := ∀ (U : E ≃ₗᵢ[ℝ] E) (D : Finset Ray), Minimal D → D.card = 16 ∨ D.card = 17 → Disjoint (copy U) D → 2 ≤ ((rays U bodyV).filter fun p => ¬Covered rep (copy U ∪ D) p).card

/-- **The 81 further tests of 049zzh, section 3**: with 16 rays and exactly two such bodies `p`, `q`, a common normal of `p` and a ray of the union and one of `q` and a ray of the union do not complete the union. -/
def SixteenTests : Prop := ∀ (U : E ≃ₗᵢ[ℝ] E) (D : Finset Ray), Minimal D → D.card = 16 → Disjoint (copy U) D → ∀ p q, p ≠ q → ((rays U bodyV).filter fun p => ¬Covered rep (copy U ∪ D) p) = {p, q} →
  ∀ r r', (∃ w ∈ copy U ∪ D, Base rep r p w) → (∃ w ∈ copy U ∪ D, Base rep r' q w) → ¬AllCovered rep (copy U ∪ D ∪ {r, r'})

/-- **049zzh, section 2**: the rigid fifteen and a disjoint minimal failure with 16 rays do not cover each other. -/
def FifteenSixteen : Prop := ∀ t, RigidFifteen.IsRoot t → ∀ B D : Finset Ray, RigidFifteen.IsCopy (RigidFifteen.part rep B) (RigidFifteen.fifteen t) → Minimal D → D.card = 16 → Disjoint B D → ¬AllCovered rep (B ∪ D)

/-! ### The statements -/

/-- **049zzj, the theorem**: a covered family with two disjoint failures has at least thirty rays; with thirty it is one of the families of section 1. -/
def Least : Prop := ∀ X : Finset Ray, AllCovered rep X → TwoFailures X → 30 ≤ X.card ∧ (X.card = 30 → ∃ g s c, X = rays g (family s c))

/-- **049zzj, the conclusion at 31**: two disjoint copies of Yu-Oh leave at least three rays of degree two. -/
def ThirtyOne : Prop := ∀ X : Finset Ray, AllCovered rep X → X.card = 31 → ∀ U V, copy U ⊆ X → copy V ⊆ X → Disjoint (copy U) (copy V) → 3 ≤ (degTwo X).card

/-- **Ray-critical**: no KS colouring, but one after leaving out any ray. -/
def RayCritical (X : Finset Ray) : Prop := ¬Colourable X ∧ ∀ v ∈ X, Colourable (X.erase v)

/-- **Consequence**: a ray-critical KS system with at most 31 rays has no two disjoint copies of Yu-Oh. -/
def NoTwoCopies : Prop := ∀ X : Finset Ray, RayCritical X → X.card ≤ 31 → ∀ U V, copy U ⊆ X → copy V ⊆ X → ¬Disjoint (copy U) (copy V)

/-- One of two disjoint minimal failures is a copy of Yu-Oh and the other has eighteen rays. -/
def YuOhEighteen (A B : Finset Ray) : Prop := (∃ U, A = copy U) ∧ B.card = 18 ∨ (∃ U, B = copy U) ∧ A.card = 18

/-- **What remains** (049zzi) for a class `P` of families with at most 31 rays: two disjoint minimal failures are Yu-Oh and eighteen rays. -/
def Remains (P : Finset Ray → Prop) : Prop := ∀ X, P X → X.card ≤ 31 → ∀ A ⊆ X, ∀ B ⊆ X, Disjoint A B → Minimal A → Minimal B → YuOhEighteen A B

end SmallestTwoFailures
