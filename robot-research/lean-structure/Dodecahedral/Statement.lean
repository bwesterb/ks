import EvenBases.Dodecahedron

/-!
# The dodecahedral arrangement: definitions and statements (math-model 057zzal)

Definitions and statements (as `Prop`s) only.  Theorems: `Model.lean` (the placement), `Colours.lean` (colourings), `Rank.lean` (dependences of the rows), `Pentagon.lean`, `Linear.lean`, `Unique.lean`
(uniqueness); controls: `Examples.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `RealRays x`: nonzero vectors on
different lines; from `EvenBases.Dodecahedron`: `ray` (the coordinates of `a × b + s (b - a)` for the 30 edges, as integer combinations of `1, p, s, ps`), `ev p s` (their values), `face` (the 20 bases,
three edges for each face of the icosahedron), `twenty` (the bases as sets).
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)
open EvenBases.Dodecahedron (ray face twenty ev)

namespace Dodecahedral

/-- `p = (1 - √5)/2`. -/
noncomputable def P : ℝ := (1 - √5) / 2

/-- **The placement** of 057zzal, section 1, for a root `s` of `s² = -p`. -/
noncomputable def place (s : ℝ) (v : Fin 30) : E := !₂[ev P s (ray v 0), ev P s (ray v 1), ev P s (ray v 2)]

/-- The positive root. -/
noncomputable def root : ℝ := √(-P)

/-- **A real placement of the arrangement**: 30 different rays with the 20 bases.  Further right angles are allowed. -/
def Placement (x : Fin 30 → E) : Prop := RealRays x ∧ ∀ k i j, i ≠ j → ⟪x (face k i), x (face k j)⟫_ℝ = 0

/-- **The antipodal relabelling**: the edge `ab` goes to the edge `(-a)(-b)`. -/
def antipode : Fin 30 → Fin 30 := ![5, 15, 14, 17, 16, 0, 11, 10, 13, 12, 7, 6, 9, 8, 2, 1, 4, 3, 21, 27, 26, 18, 25, 24, 23, 22, 20, 19, 29, 28]

section
variable {V : Type} [Fintype V] [DecidableEq V]
/-- The zero-one colourings of a list of bases: the sets with exactly one ray in each base. -/
def zeroOne (T : Finset (Finset V)) : Finset (Finset V) := Finset.univ.filter fun S => ∀ t ∈ T, (S ∩ t).card = 1
/-- The proper three-colourings with named colours. -/
def threeColours (T : Finset (Finset V)) : Finset (V → Fin 3) := Finset.univ.filter fun c => ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → c v ≠ c w
end

/-- The incidence row of a triple over `K`. -/
def row (K : Type) [Field K] (t : Finset (Fin 30)) : Fin 30 → K := fun v => if v ∈ t then 1 else 0

/-- **Section 1**: both roots give a placement with exactly 60 right angles and exactly the 20 bases, every ray in two. -/
def TheArrangement : Prop := ∀ s : ℝ, s ^ 2 = -P → Placement (place s) ∧ (orthGraph (place s)).edgeSet.ncard = 60 ∧ (∀ t, (orthGraph (place s)).IsNClique 3 t ↔ t ∈ twenty) ∧ twenty.card = 20 ∧
  ∀ v, (twenty.filter fun t => v ∈ t).card = 2

/-- **Sections 2 to 4, uniqueness**: every placement is the one of section 1 after a rotation, with the labels of the text or with the antipodal labels. -/
def Unique : Prop := ∀ x, Placement x → ∃ σ, (σ = id ∨ σ = antipode) ∧ ∃ g : E ≃ₗᵢ[ℝ] E, LinearMap.det (g.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧ ∀ v, ∃ r : ℝ, r ≠ 0 ∧ x v = r • g (place root (σ v))

/-- **Section 4, two classes**: the antipodal relabelling keeps the list of bases, and it gives a placement that is not congruent to the first with these labels. -/
def TwoClasses : Prop := (twenty.image (Finset.image antipode) = twenty) ∧ Placement (place root ∘ antipode) ∧ ¬ ∃ g : E ≃ₗᵢ[ℝ] E, ∀ v, ∃ r : ℝ, r ≠ 0 ∧ place root (antipode v) = r • g (place root v)

/-- **The rank**: 19 in characteristic two, 20 over every other field. -/
def Ranks : Prop := ∀ (K : Type) [Field K], ((2 : K) = 0 → Module.finrank K (Submodule.span K (Set.range fun k => row K (Finset.univ.image (face k)))) = 19) ∧
  ((2 : K) ≠ 0 → Module.finrank K (Submodule.span K (Set.range fun k => row K (Finset.univ.image (face k)))) = 20)

/-- **Section 5**: 36 zero-one colourings, 60 three-colourings, and 30 of the 36 are a colour class. -/
def Counts : Prop := (zeroOne twenty).card = 36 ∧ (threeColours twenty).card = 60 ∧ ((zeroOne twenty).filter fun S => ∃ c ∈ threeColours twenty, ∀ v, v ∈ S ↔ c v = 0).card = 30

end Dodecahedral
