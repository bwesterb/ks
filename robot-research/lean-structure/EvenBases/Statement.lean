import SevenAndThree.Statement

/-!
# Even families of bases: definitions and statements (math-model 057zzam, 057zzan, 057zzap)

Definitions and statements (as `Prop`s) only.  Theorems: `Rotation.lean` (the example), `Star.lean` and `High.lean` (counting), `Rigid.lean` (no further right angle in any placement), `Once.lean` (the corollaries);
controls: `Examples.lean`, `Dodecahedron.lean`; axioms: `Ax.lean`.  From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `IsKS x`: nonzero vectors on different lines
without a colouring; `RealRays x`: nonzero vectors on different lines.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace EvenBases

section
variable {V : Type} [DecidableEq V]

/-- The number of members of `T` that contain `v`. -/
def mult (T : Finset (Finset V)) (v : V) : ℕ := (T.filter fun t => v ∈ t).card

/-- The rays used by `T`. -/
def used (T : Finset (Finset V)) : Finset V := T.biUnion id

/-- **An even family**: some different bases, at least one, and every ray is in an even number of them.  There may be further rays, right angles and bases. -/
structure EvenFamily (x : V → E) (T : Finset (Finset V)) : Prop where
  nonempty : T.Nonempty
  base : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  even : ∀ v, Even (mult T v)

/-- The number of rays in exactly four members. -/
def numFour (T : Finset (Finset V)) : ℕ := ((used T).filter fun v => mult T v = 4).card

end

/-! ### The pattern -/

/-- Names of the 27 rays: `(i, 0)`, `(i, 1)`, `(i, 2)` are `A_i`, `B_i`, `C_i`. -/
abbrev Label := Fin 9 × Fin 3

/-- `U_i = (A_i, B_i, C_i)`. -/
def U (i : Fin 9) : Finset Label := {(i, 0), (i, 1), (i, 2)}
/-- `V_i = (A_i, B_{i+2}, C_{i+6})`. -/
def W (i : Fin 9) : Finset Label := {(i, 0), (i + 2, 1), (i + 6, 2)}

/-- The 18 triples. -/
def eighteen : Finset (Finset Label) := Finset.univ.image U ∪ Finset.univ.image W

/-- Two different labels in a common triple. -/
def Joined (p q : Label) : Prop := p ≠ q ∧ ∃ i, (p ∈ U i ∧ q ∈ U i) ∨ (p ∈ W i ∧ q ∈ W i)

instance : DecidableRel Joined := fun p q => inferInstanceAs (Decidable (p ≠ q ∧ ∃ i, (p ∈ U i ∧ q ∈ U i) ∨ (p ∈ W i ∧ q ∈ W i)))

/-- The family `T` is a copy of the 18 triples. -/
def IsPattern {V : Type} [DecidableEq V] (T : Finset (Finset V)) : Prop := ∃ f : Label → V, Function.Injective f ∧ T = eighteen.image (Finset.image f)

/-! ### The computer results that are hypotheses -/

/-- **The search of 057zzam** (sections 2 to 4: cubic graphs, signs, order, two last candidates): an even family on at most 29 rays with every ray in exactly two of its bases is the pattern.  That every
ray is in exactly two is not part of the hypothesis: it is proved. -/
def OnePattern : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → (used T).card ≤ 29 → (∀ v ∈ used T, mult T v = 2) → IsPattern T

/-- **The search of 057zzap** (sections 2 and 3), for the two rows that the count leaves. -/
def NoFourfold : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → (∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4) → T.card = 22 →
  ¬((used T).card = 31 ∧ numFour T = 2 ∨ (used T).card = 30 ∧ numFour T = 3)

/-! ### The statements -/

/-- **057zzan, section 1**: 27 real rays whose right angles are exactly those of the 18 triples. -/
def RotationExample : Prop := ∃ x : Label → E, RealRays x ∧ ∀ p q, (orthGraph x).Adj p q ↔ Joined p q

/-- **057zzam, section 1**: through 29 rays every ray of an even family is in exactly two of its bases. -/
def TwiceThrough29 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → (used T).card ≤ 29 → ∀ v ∈ used T, mult T v = 2

/-- **057zzap, section 1**: through 31 rays the multiplicities are two and four, and four occurs only for 22 bases on 31 rays (twice) or 30 rays (three times). -/
def RowsThrough31 : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → EvenFamily x T → (used T).card ≤ 31 → (∀ v ∈ used T, mult T v = 2 ∨ mult T v = 4) ∧
  (numFour T = 0 ∨ T.card = 22 ∧ ((used T).card = 31 ∧ numFour T = 2 ∨ (used T).card = 30 ∧ numFour T = 3))

/-- **057zzan, section 3**: in every placement of the pattern there is no further right angle between its rays. -/
def NoFurther : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (f : Label → V), RealRays x → Function.Injective f → (∀ p q, Joined p q → ⟪x (f p), x (f q)⟫_ℝ = 0) → ∀ p q, (orthGraph x).Adj (f p) (f q) ↔ Joined p q

/-- The row of a base over the field with two elements. -/
def row {V : Type} [DecidableEq V] (t : Finset V) : V → ZMod 2 := fun v => if v ∈ t then 1 else 0

/-- The **relations** between the rows of the bases in `T`: the coefficients with sum zero. -/
def relations {V : Type} [DecidableEq V] (T : Finset (Finset V)) : Submodule (ZMod 2) (T → ZMod 2) := LinearMap.ker (Fintype.linearCombination (ZMod 2) fun t : T => row t.1)

/-- **057zzam, corollary**: among at most 29 rays the rank deficiency of the bases over two elements is at most one, and the bases of rays without a colouring are independent. -/
def Corollary29 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 29 → RealRays x → ∀ T : Finset (Finset V), (∀ t ∈ T, (orthGraph x).IsNClique 3 t) →
  Module.finrank (ZMod 2) (relations T) ≤ 1 ∧ (IsKS x → LinearIndependent (ZMod 2) fun t : T => row t.1)

/-- **057zzap**: among at most 31 rays an even family uses each of its rays exactly twice, has 18 bases on 27 rays or 20 on 30, and there is at most one even family; so the deficiency is at most one. -/
def Through31 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (x : V → E), Fintype.card V ≤ 31 → RealRays x →
  (∀ T, EvenFamily x T → (∀ v ∈ used T, mult T v = 2) ∧ (T.card = 18 ∧ (used T).card = 27 ∨ T.card = 20 ∧ (used T).card = 30)) ∧ (∀ T T', EvenFamily x T → EvenFamily x T' → T = T') ∧
  ∀ T : Finset (Finset V), (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → Module.finrank (ZMod 2) (relations T) ≤ 1

end EvenBases
