import SmallestTwoFailures.Statement

/-!
# Two disjoint failures of proper three-colouring through 31 rays: definitions and statements (math-model 049zzk)

Definitions and statements (as `Prop`s) only.  Section 1: `Crossing.lean`; the theorem and its consequences: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From `OneCopy`: `Ray`: the lines through 0 in space, `rep` a vector on each; a family is a `Finset Ray`; `Vec`: coordinates; `pt U v`: the line with the coordinates `v` in the frame of the orthogonal map `U`;
`rays U L`: these lines for a list `L`; `YV`: the thirteen Yu-Oh rays, `copy U = rays U YV`; `bodyV`: the four body diagonals; `CV`: the twelve signed permutations of `(1,1,2)`; `Colourable X`: a KS colouring exists.
From `BalancedCuts`: `Orth`, `Base rep p q r` (pairwise at right angles), `Covered rep X p` (`p` is in a base of rays of `X`), `AllCovered rep X`; `crossingBases rep A B`: the bases (sets of three rays of `A ∪ B`) with a
ray in `A` and a ray in `B`.
From `SmallestTwoFailures`: `graph A` (all right angles in `A`), `Failure A` ("obstruction": no proper three-colouring), `Minimal A` (inclusion-minimal), `TwoFailures X` (two disjoint failures in `X`), `degTwo X`
(the rays of degree two), `RayCritical X`.
-/

open scoped Classical
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy SmallestTwoFailures
open ThreeSquares (cosSq)

namespace DisjointObstructions

/-! ### Section 1 -/

/-- **A terminal of `S`**: a common normal, not in `S`, of a perpendicular pair of `S`. -/
def Terminal (S : Finset Ray) (r : Ray) : Prop := r ∉ S ∧ ∃ p ∈ S, ∃ q ∈ S, Base rep r p q

/-- One coordinate of a body diagonal multiplied by `-2`. -/
def doubled : List (ℤ × ℤ × ℤ) := ([(1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)] : List (ℤ × ℤ × ℤ)).flatMap fun z => [(-2 * z.1, z.2.1, z.2.2), (z.1, -2 * z.2.1, z.2.2), (z.1, z.2.1, -2 * z.2.2)]

/-- **The terminals of Yu-Oh**: they are the twelve lines `C`, each a body diagonal with one coordinate multiplied by `-2`; each is at a right angle to exactly two of the thirteen rays, a body diagonal and one more
ray, at a right angle to each other.  Any outer ray with two neighbours among the thirteen is one of them. -/
def Terminals : Prop := ∀ U : E ≃ₗᵢ[ℝ] E, (∀ r, Terminal (copy U) r ↔ r ∈ rays U CV) ∧ rays U CV = rays U (doubled.map whole) ∧ (rays U CV).card = 12 ∧
  (∀ r ∈ rays U CV, ∃ b ∈ rays U bodyV, ∃ f ∈ copy U, f ∉ rays U bodyV ∧ Orth rep b f ∧ ∀ p ∈ copy U, Orth rep r p ↔ p = b ∨ p = f) ∧
  ∀ r ∉ copy U, ∀ p ∈ copy U, ∀ q ∈ copy U, p ≠ q → Orth rep r p → Orth rep r q → r ∈ rays U CV

/-- **The crossing bases** between a copy and a disjoint family `D`: such a base has one ray of `D`, which is in `C`, or a pair of `D`, whose terminal is in the copy; different ones use disjoint parts of `D`. -/
def Crossings : Prop := ∀ (U : E ≃ₗᵢ[ℝ] E) (D : Finset Ray), Disjoint (copy U) D →
  (∀ t ∈ crossingBases rep (copy U) D, (∃ d ∈ D, t ∩ D = {d} ∧ d ∈ rays U CV) ∨
    ∃ d ∈ D, ∃ d' ∈ D, t ∩ D = {d, d'} ∧ ∃ y ∈ copy U, t = {y, d, d'} ∧ Base rep y d d' ∧ Terminal D y) ∧
  ∀ t ∈ crossingBases rep (copy U) D, ∀ t' ∈ crossingBases rep (copy U) D, t ≠ t' → Disjoint (t ∩ D) (t' ∩ D)

/-- **The menu of the body `b`**: `b` and the three members of `C` at a right angle to `b`. -/
def menu (b : Vec) : List Vec := b :: CV.filter fun w => dot b w = ⟨0, 0⟩

/-- **The table of section 2**, for positions from the menus of two different bodies `b`, `b'`: `36 cos²` is 1, 4, 16 or 25 for two members of `C`, 8 or 32 for a member of `C` and a body, 4 for the two bodies.
(A ray of `D` is at a member of `C`, a terminal of `D` at a body.)  Each menu has four positions, and different menus have different lines. -/
def Table : Prop := ∀ b ∈ bodyV, (menu b).length = 4 ∧ ∀ b' ∈ bodyV, b ≠ b' → ∀ u ∈ menu b, ∀ w ∈ menu b', (∀ U : E ≃ₗᵢ[ℝ] E, pt U u ≠ pt U w) ∧
  (u ∈ CV → w ∈ CV → ∃ n ∈ ([1, 4, 16, 25] : List ℕ), 36 * cosSq (vec u) (vec w) = n) ∧
  (u ∈ CV → w = b' → ∃ n ∈ ([8, 32] : List ℕ), 36 * cosSq (vec u) (vec w) = n) ∧ (u = b → w = b' → 36 * cosSq (vec u) (vec w) = 4)

/-! ### Section 2: what the search looks for -/

/-- **An assignment for `D`** (section 2): `K` is a set of disjoint parts of `D`, single rays and perpendicular pairs without a common normal in `D`; the position `pos s` of a part is the ray, or the common normal of the
pair; `im s` are coordinates for it: a member of `C` for a single ray, one of the thirteen for a pair.
`bodies`: each body has a part with a position from its menu; `used`: each ray of `D` that is in no base of `D` is in one of the parts; `angles`: all squared cosines between positions are those of the coordinates;
`single`: different single rays have different images; `normals`: if two different images have a common normal among the thirteen, no ray of `D` is a common normal of the positions. -/
structure Assigned (D : Finset Ray) (K : Finset (Finset Ray)) (pos : Finset Ray → Ray) (im : Finset Ray → Vec) : Prop where
  source : ∀ s ∈ K, (∃ d ∈ D, s = {d} ∧ pos s = d ∧ im s ∈ CV) ∨ ∃ d ∈ D, ∃ d' ∈ D, s = {d, d'} ∧ Base rep (pos s) d d' ∧ pos s ∉ D ∧ im s ∈ YV
  disjoint : ∀ s ∈ K, ∀ s' ∈ K, s ≠ s' → Disjoint s s'
  bodies : ∀ b ∈ bodyV, ∃ s ∈ K, im s ∈ menu b
  used : ∀ d ∈ D, ¬Covered rep D d → ∃ s ∈ K, d ∈ s
  angles : ∀ s ∈ K, ∀ s' ∈ K, cosSq (rep (pos s)) (rep (pos s')) = cosSq (vec (im s)) (vec (im s'))
  single : ∀ d d', {d} ∈ K → {d'} ∈ K → im {d} = im {d'} → d = d'
  normals : ∀ s ∈ K, ∀ s' ∈ K, im s ≠ im s' → ∀ y ∈ YV, dot y (im s) = ⟨0, 0⟩ → dot y (im s') = ⟨0, 0⟩ → ∀ d ∈ D, ¬(Orth rep d (pos s) ∧ Orth rep d (pos s'))

/-- **From a covered union to an assignment** (section 1, no hypothesis): if a copy and a disjoint family `D` together are covered, `D` has an assignment. -/
def Assignment : Prop := ∀ (U : E ≃ₗᵢ[ℝ] E) (D : Finset Ray), Disjoint (copy U) D → AllCovered rep (copy U ∪ D) → ∃ K pos im, Assigned D K pos im

/-- **The rule for a formal position** `t` of a pair `d`, `d'`: `c(t,u) = 1 - c(d,u) - c(d',u)`. -/
def FormalRule : Prop := ∀ t d d' u : Ray, Base rep t d d' → cosSq (rep t) (rep u) = 1 - cosSq (rep d) (rep u) - cosSq (rep d') (rep u)

/-! ### The computer result, only ever a hypothesis -/

/-- **What `critical_roots`, `critical_seventeen.py`, `critical_alignment.cpp` and `critical_alignment.py` show together** (sections 2 and 3; not proved here): a minimal failure with eighteen rays has no assignment.
Only about eighteen rays; the thirteen rays occur only as fixed coordinates. -/
def SearchEighteen : Prop := ∀ D : Finset Ray, Minimal D → D.card = 18 → ∀ K pos im, ¬Assigned D K pos im

/-- **All computer results used** for covered families.  049zzd: `Enumeration`; 049zzh and 049zzi: `TwoLoose`, `SixteenTests`, `FifteenSixteen`; 049zze and 049zzj: `Room`, `Tight`; 049zzk: `SearchEighteen`. -/
structure Inputs : Prop where
  enumeration : RigidFifteen.Enumeration
  twoLoose : TwoLoose
  sixteenTests : SixteenTests
  fifteenSixteen : FifteenSixteen
  room : Room
  tight : Tight
  eighteen : SearchEighteen

/-! ### The theorem and its consequences -/

/-- **The theorem**: two disjoint failures in a covered family with at most 31 rays: each contains a copy of Yu-Oh, there are at least thirty rays, and at least three of them have degree two. -/
def Main : Prop := ∀ X : Finset Ray, AllCovered rep X → X.card ≤ 31 → ∀ A ⊆ X, ∀ B ⊆ X, Disjoint A B → Failure A → Failure B →
  (∃ U, copy U ⊆ A) ∧ (∃ V, copy V ⊆ B) ∧ 30 ≤ X.card ∧ 3 ≤ (degTwo X).card

/-- **The consequence for a class `P` of families**: no two disjoint failures through 31 rays. -/
def NoneDisjoint (P : Finset Ray → Prop) : Prop := ∀ X, P X → X.card ≤ 31 → ¬TwoFailures X

/-- Covered, without a KS colouring. -/
def Uncolourable (X : Finset Ray) : Prop := AllCovered rep X ∧ ¬Colourable X

/-- **The complement of every failure has a proper three-colouring.** -/
def Complements (P : Finset Ray → Prop) : Prop := ∀ X, P X → X.card ≤ 31 → ∀ A ⊆ X, Failure A → (graph (X \ A)).Colorable 3

/-- **If no single deletion gives a proper three-colouring**, the minimal failures meet pairwise, no ray is in all of them, and there are at least three. -/
def ThreeMinimal (P : Finset Ray → Prop) : Prop := ∀ X, P X → X.card ≤ 31 → (∀ v ∈ X, Failure (X.erase v)) →
  (∀ A ⊆ X, ∀ B ⊆ X, Minimal A → Minimal B → ¬Disjoint A B) ∧ (∀ v, ∃ A ⊆ X, Minimal A ∧ v ∉ A) ∧ 3 ≤ (X.powerset.filter Minimal).card

end DisjointObstructions
