import NineOff.Statement
import NineOff.Count
import EightOffFrame.Hand

/-! # A ray with at most ten bases away from it (math-model 091m, parts 2 and 3, with 091 section 4)

Goal: `NineOff.ForcedZero`, which other libraries have as a hypothesis.  The statements about a part of a family are made inside a family `x`: `A` is the set of rays of the part, and
`bases (orthGraph x)` is the set of all bases; only those inside `A` count.  (With `A = univ` this is the statement about a family.) -/

namespace ForcedZeroBound

/-- The four pairs `01, 23, 45, 67` of the bases with the rays 18 to 21. -/
def pairs091 : List (Finset (Fin 18)) := [{0, 1}, {2, 3}, {4, 5}, {6, 7}]

end ForcedZeroBound

open scoped InnerProductSpace
open Classical
open TriangleRules (E IsKS orthGraph)
open TwoThreefold (bases mul)
open BowTies (IsRays)

namespace ForcedZeroBound

variable {V : Type} [Fintype V]

/-! ### 1. Active rays and required pairs -/

/-- The bases inside `A`. -/
noncomputable def basesIn (x : V → E) (A : Finset V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => t ⊆ A

/-- `h` is a normal of the plane of the set `q`. -/
def Normal (x : V → E) (q : Finset V) (h : E) : Prop := h ≠ 0 ∧ ∀ a ∈ q, ⟪h, x a⟫_ℝ = 0

/-- **The setting of 091c, 091g, 091i, 091m**: a pole `p`; a set `A` of active rays (not on the line of `p`, not at a right angle to it); a set `P` of pairs of active rays at a right
angle whose planes contain `p`, that is, have a normal at a right angle to `p`; together with the bases inside `A` at most ten requirements. -/
structure Setting (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)) : Prop where
  rays : IsRays x
  pole : p ≠ 0
  active : ∀ a ∈ A, ⟪p, x a⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, x a ≠ r • p
  inside : ∀ q ∈ P, q ⊆ A
  pairs : ∀ q ∈ P, ∃ a b, q = {a, b} ∧ (orthGraph x).Adj a b ∧ ∃ h, Normal x q h ∧ ⟪h, p⟫_ℝ = 0
  ten : (basesIn x A).card + P.card ≤ 10

/-- **A choice**: active rays, no two at a right angle, one in every base inside `A` and one in every pair of `P`. -/
structure Choice (x : V → E) (A : Finset V) (P : Finset (Finset V)) (c : Finset V) : Prop where
  sub : c ⊆ A
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b
  bases : ∀ t ∈ basesIn x A, ∃ a ∈ t, a ∈ c
  pairs : ∀ q ∈ P, ∃ a ∈ q, a ∈ c

/-- The pairs of `P` inside `A`. -/
noncomputable def within (P : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := P.filter fun q => q ⊆ A

/-- The planes of the pairs are different (proved for 091; not needed for parts 2 and 3). -/
def Apart (x : V → E) (P : Finset (Finset V)) : Prop := ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → ∀ h, Normal x q h → ¬Normal x q' h

/-- **A selection for the colour zero of the pole** (091m, section 3): `S` has a ray in every base inside `A`, and none of the four conflicts occurs.  A horizontal ray `h` (at a right
angle to `p`) is *forced to zero* if it is at a right angle to a member of `S`, and *forced to one* if it is the normal of a pair of `P` without a member of `S`. -/
structure Selection (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)) (S : Finset V) : Prop where
  sub : S ⊆ A
  hits : ∀ t ∈ basesIn x A, ∃ a ∈ t, a ∈ S
  /-- a perpendicular pair in `S` -/
  one : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0
  /-- two perpendicular forced zeros -/
  two : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ h k : E, h ≠ 0 → k ≠ 0 → ⟪h, p⟫_ℝ = 0 → ⟪k, p⟫_ℝ = 0 → ⟪h, x a⟫_ℝ = 0 → ⟪k, x b⟫_ℝ = 0 → ⟪h, k⟫_ℝ ≠ 0
  /-- a forced one at a right angle to a member of `S` -/
  three : ∀ q ∈ P, (∀ b ∈ q, b ∉ S) → ∀ h, Normal x q h → ∀ a ∈ S, ⟪h, x a⟫_ℝ ≠ 0
  /-- two perpendicular forced ones -/
  four : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → (∀ b ∈ q, b ∉ S) → (∀ b ∈ q', b ∉ S) → ∀ h k, Normal x q h → Normal x q' k → ⟪h, k⟫_ℝ ≠ 0

/-! ### 2. The 18 active rays of 091 -/

/-- **The coordinates of 091, section 1**, with `x = z²` and each ray multiplied by 1 or 2: the active rays 0 to 17, and as row 18 the ray `X` (22 in the text). -/
noncomputable def row (z : ℝ) (i : Fin 19) : ℝ × ℝ × ℝ := match i.1 with
  | 0 => ((1), 0, 0)
  | 1 => (0, (1)*z^1, (1))
  | 2 => (0, (1), 0)
  | 3 => ((1)*z^2, 0, (1))
  | 4 => ((1)*z^1 + (1)*z^5, (2), (-2)*z^1)
  | 5 => ((2), (1)*z^1 + (1)*z^3, (2) + (1)*z^2 + (1)*z^4)
  | 6 => ((2), 0, (1) + (1)*z^4)
  | 7 => ((2) + (2)*z^4, (1)*z^1 + (2)*z^3 + (1)*z^5, (-4))
  | 8 => (0, 0, (1))
  | 9 => ((-1)*z^1 + (-1)*z^3, (2), (-2)*z^1)
  | 10 => ((2), (1)*z^1, (-1)*z^2)
  | 11 => ((2), (1)*z^1 + (1)*z^5, (-2)*z^2)
  | 12 => ((-1)*z^1, (2), (1)*z^3)
  | 13 => ((2), (1)*z^1 + (1)*z^3, 0)
  | 14 => ((1)*z^1 + (1)*z^3, (-2), 0)
  | 15 => ((1)*z^1 + (1)*z^3, (-2), (-1)*z^3 + (-1)*z^5)
  | 16 => ((2), (1)*z^1 + (1)*z^3, (-2)*z^2)
  | 17 => ((2), (1)*z^1 + (1)*z^3, (1)*z^2 + (1)*z^4)
  | _ => ((1)*z^2, (1)*z^1, (1))

/-- The rows as vectors. -/
noncomputable def ex (z : ℝ) (i : Fin 19) : E := WithLp.toLp 2 ![(row z i).1, (row z i).2.1, (row z i).2.2]

/-- **"Exactly the active rays and the pole of 091"**, up to the names, an orthogonal transformation and the lengths: `z² = x` is the positive root of `x³ - x - 4`. -/
def Is091 (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)) : Prop :=
  ∃ z : ℝ, 0 < z ∧ z ^ 6 = z ^ 2 + 4 ∧ ∃ (U : E ≃ₗᵢ[ℝ] E) (r : Fin 19 → ℝ) (e : Fin 18 ↪ V), (∀ i, r i ≠ 0) ∧ (∀ i : Fin 18, x (e i) = r i.castSucc • U (ex z i.castSucc)) ∧
    p = r 18 • U (ex z 18) ∧ A = Finset.univ.map e ∧ P = (pairs091.map (Finset.map e)).toFinset

/-! ### 3. The runs -/

/-- **091g**: with at most ten requirements and at most eighteen active rays the only obstruction is 091. -/
def Eighteen : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)), Setting x p A P → A.card ≤ 18 → (∀ c, ¬Choice x A P c) → Is091 x p A P

/-- **091i**: at most nineteen active rays and at most three pairs. -/
def ThreePairs : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)), Setting x p A P → A.card ≤ 19 → P.card ≤ 3 → ∃ c, Choice x A P c

/-- **The run of 091m**, `four_nineteen.py`: nineteen active rays, four pairs, no choice, but a choice after every removal of active rays (with the requirements they are in).  For each
of the nine graphs that are left some selection has all its conflicts excluded.  (The other check of section 3, that no two normals can coincide, is needed for part 1 only.) -/
def Nineteen : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (p : E) (A : Finset V) (P : Finset (Finset V)), Setting x p A P → A.card = 19 → P.card = 4 → (∀ c, ¬Choice x A P c) →
    (∀ A' ⊂ A, ∃ c, Choice x A' (within P A') c) → ∃ S, Selection x p A P S

/-- `X` can be selected in the part `B`: a colouring of `B` with `X` at one. -/
def Selectable (x : V → E) (B : Finset V) (X : V) : Prop :=
  ∃ c : Finset V, c ⊆ B ∧ X ∈ c ∧ (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ∧ ∀ t ∈ basesIn x B, ∃ a ∈ t, a ∈ c

/-- **091p**: at most 23 rays, at most two neighbours of `X`, at most ten bases miss `X`. -/
def TwoNeighbours : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (B : Finset V) (X : V), IsRays x → X ∈ B → B.card ≤ 23 → (B.filter fun h => (orthGraph x).Adj X h).card ≤ 2 →
    ((basesIn x B).filter fun t => X ∉ t).card ≤ 10 → Selectable x B X

/-- **091k**: at most 23 rays, exactly three neighbours of `X`, each in a base without `X`; at most ten bases miss `X`, at least five of them contain a neighbour. -/
def ThreeLabels : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (B : Finset V) (X : V), IsRays x → X ∈ B → B.card ≤ 23 → (B.filter fun h => (orthGraph x).Adj X h).card = 3 →
    (∀ h ∈ B, (orthGraph x).Adj X h → ∃ t ∈ basesIn x B, X ∉ t ∧ h ∈ t) → ((basesIn x B).filter fun t => X ∉ t).card ≤ 10 →
    5 ≤ ((basesIn x B).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h).card → Selectable x B X

/-- **All that is assumed.** -/
structure Runs : Prop where
  r091g : Eighteen
  r091i : ThreePairs
  r091m : Nineteen
  r091p : TwoNeighbours
  r091k : ThreeLabels

end ForcedZeroBound
