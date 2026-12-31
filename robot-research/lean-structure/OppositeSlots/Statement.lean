import SmallCuts.Statement
import ThreeSquares.Statement
import TwoTerminals.Statement

/-!
# Opposite third slots of a closed ring of six right angles: definitions and statements (math-model 060m)

Definitions and statements (as `Prop`s) only.  Proofs: `Main.lean`; controls: `Examples.lean`.

From the earlier libraries: `E` is Euclidean 3-space and a ray is given by any nonzero vector on it; `ThreeSquares.cosSq u v` is the squared cosine
`(u·v)² / (|u|² |v|²)`; `BowTies.IsRays x`: the vectors `x v` are nonzero and lie on different lines; `BowTies.Orth x a b`: `x a` and `x b` are at a
right angle; `SmallCuts.IsClifton`, `SmallCuts.clifton`: the gadget of Clifton on eight rays.

All indices are in `Fin 6`, so `i + 1`, `i + 3`, ... are taken modulo 6.
-/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeSquares

namespace OppositeSlots

/-! ### The ring and its third slots -/

/-- `r 0, …, r 5` is **a closed ring of six right angles**: nonzero vectors, each at a right angle to the next, and `r 5` to `r 0`.  That the six rays
are different is not part of this; it is `IsRays r`. -/
structure ClosedRing (r : Fin 6 → E) : Prop where
  ne_zero : ∀ i, r i ≠ 0
  perp : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0

/-- `h i` is **the third slot** of the frame on `r i`, `r (i + 1)`: a nonzero vector at a right angle to both.  (It exists and its line is unique:
`exists_slots`, `slots_unique`.) -/
structure ThirdSlots (r h : Fin 6 → E) : Prop where
  ne_zero : ∀ i, h i ≠ 0
  left : ∀ i, ⟪h i, r i⟫_ℝ = 0
  right : ∀ i, ⟪h i, r (i + 1)⟫_ℝ = 0

/-- `aᵢ = c(rᵢ, rᵢ₊₂)`. -/
noncomputable def a (r : Fin 6 → E) (i : Fin 6) : ℝ := cosSq (r i) (r (i + 2))

/-- `dᵢ = c(rᵢ, rᵢ₊₃)`. -/
noncomputable def d (r : Fin 6 → E) (i : Fin 6) : ℝ := cosSq (r i) (r (i + 3))

/-- `bᵢ = c(hᵢ, hᵢ₊₃)`. -/
noncomputable def b (h : Fin 6 → E) (i : Fin 6) : ℝ := cosSq (h i) (h (i + 3))

/-! ### Section 1: the identity -/

/-- **Identity (1)**, at all six starting points.  The six rays need not be different. -/
def Identity : Prop := ∀ r h : Fin 6 → E, ClosedRing r → ThirdSlots r h →
  ∀ i, b h i + b h (i + 1) = d r i + d r (i + 2) + a r (i + 1) * a r (i + 2) + a r (i + 4) * a r (i + 5)

/-- **The d terms are strictly positive** if the six rays are different; equivalently (used in the proof) no `aᵢ` is 1. -/
def Positive : Prop := ∀ r : Fin 6 → E, ClosedRing r → IsRays r → ∀ i, 0 < d r i ∧ a r i < 1

/-- **Small b values force small d values**: both d terms together are at most `bᵢ + bᵢ₊₁`, and this sum is never 0. -/
def SmallForcesSmall : Prop := ∀ r h : Fin 6 → E, ClosedRing r → IsRays r → ThirdSlots r h →
  ∀ i, 0 < b h i + b h (i + 1) ∧ d r i + d r (i + 2) ≤ b h i + b h (i + 1)

/-- **At most one of the three opposite pairs `hᵢ, hᵢ₊₃` is at a right angle.**  The third slots may coincide with each other or with rays of the
ring.  (`j = i + 3` is the same pair as `j = i`.) -/
def OneOpposite : Prop := ∀ r h : Fin 6 → E, ClosedRing r → IsRays r → ThirdSlots r h →
  ∀ i j, Orth h i (i + 3) → Orth h j (j + 3) → j = i ∨ j = i + 3

/-! ### Section 2: the twelve rays as a graph -/

/-- The twelve labels: `inl i` for the ray `r i`, `inr i` for the third slot `h i`. -/
abbrev Label := Fin 6 ⊕ Fin 6

/-- The twelve rays. -/
def twelve (r h : Fin 6 → E) : Label → E := Sum.elim r h

/-- **The right angles of the six prescribed bases** `{r i, r (i + 1), h i}`. -/
def prescribed : Label → Label → Prop
  | .inl i, .inl j => j = i + 1 ∨ i = j + 1
  | .inl i, .inr j => i = j ∨ i = j + 1
  | .inr j, .inl i => i = j ∨ i = j + 1
  | .inr _, .inr _ => False

/-- The labels in use if only the third slots `h i`, `i ∈ S`, have been added to the ring. -/
def present (S : Set (Fin 6)) : Label → Prop
  | .inl _ => True
  | .inr i => i ∈ S

/-- **The extra edges**: the unordered pairs of different labels in use at a right angle that is not prescribed. -/
def extraPairs (r h : Fin 6 → E) (S : Set (Fin 6)) : Set (Sym2 Label) :=
  {e | ∃ u v, e = s(u, v) ∧ u ≠ v ∧ present S u ∧ present S v ∧ ¬prescribed u v ∧ Orth (twelve r h) u v}

/-- **At most one extra edge.**  If the twelve rays are different, there is at most one right angle outside the six prescribed bases, and it joins
opposite third slots. -/
def OneExtra : Prop := ∀ r h : Fin 6 → E, ClosedRing r → ThirdSlots r h → IsRays (twelve r h) →
  (extraPairs r h Set.univ).ncard ≤ 1 ∧ ∀ e ∈ extraPairs r h Set.univ, ∃ i, e = s(.inr i, .inr (i + 3))

/-- **The same if not all six third slots have been added.**  Only the third slots in use have to be different from each other and from the ring.  There is
still at most one extra edge; it joins opposite third slots, or else `r i` and `r (i + 2)`, and then neither `h i` nor `h (i + 1)` is in use (they are
the lines of `r (i + 2)` and `r i`). -/
def OneExtraPartial : Prop := ∀ (r h : Fin 6 → E) (S : Set (Fin 6)), ClosedRing r → ThirdSlots r h →
  IsRays (fun u : {u // present S u} => twelve r h u) →
  (extraPairs r h S).ncard ≤ 1 ∧ ∀ e ∈ extraPairs r h S,
    (∃ i ∈ S, i + 3 ∈ S ∧ e = s(.inr i, .inr (i + 3))) ∨ ∃ i, i ∉ S ∧ i + 1 ∉ S ∧ e = s(.inl i, .inl (i + 2))

/-! ### Section 3: the gadget of Clifton -/

/-- The two frames `i` and `i + 3` and the two remaining rays `r (i + 2)`, `r (i + 5)` of the ring, in the order of the labels of `SmallCuts.clifton`
(marks 0 and 1; bases 346 and 257). -/
def eight (r h : Fin 6 → E) (i : Fin 6) : Fin 8 → E :=
  ![r (i + 2), r (i + 5), h (i + 3), h i, r i, r (i + 4), r (i + 1), r (i + 3)]

/-- **An extra edge gives the gadget of Clifton**: if `h i` and `h (i + 3)` are at a right angle, the eight rays are different, their right angles are
exactly those of the gadget, the marks are `r (i + 2)`, `r (i + 5)`, and `|cos|` between the marks is at most 1/3.  That the third slots are different
from the ring is not assumed; it follows. -/
def ExtraIsClifton : Prop := ∀ r h : Fin 6 → E, ClosedRing r → IsRays r → ThirdSlots r h → ∀ i, Orth h i (i + 3) →
  IsRays (eight r h i) ∧ SmallCuts.IsClifton (eight r h i) Set.univ 0 1 ∧ TwoTerminals.absCos (r (i + 2)) (r (i + 5)) ≤ 1 / 3

/-- **And conversely** every gadget of Clifton comes from such a ring. -/
def CliftonIsExtra : Prop := ∀ x : Fin 8 → E, IsRays x → SmallCuts.Picture x Set.univ SmallCuts.clifton id →
  ∃ r h, ClosedRing r ∧ IsRays r ∧ ThirdSlots r h ∧ Orth h 0 3 ∧ eight r h 0 = x

end OppositeSlots
