import WindingNumber.Main
import CubicArrows.One

/-!
# Which terminal values survive a plane cut: definitions (math-model 056ax)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

`x : V → E` with `IsRays x`: finitely many different rays of ℝ³.  All right angles count.  `T` is a list of bases (`Bases x T`), possibly a short one; it may have colourings.
The text looks from a direction `X`, "possibly absent".  Here this is a vector `p ≠ 0`: a ray of the set may lie on the line of `p` or not, and there may be horizontal rays or not.

From earlier libraries.  `QuadrantSwitches` (051l): `Horizontal x p h`, `Active x p u`, `untouched x T p` (the bases without a horizontal ray; `t` is their number), `mult x T p u`
(untouched bases through `u`), `Mates` (equal or perpendicular horizontals), `SameGroup`, `Axes p a b` (axes of the horizontal plane), `quadrant`.
`WindingNumber` (051n): `group x p u` (the group of an active ray, a set of rays), `colour x p a b u` (its quadrant, in `ZMod 4`), `Slot`, `slotGraph`, `slotAngle`, `slotPrice`, `RingCover`, `ringVisits`.

**Slots.**  The four slots of a group are its four possible azimuths, a quarter turn apart, exactly one in each quadrant; slot `i` is the one in quadrant `i`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches WindingNumber

namespace PrescribedCuts

variable {V : Type}

/-! ### Prescriptions -/

/-- `c`, the set of the 1s, **obeys the prescriptions**: 0 on the rays of `P₀`, 1 on the rays of `P₁`.  (A ray may be in both; then nothing obeys.) -/
def Obeys (P₀ P₁ c : Set V) : Prop := (∀ u ∈ P₀, u ∉ c) ∧ ∀ u ∈ P₁, u ∈ c

/-- **No assignment with the prescriptions meets every basis with `X` zero**: every choice `c` of 1s without a right angle, without a 1 on the line of `p`, that obeys the
prescriptions, misses a basis of `T`. -/
def Blocked (x : V → E) (T : Finset (Finset V)) (p : E) (P₀ P₁ : Set V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) → (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) → Obeys P₀ P₁ c → ∃ t ∈ T, ∀ u ∈ t, u ∉ c

/-! ### Groups, also for horizontal rays -/

/-- `u` is not on the line of `p`. -/
def Off (x : V → E) (p : E) (u : V) : Prop := ∀ r : ℝ, x u ≠ r • p

/-- `h` is the horizontal ray that decides the group of `u`: `u` itself if `u` is horizontal, a horizontal neighbour of `u` if `u` is active. -/
def Foot (x : V → E) (p : E) (u h : V) : Prop := Horizontal x p h ∧ (u = h ∨ Active x p u ∧ Orth x h u)

/-- `u` and `w` belong to one group.  For two active rays this is `SameGroup` (`together_active`); a horizontal ray belongs to the group of its active neighbours and to that of its mate. -/
def Together (x : V → E) (p : E) (u w : V) : Prop := u = w ∨ ∃ h h', Foot x p u h ∧ Foot x p w h' ∧ Mates x p h h'

/-- **The group of a ray**, active or horizontal, named by the set of its active rays, or, if it has none, by the set of its horizontal rays.
For an active ray it is the group of 051l and 051n (`block_active`). -/
def block (x : V → E) (p : E) (u : V) : Set V := {w | Together x p u w ∧ (Active x p w ∨ ∀ z, Together x p u z → ¬Active x p z)}

/-- All groups, also those without active rays. -/
noncomputable def blocks [Fintype V] (x : V → E) (p : E) : Finset (Set V) := {u | Off x p u}.toFinset.image (block x p)

/-! ### The assignment that belongs to a choice of slots -/

/-- **The bit of `u` if slot `i` is chosen in its group** is 1: an active ray gets 1 in its own slot.  A horizontal ray gets 0 if the slot belongs to the line perpendicular to it,
which is so for the two slots `colour u ± 1`, and 1 otherwise. -/
def Bit (x : V → E) (p a b : E) (u : V) (i : ZMod 4) : Prop :=
  Active x p u ∧ colour x p a b u = i ∨ Horizontal x p u ∧ (colour x p a b u = i ∨ colour x p a b u = i + 2)

/-- **The assignment** for the choice of slot `s g` in every group `g`: the set of its 1s. -/
noncomputable def pick (x : V → E) (p a b : E) (s : Set V → ZMod 4) : Set V := {u | Bit x p a b u (s (block x p u))}

/-- The active rays in the chosen slots are pairwise not perpendicular. -/
def Independent (x : V → E) (p a b : E) (s : Set V → ZMod 4) : Prop :=
  ∀ u w, ActiveOrth x p u w → ¬(colour x p a b u = s (block x p u) ∧ colour x p a b w = s (block x p w))

/-! ### Marked slots -/

/-- **Slot `i` of the group `g` is marked**: choosing it violates a prescription in this group. -/
def Marked (x : V → E) (p a b : E) (P₀ P₁ : Set V) (g : Set V) (i : ZMod 4) : Prop :=
  ∃ u, Off x p u ∧ block x p u = g ∧ (u ∈ P₀ ∧ Bit x p a b u i ∨ u ∈ P₁ ∧ ¬Bit x p a b u i)

/-- 1 for a marked slot, 0 for another. -/
noncomputable def mark (x : V → E) (p a b : E) (P₀ P₁ : Set V) (g : Set V) (i : ZMod 4) : ℕ := if Marked x p a b P₀ P₁ g i then 1 else 0

/-- **`Z`**: the total number of marked slots. -/
noncomputable def marks [Fintype V] (x : V → E) (p a b : E) (P₀ P₁ : Set V) : ℕ := ∑ g ∈ blocks x p, ∑ i, mark x p a b P₀ P₁ g i

/-- The price of a request on `u`: `k` if `u` is active, two if it is horizontal, nothing on the line of `p`. -/
noncomputable def requestPrice (x : V → E) (p : E) (k : ℕ) (u : V) : ℕ := if Active x p u then k else if Horizontal x p u then 2 else 0

/-- `∑ᵢ (wᵢ₊₁ − wᵢ)₊`. -/
def rise {m : ℕ} [NeZero m] (w : ZMod m → ℤ) : ℤ := ∑ i, max (w (i + 1) - w i) 0

/-- The angle modulo 90 degrees of a group (in quarter turns, in `[0, 1)`), also for groups of horizontal rays only. -/
noncomputable def blockPhase (x : V → E) (p a b : E) (g : Set V) : ℝ :=
  if h : ∃ u, Off x p u ∧ g = block x p u then phase p a b (x h.choose) else 0

section fin
variable [Fintype V]

/-- `uᵢ(G)`: the occurrences in untouched bases of the rays in slot `i` of the group `g`. -/
noncomputable def occurs (x : V → E) (T : Finset (Finset V)) (p a b : E) (g : Set V) (i : ZMod 4) : ℕ :=
  ∑ u with block x p u = g ∧ colour x p a b u = i, mult x T p u

/-- **`wᵢ(G) = uᵢ(G) − [slot i of G marked]`**, possibly negative. -/
noncomputable def net (x : V → E) (T : Finset (Finset V)) (p a b : E) (P₀ P₁ : Set V) (g : Set V) (i : ZMod 4) : ℤ :=
  (occurs x T p a b g i : ℤ) - mark x p a b P₀ P₁ g i

/-- **`K = t − 4 + Z`**. -/
noncomputable def budgetK (x : V → E) (T : Finset (Finset V)) (p a b : E) (P₀ P₁ : Set V) : ℤ := (untouched x T p).card - 4 + marks x p a b P₀ P₁

/-- **The graph of section 2** on the slots: the four slots of a group are joined, and slots of different groups with perpendicular active rays. -/
noncomputable abbrev cutGraph (x : V → E) (p a b : E) : SimpleGraph (Slot (blocks x p) 4) := slotGraph (activeGraph x p) (block x p) (colour x p a b) (blocks x p)

/-- **The weight `1 + wᵢ(G)`** of slot `i` of the group `G`.  It is never negative (`cutWeight_eq`). -/
noncomputable def cutWeight (x : V → E) (T : Finset (Finset V)) (p a b : E) (P₀ P₁ : Set V) (s : Slot (blocks x p) 4) : ℕ :=
  (1 + net x T p a b P₀ P₁ s.1 s.2).toNat

end fin

/-! ### Section 3 -/

/-- **The bases of `T` force `y` to one**, if `X` is zero: `y` is 1 in every choice of 1s without a right angle and without a 1 on the line of `p` that meets every basis of `T`.  (True also if there
is no such choice.) -/
def Forces (x : V → E) (T : Finset (Finset V)) (p : E) (y : V) : Prop :=
  ∀ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) → (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) → (∀ t ∈ T, ∃ u ∈ t, u ∈ c) → y ∈ c

/-- **The numbers `w` are constant plus one on a run**: on the slots `I, I+1, …, O`, which are not all four. -/
def Run (w : ZMod 4 → ℤ) (I O : ZMod 4) : Prop := O ≠ I - 1 ∧ ∃ c : ℤ, ∀ i, w i = c + if (i - I).val ≤ (O - I).val then 1 else 0

/-! ### Section 4 -/

/-- The columns in which `u` is 1. -/
noncomputable def ones (c : ZMod 4 → Set V) (u : V) : Finset (ZMod 4) := {i | u ∈ c i}

/-- **Four selections that locate the failure.**  `A` is the set of the active rays of one group, `H₀` the horizontal rays that are 0 throughout (the horizontal ray of the group, if there is
one), `H₁` those that are 1 throughout (empty in the text).  `c 0, …, c 3` are the sets of the 1s of the selections, `B 0, …, B 3` the bases that they miss. -/
structure FourFailures (x : V → E) (T : Finset (Finset V)) (p : E) (A H₀ H₁ : Set V) (c : ZMod 4 → Set V) (B : ZMod 4 → Finset V) : Prop where
  /-- no two 1s are perpendicular -/
  free : ∀ i, ∀ u ∈ c i, ∀ w ∈ c i, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0
  /-- `X` is zero -/
  off : ∀ i, ∀ u ∈ c i, ∀ r : ℝ, x u ≠ r • p
  /-- selection `i` misses exactly one basis of the list, `B i` -/
  miss : ∀ i, ∀ t ∈ T, (∀ u ∈ t, u ∉ c i) ↔ t = B i
  different : Function.Injective B
  /-- `B 0, …, B 3` are the untouched bases without a ray of the group -/
  range : ∀ t, (∃ i, B i = t) ↔ t ∈ untouched x T p ∧ ∀ u ∈ t, u ∉ A
  twice : ∀ u ∈ A, (ones c u).card = 2
  once : ∀ u, Active x p u → u ∉ A → (ones c u).card = 1
  never : ∀ h ∈ H₀, ∀ i, h ∉ c i
  always : ∀ h ∈ H₁, ∀ i, h ∈ c i
  other : ∀ h, Horizontal x p h → h ∉ H₀ → h ∉ H₁ → (ones c h).card = 2

/-- What a requested **zero** on `u` counts: nothing on `H₀` and on the line of `p`, two in the group and on another horizontal ray, one on another active ray (and four on `H₁`). -/
noncomputable def zeroCharge (x : V → E) (p : E) (A H₀ H₁ : Set V) (u : V) : ℕ :=
  if u ∈ H₀ then 0 else if u ∈ H₁ then 4 else if u ∈ A then 2 else requestPrice x p 1 u

/-- What a requested **one** on `u` counts: four (impossible) on `H₀` and on the line of `p`, two in the group and on another horizontal ray, three on another active ray (and nothing on `H₁`). -/
noncomputable def oneCharge (x : V → E) (p : E) (A H₀ H₁ : Set V) (u : V) : ℕ :=
  if u ∈ H₀ then 4 else if u ∈ H₁ then 0 else if u ∈ A then 2 else if Off x p u then requestPrice x p 3 u else 4

/-! ### Section 5 -/

/-- `r(v)`: the bases of the list that contain `v`. -/
noncomputable def through (T : Finset (Finset V)) (v : V) : ℕ := {t ∈ T | v ∈ t}.card

/-- `k(v)`: the bases of the list that miss `v` but contain a neighbour of `v`. -/
noncomputable def beside (x : V → E) (T : Finset (Finset V)) (v : V) : ℕ := {t ∈ T | v ∉ t ∧ ∃ u ∈ t, Orth x v u}.card

/-- `u` is a mate of `v` in the list: a different ray that lies in a basis with `v`. -/
def MateIn (T : Finset (Finset V)) (v u : V) : Prop := u ≠ v ∧ ∃ t ∈ T, v ∈ t ∧ u ∈ t

/-- `y` is an interior ray of the orthogonal frame `f₁`, `f₂`, `f₃`: perpendicular to none of the three. -/
def Interior (f₁ f₂ f₃ y : E) : Prop := ⟪f₁, y⟫_ℝ ≠ 0 ∧ ⟪f₂, y⟫_ℝ ≠ 0 ∧ ⟪f₃, y⟫_ℝ ≠ 0

/-- **The octant** (one of four pairs of opposite octants) of an interior ray: do the coordinates 1, 2 have the same sign, and the coordinates 1, 3? -/
noncomputable def octant (f₁ f₂ f₃ y : E) : Bool × Bool := (decide (0 < ⟪f₁, y⟫_ℝ * ⟪f₂, y⟫_ℝ), decide (0 < ⟪f₁, y⟫_ℝ * ⟪f₃, y⟫_ℝ))

end PrescribedCuts
