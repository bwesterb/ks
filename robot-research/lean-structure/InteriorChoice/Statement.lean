import LooseFull.Statement

/-! # Seven choices at thirteen bases need an interior (math-model 107j): statements

From other libraries: `RayCritical x`: nonzero vectors on different lines without a colouring, and without any single ray there is a colouring; `orthGraph x`: the graph of ALL right
angles; `bases G`: ALL its triangles; `mul G v`: the number of bases through `v`. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul)
open OneCut (RayCritical)

namespace InteriorChoice

variable {V : Type} [Fintype V] (x : V → E)

/-- The families of the text: 29 rays, ray-critical without a colouring, exactly thirteen bases, no ray in more than two of them. -/
structure Family : Prop where
  crit : RayCritical x
  order : Fintype.card V = 29
  thirteen : (bases (orthGraph x)).card = 13
  le_two : ∀ v, mul (orthGraph x) v ≤ 2

/-- **Seven independent rays that meet every base except `F`.** -/
structure Choice (S F : Finset V) : Prop where
  seven : S.card = 7
  base : F ∈ bases (orthGraph x)
  indep : ∀ v ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj v w
  meets : ∀ t ∈ bases (orthGraph x), t ≠ F → ∃ v ∈ S, v ∈ t
  misses : ∀ v ∈ S, v ∉ F

/-- **The theorem of 107j**: some member of `S` has all three coordinates nonzero in `F`. -/
def HasInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Family x → ∀ S F, Choice x S F → ∃ s ∈ S, ∀ a ∈ F, ⟪x a, x s⟫_ℝ ≠ 0

/-- The bases that contain an axis, other than `F`: the places of the old pairs. -/
noncomputable def old (F : Finset V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => t ≠ F ∧ ¬Disjoint t F

/-- The sides: the bases without an axis. -/
noncomputable def sides (F : Finset V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => Disjoint t F

/-- The interiors: all three coordinates are nonzero. -/
noncomputable def interiors (F : Finset V) : Finset V := Finset.univ.filter fun v => ∀ a ∈ F, ⟪x a, x v⟫_ℝ ≠ 0

/-- The mates in old pairs: the rays in a coordinate plane that are neither axes nor members of `S`. -/
noncomputable def matesOf (S F : Finset V) : Finset V := Finset.univ.filter fun v => v ∉ F ∧ v ∉ S ∧ ∃ a ∈ F, (orthGraph x).Adj a v

/-- **What the input lists describe** (sections 1 and 2): all seven rays lie in coordinate planes, and the bases, signs and numbers are as in the text. -/
structure Input (S F : Finset V) : Prop where
  family : Family x
  choice : Choice x S F
  /-- each of the seven blocks an axis -/
  blockers : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s
  /-- five of the seven are in two bases and two in one -/
  five : (S.filter fun s => mul (orthGraph x) s = 2).card = 5 ∧ (S.filter fun s => mul (orthGraph x) s = 1).card = 2
  /-- an old pair: one axis `a`, one blocker of `a` and its mate, which is in one base only -/
  pairs : ∀ t ∈ old x F, ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, t = {a, s, m} ∧ (orthGraph x).Adj a s ∧ mul (orthGraph x) m = 1
  /-- a side: one blocker and two interiors -/
  side : ∀ t ∈ sides x F, ∃ s ∈ S, ∃ y ∈ interiors x F, ∃ z ∈ interiors x F, t = {s, y, z} ∧ s ≠ y ∧ s ≠ z ∧ y ≠ z
  /-- **both signs occur on sides in each plane**: the six types -/
  signs : ∀ e f g, F = {e, f, g} → e ≠ f → e ≠ g → f ≠ g → ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ s ∈ S, ∃ t ∈ sides x F, s ∈ t ∧ (orthGraph x).Adj e s ∧ 0 < r * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)
  /-- `q ≤ 3`; `p + q = 5`; `29 = n + 10 + q`; `n = 2(12 - q) - p` -/
  few : (old x F).card ≤ 3
  repeated : ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card + (old x F).card = 5
  total : 29 = (interiors x F).card + 10 + (old x F).card
  count : (interiors x F).card + ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card = 2 * (12 - (old x F).card)

/-- **The run**: 70,668 records, none unresolved.  (That the records cover all such families is part of the hypothesis.) -/
def Run : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (S F : Finset V), ¬Input x S F

/-- **Section 1, the edges**: the signs of two interiors `y`, `z` in a side with a blocker `s` of `e`.  At the coordinates `f`, `g` both have the sign opposite to that of `s`; at each of the
two other pairs of coordinates their signs are opposite to each other. -/
def EdgeRule : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → ∀ e f g s y z : V, {e, f, g} ∈ bases (orthGraph x) → {s, y, z} ∈ bases (orthGraph x) → s ≠ y → s ≠ z → y ≠ z →
  e ≠ f → e ≠ g → f ≠ g → (orthGraph x).Adj e s → (∀ a ∈ ({e, f, g} : Finset V), ⟪x a, x y⟫_ℝ ≠ 0 ∧ ⟪x a, x z⟫_ℝ ≠ 0) → s ≠ f → s ≠ g →
  (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) * (⟪x y, x f⟫_ℝ * ⟪x y, x g⟫_ℝ) < 0 ∧ (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) * (⟪x z, x f⟫_ℝ * ⟪x z, x g⟫_ℝ) < 0 ∧
  (⟪x y, x e⟫_ℝ * ⟪x y, x f⟫_ℝ) * (⟪x z, x e⟫_ℝ * ⟪x z, x f⟫_ℝ) < 0 ∧ (⟪x y, x e⟫_ℝ * ⟪x y, x g⟫_ℝ) * (⟪x z, x e⟫_ℝ * ⟪x z, x g⟫_ℝ) < 0

/-- **Section 2, the repeated interiors**: in its two sides an interior has two different blockers, of different axes; and a pair of blockers is used by one interior only. -/
def PairRule : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → ∀ F ∈ bases (orthGraph x), ∀ s s' y : V, s ≠ s' → (orthGraph x).Adj s y → (orthGraph x).Adj s' y →
  (y ∈ interiors x F → ∀ a ∈ F, ¬((orthGraph x).Adj a s ∧ (orthGraph x).Adj a s')) ∧ ∀ y', (orthGraph x).Adj s y' → (orthGraph x).Adj s' y' → y = y'

end InteriorChoice
