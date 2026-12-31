import EighteenActive.Main
import CommonMate.Main
import OneCut.Statement

/-!
# Rays off two planes: definitions (math-model 057zn)

Definitions only.  Theorems: `Inequality.lean`, `Main.lean`, `Twelve.lean`, `General.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: the vectors `x v` are nonzero, on different lines, and have no colouring (an
"uncolourable family of distinct real rays"); `orthGraph x`: the graph of ALL right angles; `TwoThreefold.bases (orthGraph x)`: all sets
of three rays pairwise at right angles; `FifteenActive.Active x p v`: the ray `v` is not at a right angle to `p` and not on the line of `p`.

`X` and `Y` are nonzero *vectors*; their lines may or may not belong to the family.  The text uses unit representatives; no vector has
to be a unit vector here, so the weight below is divided by the squared length.
-/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type}

/-- The direction `X` is absent from the family. -/
def Absent (x : V → E) (X : E) : Prop := ∀ v, ∀ r : ℝ, x v ≠ r • X

/-- **The bound of 030c as a statement with a number**: in every uncolourable finite family every direction `p`, a ray of the family or not,
has at least `A` rays that are neither at a right angle to `p` nor on its line.  030c is `ActiveAtLeast 18` (`active18`). -/
def ActiveAtLeast (A : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E), IsKS y → ∀ p : E, p ≠ 0 → A ≤ (Finset.univ.filter fun w => Active y p w).card

/-- `δ = 1` of the text: once `X` is adjoined, `X` and the common perpendicular `h` of `X` and `Y` are in a common base.  That is: `h` is
in the family, and a ray `A` at right angles to `X` and `h`. -/
def NormalMate (x : V → E) (X Y : E) : Prop :=
  ∃ h A, ⟪x h, X⟫_ℝ = 0 ∧ ⟪x h, Y⟫_ℝ = 0 ∧ ⟪x A, X⟫_ℝ = 0 ∧ ⟪x A, x h⟫_ℝ = 0

/-- The number `δ`. -/
noncomputable def delta (x : V → E) (X Y : E) : ℕ := if NormalMate x X Y then 1 else 0

/-- **The weight** `w(v) = (X·v)(Y·v)/C` of the text, `C = X·Y`, for a vector of any length. -/
noncomputable def weight (X Y v : E) : ℝ := ⟪X, v⟫_ℝ * ⟪Y, v⟫_ℝ / (⟪X, Y⟫_ℝ * ⟪v, v⟫_ℝ)

variable [Fintype V] (x : V → E) (X Y : E)

/-- **The set `F`**: the rays nonorthogonal to both `X` and `Y`, and different from both.  Its number is what the theorem counts. -/
noncomputable def off : Finset V := Finset.univ.filter fun v => Active x X v ∧ Active x Y v

/-- **The `X`-leaves** (for nonorthogonal `X`, `Y`): at a right angle to `X` and not to `Y`.  The `Y`-leaves are `leaves x Y X`. -/
noncomputable def leaves : Finset V := Finset.univ.filter fun v => ⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ ≠ 0

/-- The bases inside `F`; their number is `t`. -/
noncomputable def triples : Finset (Finset V) := (bases (orthGraph x)).filter fun s => s ⊆ off x X Y

/-- The bases with an `X`-leaf and two rays of `F`; their number is `a`.  The number `b` is that of `pairs x Y X`. -/
noncomputable def pairs : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun s => ∃ l ∈ s, l ∈ leaves x X Y ∧ s.erase l ⊆ off x X Y

/-- The bases with the common perpendicular `h` and two rays of `F`; their number is `e`. -/
noncomputable def common : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun s => ∃ h ∈ s, (⟪x h, X⟫_ℝ = 0 ∧ ⟪x h, Y⟫_ℝ = 0) ∧ s.erase h ⊆ off x X Y

/-- The bases with an `X`-leaf, a `Y`-leaf and a ray of `F` (the *singleton*); their number is `s`. -/
noncomputable def singles : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun s => ∃ l ∈ s, ∃ l' ∈ s, ∃ u ∈ s, l ∈ leaves x X Y ∧ l' ∈ leaves x Y X ∧ u ∈ off x X Y

/-- The singletons themselves. -/
noncomputable def singletons : Finset V := (off x X Y).filter fun u => ∃ s ∈ singles x X Y, u ∈ s

/-- The `X`-leaves that lie in no base avoiding `X`.  If `X` is absent and every ray is in a base there are none; if `X` is present they are its
neighbours all of whose bases contain `X` (`mem_idle`). -/
noncomputable def idle : Finset V :=
  (leaves x X Y).filter fun l => ¬∃ s ∈ bases (orthGraph x), l ∈ s ∧ ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • X

/-- **"Every `X`-leaf occurs in a basis"**, a base that does not contain `X`.  If `X` is absent and every ray is in a base, this holds
(`covered_of`).  It is stated so that `X` may also be present. -/
def Covered : Prop := ∀ l ∈ leaves x X Y, ∃ s ∈ bases (orthGraph x), l ∈ s ∧ ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • X

/-- The common perpendicular `h`, if it is in the family; the number `H` of 057zo. -/
noncomputable def normals : Finset V := Finset.univ.filter fun v => ⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ = 0

/-! ### What is left for the searches of 057zo and 057zp -/

/-- **The case of eleven rays with both normals absent** (057zo, section 1): a ray-critical family with all that section 1 derives. -/
structure ElevenAbsent : Prop where
  critical : OneCut.RayCritical x
  X0 : X ≠ 0
  Y0 : Y ≠ 0
  nonorthogonal : ⟪X, Y⟫_ℝ ≠ 0
  distinct : ∀ r : ℝ, Y ≠ r • X
  absentX : Absent x X
  absentY : Absent x Y
  eleven : (off x X Y).card = 11
  leavesX : 7 ≤ (leaves x X Y).card ∧ (leaves x X Y).card ≤ (singles x X Y).card + (pairs x X Y).card
  leavesY : 7 ≤ (leaves x Y X).card ∧ (leaves x Y X).card ≤ (singles x X Y).card + (pairs x Y X).card
  upperX : (singles x X Y).card + (pairs x X Y).card + (common x X Y).card ≤ 8
  upperY : (singles x X Y).card + (pairs x Y X).card + (common x X Y).card ≤ 8
  one_common : (common x X Y).card ≤ 1
  normal : (common x X Y).card = (normals x X Y).card
  order : Fintype.card V = 11 + (leaves x X Y).card + (leaves x Y X).card + (normals x X Y).card
  order27 : Fintype.card V + (common x X Y).card ≤ 27
  total : (bases (orthGraph x)).card =
    (triples x X Y).card + (pairs x X Y).card + (pairs x Y X).card + (common x X Y).card + (singles x X Y).card
  twoX : 4 ≤ (triples x X Y).card + (pairs x Y X).card + delta x X Y
  twoY : 4 ≤ (triples x X Y).card + (pairs x X Y).card + delta x Y X
  matchingX : 2 * ((pairs x X Y).card + (common x X Y).card) + (singles x X Y).card ≤ 11
  matchingY : 2 * ((pairs x Y X).card + (common x X Y).card) + (singles x X Y).card ≤ 11
  degree : ∀ v, (orthGraph x).degree v + 19 ≤ Fintype.card V

/-- **The case of eleven rays with `X` absent and `Y` present** (057zp, section 1). -/
structure ElevenOne : Prop where
  critical : OneCut.RayCritical x
  X0 : X ≠ 0
  Y0 : Y ≠ 0
  nonorthogonal : ⟪X, Y⟫_ℝ ≠ 0
  distinct : ∀ r : ℝ, Y ≠ r • X
  absentX : Absent x X
  presentY : ∃ v, ∃ r : ℝ, x v = r • Y
  eleven : (off x X Y).card = 11
  leavesX : 7 ≤ (leaves x X Y).card ∧ (leaves x X Y).card ≤ (singles x X Y).card + (pairs x X Y).card
  upperX : (singles x X Y).card + (pairs x X Y).card + (common x X Y).card ≤ 8
  one_common : (common x X Y).card ≤ 1
  singles_low : 3 ≤ (singles x X Y).card
  total : ((bases (orthGraph x)).filter fun s => ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • Y).card =
    (triples x X Y).card + (pairs x X Y).card + (pairs x Y X).card + (common x X Y).card + (singles x X Y).card
  twoX : 4 ≤ (triples x X Y).card + (pairs x Y X).card + delta x X Y
  twoY : 4 ≤ (triples x X Y).card + (pairs x X Y).card + delta x Y X
  matchingX : 2 * ((pairs x X Y).card + (common x X Y).card) + (singles x X Y).card ≤ 11
  matchingY : 2 * ((pairs x Y X).card + (common x X Y).card) + (singles x X Y).card ≤ 11
  degree : ∀ v, (orthGraph x).degree v + 19 ≤ Fintype.card V

end OutsideTwoPlanes

namespace OutsideTwoPlanes

/-- **The hypothesis for 057zo**: the case `ElevenAbsent` does not occur.  This is what sections 2 to 4 of 057zo claim (a search by a program,
which also uses 027c, 046f and the contact bounds of 057zj).  Not proved here. -/
def NoElevenAbsent : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E), ¬ElevenAbsent x X Y

/-- **The hypothesis for 057zp**: the case `ElevenOne` does not occur; sections 2 to 6 of 057zp.  Not proved here. -/
def NoElevenOne : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E), ¬ElevenOne x X Y

end OutsideTwoPlanes
