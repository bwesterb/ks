import OutsideTwoPlanes.Statement
import SeventeenActive.Statement

/-!
# Eleven rays off two directions, at any order: definitions (math-model 057zq and 057zs)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `IsKS x`: the vectors `x v` are nonzero, on different lines, and have no colouring; `orthGraph x`: the graph of ALL right angles;
`TwoThreefold.bases`: all sets of three rays pairwise at right angles; `FifteenActive.Active x p v`: the ray `v` is not at a right angle to `p` and not on the line of `p`.
From `OutsideTwoPlanes` (057zn): `off x X Y` = the set `F` that the theorem counts (rays active at `X` and at `Y`); `leaves x X Y` = the X-leaves (perpendicular to `X`, not to `Y`);
`triples`, `pairs x X Y`, `pairs x Y X`, `common`, `singles` = the bases counted by `t`, `a`, `b`, `e`, `s`.
-/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

variable {V : Type}

/-- The rays `a` and `b` are at a right angle. -/
def Perp (x : V → E) (a b : V) : Prop := ⟪x a, x b⟫_ℝ = 0

/-- **"An independent selection on `O` meeting every context", at the state `X`**, where only the right angles in `R` count as exclusions: a set `c` of rays of `O`, no two joined by `R`, with a member in each
orthogonal triple inside `O` and in each orthogonal pair inside `O` whose span contains `X`. -/
def Sel (x : V → E) (X : E) (R : V → V → Prop) (O : Set V) : Prop :=
  ∃ c ⊆ O, (∀ a ∈ c, ∀ b ∈ c, ¬R a b) ∧ (∀ a ∈ O, ∀ b ∈ O, ∀ d ∈ O, Perp x a b → Perp x a d → Perp x b d → a ∈ c ∨ b ∈ c ∨ d ∈ c) ∧
    ∀ a ∈ O, ∀ b ∈ O, Perp x a b → X ∈ Submodule.span ℝ {x a, x b} → a ∈ c ∨ b ∈ c

/-- The rays active at `X`. -/
def act (x : V → E) (X : E) : Set V := {v | Active x X v}

/-- `v` is on the line of `X`. -/
def On (x : V → E) (X : E) (v : V) : Prop := ∃ r : ℝ, x v = r • X

/-- The members of `F` perpendicular to the common perpendicular of `X` and `Y` (which need not be in the family): the set `D`. -/
noncomputable def normalSide [Fintype V] (x : V → E) (X Y : E) : Finset V := (off x X Y).filter fun v => ∀ n : E, ⟪n, X⟫_ℝ = 0 → ⟪n, Y⟫_ℝ = 0 → ⟪n, x v⟫_ℝ = 0

variable [Fintype V]

/-- **The small family of the search** (057zq, section 1, after dropping the leaves that are not occupied): `X`, `Y`, the set `F`, and the perpendicular of every member of `F` with `X` and with `Y`; nothing
else.  So with `|F| = f` it has at most `3 f + 2` rays. -/
structure Filled (x : V → E) (X Y : E) : Prop where
  rays : Cutting.IsRays x
  nonorthogonal : ⟪X, Y⟫_ℝ ≠ 0
  distinct : ∀ r : ℝ, Y ≠ r • X
  presentX : ∃ v, On x X v
  presentY : ∃ v, On x Y v
  projX : ∀ v ∈ off x X Y, ∃ u, Perp x u v ∧ ⟪x u, X⟫_ℝ = 0
  projY : ∀ v ∈ off x X Y, ∃ u, Perp x u v ∧ ⟪x u, Y⟫_ℝ = 0
  only : ∀ u, On x X u ∨ On x Y u ∨ u ∈ off x X Y ∨ ∃ v ∈ off x X Y, Perp x u v

/-- What the hand arguments of 057zq give for the small family, at one of the two centres. -/
structure Side (x : V → E) (X Y : E) : Prop where
  /-- "The assignment `X = 1` cannot succeed": a contradiction at `X`. -/
  contradiction : ¬Sel x X (Perp x) (act x X)
  /-- (2) of 057zn: `t + b ≥ 3`. -/
  three : 3 ≤ (triples x X Y).card + (pairs x Y X).card
  /-- "`L ≤ f - |D| - b`", `L` the number of Y-leaves (all occupied here). -/
  leaves_le : (leaves x Y X).card + (normalSide x X Y).card + (pairs x Y X).card ≤ (off x X Y).card

/-- What does not depend on the choice of the centre. -/
structure Base (x : V → E) (X Y : E) : Prop where
  filled : Filled x X Y
  /-- "There is no isolated vertex" in the graph on `F`. -/
  neighbour : ∀ v ∈ off x X Y, ∃ w ∈ off x X Y, Perp x v w
  /-- "Vertices of `D` have degree at least two in `F`." -/
  two : ∀ v ∈ normalSide x X Y, ∃ w ∈ off x X Y, ∃ w' ∈ off x X Y, w ≠ w' ∧ Perp x v w ∧ Perp x v w'
  /-- "Every vertex belongs to a basis." -/
  covered : ∀ v ∈ off x X Y, ∃ s ∈ bases (orthGraph x), v ∈ s

/-! ### 057zq -/

/-- **The case that the search of 057zq goes through**: `f` is 8 or 9, and each set of at most sixteen active rays that contains the other centre has a selection. -/
structure NineCase (x : V → E) (X Y : E) : Prop where
  base : Base x X Y
  size : (off x X Y).card = 8 ∨ (off x X Y).card = 9
  sideX : Side x X Y
  sideY : Side x Y X
  sixteenX : ∀ O ⊆ act x X, (∃ q ∈ O, On x Y q) → O.ncard ≤ 16 → Sel x X (Perp x) O
  sixteenY : ∀ O ⊆ act x Y, (∃ q ∈ O, On x X q) → O.ncard ≤ 16 → Sel x Y (Perp x) O
  leavesX : 16 ≤ (off x X Y).card + (leaves x Y X).card
  leavesY : 16 ≤ (off x X Y).card + (leaves x X Y).card

/-! ### 057zs -/

/-- **The input of the search of 057zr**: exactly ten rays, a contradiction at each centre, and a contradictory set of at most seventeen rays active at `X`. -/
structure SeventeenCase (x : V → E) (X Y : E) (O : Set V) : Prop where
  base : Base x X Y
  size : (off x X Y).card = 10
  sideX : Side x X Y
  sideY : Side x Y X
  active : O ⊆ act x X
  few : O.ncard ≤ 17
  contradiction : ¬Sel x X (Perp x) O

/-- **The case of exactly ten rays** (057zs, sections 1 and 2) as far as it concerns the small family. -/
structure TenCase (x : V → E) (X Y : E) : Prop where
  base : Base x X Y
  size : (off x X Y).card = 10
  sideX : Side x X Y
  sideY : Side x Y X
  /-- (1) of 057zs: `s + e + max(a, b) ≤ 7`. -/
  blocksX : (singles x X Y).card + (common x X Y).card + (pairs x X Y).card ≤ 7
  blocksY : (singles x X Y).card + (common x X Y).card + (pairs x Y X).card ≤ 7
  /-- 057zr: at most seventeen active rays have a selection. -/
  seventeenX : ∀ O ⊆ act x X, O.ncard ≤ 17 → Sel x X (Perp x) O
  seventeenY : ∀ O ⊆ act x Y, O.ncard ≤ 17 → Sel x Y (Perp x) O
  leavesX : 7 ≤ (leaves x Y X).card
  leavesY : 7 ≤ (leaves x X Y).card

/-- The right angle `a b` lies in a context inside `O`. -/
def InContext (x : V → E) (X : E) (O : Set V) (a b : V) : Prop :=
  a ∈ O ∧ b ∈ O ∧ Perp x a b ∧ (X ∈ Submodule.span ℝ {x a, x b} ∨ ∃ d ∈ O, Perp x a d ∧ Perp x b d)

/-- **The input of the search of 057zs** (section 2): in the small family a smallest contradictory set `O` of active rays (the *old* rays), and a smallest set `R` of right angles on it that still gives a
contradiction. -/
structure OldTen (x : V → E) (X Y : E) (O : Set V) (R : V → V → Prop) : Prop where
  ten : TenCase x X Y
  active : O ⊆ act x X
  /-- "Consequently `Y` is old." -/
  centre : ∃ q ∈ O, On x Y q
  eighteen : 18 ≤ O.ncard
  symm : ∀ a b, R a b → R b a
  perp : ∀ a b, R a b → a ∈ O ∧ b ∈ O ∧ Perp x a b
  contexts : ∀ a b, InContext x X O a b → R a b
  at_centre : ∀ a ∈ O, ∀ b ∈ O, On x Y a → Perp x a b → R a b
  contradiction : ¬Sel x X R O
  /-- "Deleting any one old vertex and all incident contexts" permits a selection. -/
  vertex : ∀ w ∈ O, Sel x X R (O \ {w})
  /-- "Removing any one of these extra edges now permits an independent selection." -/
  edge : ∀ a b, R a b → ¬InContext x X O a b → ¬On x Y a → ¬On x Y b → Sel x X (fun u v => R u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)) O
  /-- "Every old leaf has a retained neighbour among the old members of `F`." -/
  leaf : ∀ l ∈ O, l ∈ leaves x Y X → ∃ v ∈ O, v ∈ off x X Y ∧ R l v
  /-- "The active graph has minimum degree two, and every vertex of an active triangle has degree at least three." -/
  degree_two : ∀ w ∈ O, ∃ a b, a ≠ b ∧ R w a ∧ R w b
  degree_three : ∀ w ∈ O, ∀ a ∈ O, ∀ b ∈ O, Perp x w a → Perp x w b → Perp x a b → ∃ d, d ≠ a ∧ d ≠ b ∧ R w d
  /-- `n ∈ {9, 10}`, `17 - n ≤ L ≤ n` and `q ≤ n - L`, `n` and `L` the numbers of old members of `F` and of old leaves, `q` that of the pairs in `F` completed by an old leaf. -/
  size : (O ∩ off x X Y).ncard = 9 ∨ (O ∩ off x X Y).ncard = 10
  many : 17 ≤ (O ∩ off x X Y).ncard + (O ∩ leaves x Y X).ncard
  few : (O ∩ leaves x Y X).ncard + ((pairs x Y X).filter fun s : Finset V => ∀ v ∈ s, v ∈ O).card ≤ (O ∩ off x X Y).ncard

end ElevenOffTwo

namespace ElevenOffTwo

/-! ### The searches, only ever hypotheses -/

/-- **The search of 057zq** (`both_normals.py`; sections 2 to 4): the case `NineCase` has no placement in space.  A statement about families of at most 29 rays.  Not proved here. -/
def SearchNine : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E), ¬NineCase x X Y

/-- **The search of 057zs** (`ten_active.py`, `ten_close.py`; sections 3 to 6): the case `OldTen` has no placement in space.  A statement about families of at most 32 rays.  Not proved here. -/
def SearchTen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E) (O : Set V) (R : V → V → Prop), ¬OldTen x X Y O R

/-- **The search of 057zr** (`common_active.py`; sections 1 to 3): the case `SeventeenCase` has no placement in space.  A statement about families of at most 32 rays.  Not proved here. -/
def SearchSeventeen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E) (O : Set V), ¬SeventeenCase x X Y O

/-- **The theorem of 057zr** (`common_active.py`), word for word: if a finite uncolourable family has exactly ten other rays nonorthogonal to both of two directions, then on every set of at most seventeen
rays active at the first there is a selection.  (The second direction follows by exchanging the two.)  Not proved here. -/
def SeventeenAtTen : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (X Y : E), IsKS x → X ≠ 0 → Y ≠ 0 → (∀ r : ℝ, Y ≠ r • X) → (off x X Y).card = 10 →
  ∀ O ⊆ act x X, O.ncard ≤ 17 → Sel x X (Perp x) O

end ElevenOffTwo
