import MissThree.Main
import TenAway.Statement
import SixUntouched.Statement
import TwelveThroughThirty.Statement

/-!
# Nine bases off a frame: definitions (math-model 092, 092b, 092c, 098)

Only definitions: the theorems are in `Main.lean` and `Thirteen.lean`.

From other libraries: `E` (Euclidean 3-space); `OneCut.RayCritical x`: nonzero vectors `x v` on different lines without a colouring (`IsKS x`), and without
any single ray there is a colouring; `orthGraph x`: the graph of ALL right angles; `bases G`: ALL its triangles; `mul G v`: the number `r(v)` of bases through
`v`; `Together G v w`: a common base; `extraDeg G v`: the number of extra neighbours (at a right angle, in no common base); `sharedMates G v`: the number of
mates of `v` in two or more bases.
-/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together)
open CommonMate (extraDeg Extra)
open TwoHighStars (sharedMates Interiors)
open OneCut (RayCritical)

namespace NineOff

/-- `T`: the number of bases. -/
noncomputable def numB {V : Type} [Fintype V] (x : V → E) : ℕ := (bases (orthGraph x)).card

/-- `v` lies on an axis of the frame `e`. -/
def OnAxis {V : Type} (x : V → E) (e : Fin 3 → E) (v : V) : Prop := ∃ i, ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ = 0

/-- The bases that avoid the frame `e`: none of their rays lies on an axis.  The axes need not be rays of the family. -/
noncomputable def avoid {V : Type} [Fintype V] (x : V → E) (e : Fin 3 → E) : Finset (Finset V) :=
  (bases (orthGraph x)).filter fun t => ∀ v ∈ t, ¬OnAxis x e v

/-! ### 1. Earlier results: only ever hypotheses -/

/-- **057zj**: through thirty rays at least eight bases avoid any orthogonal frame. -/
def EightOff : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ e : Fin 3 → E, Orthonormal ℝ e → 8 ≤ (avoid x e).card

/-- **057zk**: `r(x) + r(y) ≤ T - 7` for two different rays. -/
def TwoRays : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ v w, v ≠ w → mul (orthGraph x) v + mul (orthGraph x) w + 7 ≤ numB x

/-- **091m, parts 2 and 3**: if at most ten bases miss `X`, then the degree of `X` is at most `N - 21`, provided at most four of them contain a neighbour of `X`;
and at least `24 + 2r - N` mates of `X` are in a second base. -/
def ForcedZero : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ X, numB x ≤ mul (orthGraph x) X + 10 →
    (((bases (orthGraph x)).filter fun t => X ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj X h).card ≤ 4 → (orthGraph x).degree X + 21 ≤ Fintype.card V) ∧
    24 + 2 * mul (orthGraph x) X ≤ Fintype.card V + sharedMates (orthGraph x) X

/-- **066j**: 29 rays, all in bases, exactly twelve bases: an extra pair has a member in one base only. -/
def NoOrdinaryExtra : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V = 29 → numB x = 12 → (∀ v, 1 ≤ mul (orthGraph x) v) →
    ∀ v w, Extra (orthGraph x) v w → mul (orthGraph x) v = 1 ∨ mul (orthGraph x) w = 1

/-- **089**: through 25 rays with at most ten bases any specified ray can have the colour 0. -/
def PrescribedZero : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), BowTies.IsRays x → Fintype.card V ≤ 25 → numB x ≤ 10 → ∀ v,
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj u w) ∧ (∀ t ∈ bases (orthGraph x), ∃ a ∈ t, a ∈ c) ∧ v ∉ c

/-- The cited theorems. -/
structure Cited : Prop where
  /-- 057zj -/
  eight : EightOff
  /-- 056ay -/
  ten : TenAway.RuleOfTen
  /-- 047f -/
  interiors : Interiors 15
  /-- 056x -/
  twelve : TwelveThroughThirty.TwelveBases
  /-- 057zh -/
  plane : SixUntouched.EveryPlane
  /-- 091m -/
  zero : ForcedZero

/-! ### 2. The searches -/

/-- **A run with a present frame**, key `abcN`: no critical family of `N` rays with `T` bases has a base with the multiplicities `a, b, c`, if exactly eight bases
avoid this base. -/
def NoFrame (N T a b c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = N → numB x = T → ∀ u v w, {u, v, w} ∈ bases (orthGraph x) →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → mul (orthGraph x) w = c →
    ((bases (orthGraph x)).filter fun t => Disjoint t {u, v, w}).card = 8 → False

/-- The same with the data that 092, section 1 gives: every axis has just its `2r` mates as neighbours. -/
def NoFullFrame (N T a b c : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = N → numB x = T → ∀ u v w, {u, v, w} ∈ bases (orthGraph x) →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → mul (orthGraph x) w = c →
    ((bases (orthGraph x)).filter fun t => Disjoint t {u, v, w}).card = 8 →
    (∀ s ∈ ({u, v, w} : Finset V), (orthGraph x).degree s = 2 * mul (orthGraph x) s) → False

/-- **A run with an absent third axis**, key `ab0N`: no extra pair with the multiplicities `a, b`, if exactly eight bases avoid it. -/
def NoExtra (N T a b : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = N → numB x = T → ∀ u v, Extra (orthGraph x) u v →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → ((bases (orthGraph x)).filter fun t => u ∉ t ∧ v ∉ t).card = 8 → False

/-- **The two runs of 092**: keys 43230 and 33330. -/
structure Runs092 : Prop where
  r432 : NoFullFrame 30 15 4 3 2
  r333 : NoFullFrame 30 15 3 3 3

/-- **The six runs of 092b**. -/
structure Runs092b : Prop where
  r331 : ∀ N, 27 ≤ N → N ≤ 30 → NoFrame N 13 3 3 1
  r431 : ∀ N, 29 ≤ N → N ≤ 30 → NoFrame N 14 4 3 1

/-- **The runs of 092c** (the key 42029 is not needed). -/
structure Runs092c : Prop where
  r220 : ∀ N, 26 ≤ N → N ≤ 28 → NoExtra N 12 2 2
  r320 : ∀ N, 28 ≤ N → N ≤ 29 → NoExtra N 13 3 2
  r420 : NoExtra 30 14 4 2
  r330 : ∀ N, 29 ≤ N → N ≤ 30 → NoExtra N 14 3 3

/-! ### 3. Thirteen bases and three threefold rays (098) -/

/-- The rays in three bases. -/
noncomputable def high {V : Type} [Fintype V] (x : V → E) : Finset V := Finset.univ.filter fun v => mul (orthGraph x) v = 3

/-- The rays in two bases. -/
noncomputable def ordinary {V : Type} [Fintype V] (x : V → E) : Finset V := Finset.univ.filter fun v => mul (orthGraph x) v = 2

/-- The high mates of `v`. -/
noncomputable def highMates {V : Type} [Fintype V] (x : V → E) (v : V) : Finset V := (high x).filter fun h => (orthGraph x).Adj h v ∧ Together (orthGraph x) h v

/-- **The families of 098**: thirteen bases, three rays in three bases, no two of them at a right angle, every other ray in one or two bases, every ray in two
bases at a right angle to one of the three, and the bounds of section 1. -/
structure Three {V : Type} [Fintype V] (x : V → E) : Prop where
  crit : RayCritical x
  order : Fintype.card V ≤ 30
  thirteen : numB x = 13
  le_three : ∀ v, mul (orthGraph x) v ≤ 3
  three : (high x).card = 3
  apart : ∀ v ∈ high x, ∀ w ∈ high x, ¬(orthGraph x).Adj v w
  dominated : ∀ v ∈ ordinary x, ∃ h ∈ high x, (orthGraph x).Adj h v
  count : (ordinary x).card + Fintype.card V = 33
  least : 27 ≤ Fintype.card V
  extra : ∀ h ∈ high x, extraDeg (orthGraph x) h + 27 ≤ Fintype.card V
  shared : ∀ h ∈ high x, 30 ≤ Fintype.card V + sharedMates (orthGraph x) h
  spread : ∀ h ∈ high x, 2 ≤ sharedMates (orthGraph x) h + extraDeg (orthGraph x) h

/-- **The run 32030**: thirty rays, no extra pair of a high and an ordinary ray. -/
def Run320 : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Three x → Fintype.card V = 30 → ∀ u v, Extra (orthGraph x) u v → mul (orthGraph x) u = 3 → mul (orthGraph x) v = 2 →
    ((bases (orthGraph x)).filter fun t => u ∉ t ∧ v ∉ t).card = 8 → False

/-- Every ordinary ray has a high mate, and is no extra neighbour of a high ray. -/
def Linked {V : Type} [Fintype V] (x : V → E) : Prop :=
  (∀ v ∈ ordinary x, 1 ≤ (highMates x v).card) ∧ ∀ h ∈ high x, ∀ v ∈ ordinary x, ¬Extra (orthGraph x) h v

/-- **The runs 322N**: a base with the multiplicities 3, 2, 2 whose high ray has the most ordinary mates among all such bases. -/
def Run322 (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Three x → Fintype.card V = N → Linked x → ∀ u v w, {u, v, w} ∈ bases (orthGraph x) →
    mul (orthGraph x) u = 3 → mul (orthGraph x) v = 2 → mul (orthGraph x) w = 2 →
    (∀ u' v' w', {u', v', w'} ∈ bases (orthGraph x) → mul (orthGraph x) u' = 3 → mul (orthGraph x) v' = 2 → mul (orthGraph x) w' = 2 →
      sharedMates (orthGraph x) u' ≤ sharedMates (orthGraph x) u) → False

/-- **The runs 321N**: no base 3, 2, 2; a base 3, 2, 1 whose ordinary ray has two high mates if there is such a ray, and whose high ray has the most ordinary
mates among the bases of this kind; if no ordinary ray has two high mates, the high ray has at least a third of all ordinary rays as mates. -/
def Run321 (N : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), Three x → Fintype.card V = N → Linked x →
    (∀ u v w, {u, v, w} ∈ bases (orthGraph x) → mul (orthGraph x) u = 3 → mul (orthGraph x) v = 2 → mul (orthGraph x) w = 2 → False) →
    ∀ u v w, {u, v, w} ∈ bases (orthGraph x) → mul (orthGraph x) u = 3 → mul (orthGraph x) v = 2 → mul (orthGraph x) w = 1 →
    ((∃ v' ∈ ordinary x, 2 ≤ (highMates x v').card) → 2 ≤ (highMates x v).card) →
    (∀ u' v' w', {u', v', w'} ∈ bases (orthGraph x) → mul (orthGraph x) u' = 3 → mul (orthGraph x) v' = 2 → mul (orthGraph x) w' = 1 →
      (2 ≤ (highMates x v).card → 2 ≤ (highMates x v').card) → sharedMates (orthGraph x) u' ≤ sharedMates (orthGraph x) u) →
    ((∀ v' ∈ ordinary x, (highMates x v').card ≤ 1) → 33 ≤ N + 3 * sharedMates (orthGraph x) u) → False

/-- **The nine runs of 098.** -/
structure Runs098 : Prop where
  r320 : Run320
  r322 : ∀ N, 27 ≤ N → N ≤ 30 → Run322 N
  r321 : ∀ N, 27 ≤ N → N ≤ 30 → Run321 N

end NineOff
