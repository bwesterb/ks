import InteriorChoice.Statement
import OrdinaryExtra.Statement
import NoSharedExtra.Statement
import SharedRays.Statement

/-! # Two interiors among seven choices at thirteen bases (math-model 107m): statements

From 107j (`InteriorChoice`): `Choice x S F`: seven independent rays `S` that meet every base except `F`; `old x F`: the bases with an axis, other than `F`; `sides x F`: the bases without an
axis; `interiors x F`: the rays with three nonzero coordinates in `F`; `matesOf x S F`: the rays in a coordinate plane that are neither axes nor in `S`.
From other libraries: `LooseFull.Flat x`: 29 rays without a colouring, exactly thirteen bases, every ray in one or two of them; `bases G`: ALL bases; `mul G v`: the number of bases
through `v`; `bg G`: the graph of the bases, joined if they share a ray; `Full G t`: every ray of `t` is in two bases; `NoFull x`: there is no such base; `sharedMates G v`: the number
`z(v)` of mates of `v` in two bases; `extraDeg G v`: the number of right angles at `v` in no base. -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul)
open CommonMate (Extra extraDeg)
open TwoHighStars (sharedMates)
open OneCut (RayCritical)
open LooseFull (Bas bg Full Flat)
open InternalRays (NoFull)
open InteriorChoice (Choice old sides interiors matesOf)

namespace TwoInteriors

section
variable {V : Type} [Fintype V] (x : V → E)

/-- **Section 1, what the input lists describe**: no member of `S` is interior.  `T` is the number of bases, `q = |old|`, `p` the number of interiors in two bases, `n` the number of all
interiors. -/
structure InputZero (T : ℕ) (S F : Finset V) : Prop where
  crit : RayCritical x
  order : 26 ≤ Fintype.card V ∧ Fintype.card V ≤ 30
  number : (bases (orthGraph x)).card = T
  times : ∀ v, mul (orthGraph x) v = 1 ∨ mul (orthGraph x) v = 2
  choice : Choice x S F
  blockers : ∀ s ∈ S, ∃ a ∈ F, (orthGraph x).Adj a s
  /-- the seven multiplicities have the sum `T - 1` -/
  sum : ∑ s ∈ S, mul (orthGraph x) s = T - 1
  /-- an old pair: one axis `a`, one blocker of `a` and its mate, which is in one base only -/
  pairs : ∀ t ∈ old x F, ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, t = {a, s, m} ∧ (orthGraph x).Adj a s ∧ mul (orthGraph x) m = 1
  /-- a side: one blocker and two interiors -/
  side : ∀ t ∈ sides x F, ∃ s ∈ S, ∃ y ∈ interiors x F, ∃ z ∈ interiors x F, t = {s, y, z} ∧ s ≠ y ∧ s ≠ z ∧ y ≠ z
  /-- both signs occur on sides in each plane -/
  signs : ∀ e f g, F = {e, f, g} → e ≠ f → e ≠ g → f ≠ g → ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ s ∈ S, ∃ t ∈ sides x F, s ∈ t ∧ (orthGraph x).Adj e s ∧ 0 < r * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)
  few : (old x F).card ≤ 3
  /-- `p + q = 2T + 8 - N` -/
  repeated : ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card + (old x F).card + Fintype.card V = 2 * T + 8
  /-- `N = n + 10 + q` -/
  total : Fintype.card V = (interiors x F).card + 10 + (old x F).card
  /-- `n = 2(T - 1 - q) - p` -/
  count : (interiors x F).card + ((interiors x F).filter fun v => mul (orthGraph x) v = 2).card = 2 * (T - 1 - (old x F).card)
  /-- at twelve bases: no extra pair of ordinary rays (066k) -/
  ordinary : T = 12 → ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → ¬Extra (orthGraph x) u v

/-- **A row of the first table**: nothing is left.  (That the records cover all such families is part of the hypothesis.) -/
def RowZero (T : ℕ) : Prop := ∀ {V : Type} [Fintype V] (x : V → E) (S F : Finset V), ¬InputZero x T S F

/-- `D` and the blocker `s` of `e`: in the signs that make `D` positive, `s` is positive: its two nonzero coordinates have the same sign. -/
def Positive (F : Finset V) (D s : V) : Prop := ∀ e f g, F = {e, f, g} → e ≠ f → e ≠ g → f ≠ g → (orthGraph x).Adj e s →
  0 < (⟪x D, x f⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)

/-- The fresh normals: the rays in a coordinate plane that are no axis, not in `S` and in no old pair. -/
noncomputable def fresh (S F : Finset V) : Finset V := (matesOf x S F).filter fun m => ∀ t ∈ old x F, m ∉ t

/-- **Section 2, what the input lists describe**: 29 rays, thirteen bases, six blockers and one interior `D`. -/
structure InputOne (S F : Finset V) (D : V) : Prop where
  crit : RayCritical x
  flat : Flat x
  choice : Choice x S F
  mem : D ∈ S
  interior : D ∈ interiors x F
  blockers : ∀ s ∈ S, s ≠ D → ∃ a ∈ F, (orthGraph x).Adj a s
  /-- "five ordinary choices and two private choices" -/
  five : (S.filter fun s => mul (orthGraph x) s = 2).card = 5 ∧ (S.filter fun s => mul (orthGraph x) s = 1).card = 2
  /-- an old pair: one axis, one blocker of it and its mate -/
  pairs : ∀ t ∈ old x F, ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, s ≠ D ∧ t = {a, s, m} ∧ (orthGraph x).Adj a s
  /-- at most one old pair per plane, at most one at each blocker -/
  apart : ∀ t ∈ old x F, ∀ t' ∈ old x F, t ≠ t' → Disjoint t t'
  /-- a side has a blocker and two interiors, or `D`, a plane normal and an interior, or `D` and two interiors -/
  side : ∀ t ∈ sides x F, ∃ y ∈ interiors x F, y ≠ D ∧ y ∈ t ∧ ((∃ s ∈ S, s ≠ D ∧ ∃ z ∈ interiors x F, z ≠ D ∧ t = {s, y, z} ∧ y ≠ z) ∨
    (∃ m ∈ matesOf x S F, t = {D, m, y}) ∨ ∃ z ∈ interiors x F, z ≠ D ∧ t = {D, y, z} ∧ y ≠ z)
  /-- the normal of a side at `D`: the mate in an old pair with a positive blocker, or fresh; then it is in no other base and `D` is in two bases -/
  link : ∀ t ∈ sides x F, D ∈ t → ∀ m ∈ matesOf x S F, m ∈ t → (∃ a ∈ F, ∃ s ∈ S, s ≠ D ∧ {a, s, m} ∈ old x F ∧ (orthGraph x).Adj a s ∧ Positive x F D s) ∨
    m ∈ fresh x S F ∧ mul (orthGraph x) m = 1 ∧ mul (orthGraph x) D = 2
  /-- at most one side at `D` in each plane -/
  label : ∀ a ∈ F, ∀ m, ∀ m', (orthGraph x).Adj a m → (orthGraph x).Adj a m' → (orthGraph x).Adj D m → (orthGraph x).Adj D m' → m = m'
  /-- every plane has a positive blocker with a side -/
  signs : ∀ a ∈ F, ∃ s ∈ S, s ≠ D ∧ (orthGraph x).Adj a s ∧ Positive x F D s ∧ ∃ t ∈ sides x F, s ∈ t
  /-- **the missing-sign test**: if the plane of `e` has only positive blockers and no side at `D`, then some triple of interiors at `D` avoids the octant that differs from that of `D` at `f` -/
  octant : ∀ e f g, F = {e, f, g} → e ≠ f → e ≠ g → f ≠ g → (∀ s ∈ S, (orthGraph x).Adj e s → Positive x F D s) → (∀ t ∈ sides x F, D ∈ t → ∀ m ∈ t, ¬(orthGraph x).Adj e m) →
    ∃ t ∈ bases (orthGraph x), D ∈ t ∧ (∀ v ∈ t, v ∈ interiors x F) ∧
      ∀ v ∈ t, ¬((⟪x D, x e⟫_ℝ * ⟪x D, x f⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) < 0 ∧ 0 < (⟪x D, x e⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ))
  /-- **the test at a sole blocker** `C` of `a`: in some side at `C` both other rays are at a right angle to other members of `S` -/
  sole : ∀ a ∈ F, ∀ C ∈ S, (∀ s ∈ S, (orthGraph x).Adj a s → s = C) → ∃ t ∈ sides x F, C ∈ t ∧ ∀ v ∈ t, v ≠ C → ∃ s ∈ S, s ≠ C ∧ (orthGraph x).Adj s v
  few : (old x F).card ≤ 3
  rows : (sides x F).card + (old x F).card = 12
  /-- `n = 29 - 9 - q - f`, `n ≥ 15` -/
  total : (interiors x F).card + 9 + (old x F).card + (fresh x S F).card = 29
  fifteen : 15 ≤ (interiors x F).card

/-- **Without a full base**: at most two old pairs, each with an ordinary blocker and a mate in no other base; so no mate is in a side at `D`. -/
structure Without (S F : Finset V) (D : V) : Prop where
  input : InputOne x S F D
  no_full : NoFull x
  two : (old x F).card ≤ 2
  pair : ∀ t ∈ old x F, ∀ s ∈ S, s ∈ t → mul (orthGraph x) s = 2
  mate : ∀ t ∈ old x F, ∀ m ∈ matesOf x S F, m ∈ t → mul (orthGraph x) m = 1

/-- **With a full base**: at most two isolated bases, two pendant neighbours at every full base, no two full bases joined; two extra neighbours at `z = 0`; the bound of 094f. -/
structure With (S F : Finset V) (D : V) : Prop where
  input : InputOne x S F D
  full : ∃ t ∈ bases (orthGraph x), Full (orthGraph x) t
  loose : ((bases (orthGraph x)).filter fun t => LooseFull.Loose (orthGraph x) t).card ≤ 2
  pendants : ∀ P : Bas (orthGraph x), Full (orthGraph x) P.1 → 2 ≤ (Finset.univ.filter fun B => (bg (orthGraph x)).Adj P B ∧ (bg (orthGraph x)).degree B = 1).card
  disjoint : ∀ A ∈ bases (orthGraph x), ∀ B ∈ bases (orthGraph x), A ≠ B → Full (orthGraph x) A → Full (orthGraph x) B → Disjoint A B
  reserve : ∀ v, mul (orthGraph x) v = 2 → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v
  mates : ∀ u v, mul (orthGraph x) u = 2 → mul (orthGraph x) v = 2 → Extra (orthGraph x) u v →
    sharedMates (orthGraph x) u ≤ 2 ∧ sharedMates (orthGraph x) v ≤ 2 ∧ sharedMates (orthGraph x) u + sharedMates (orthGraph x) v ≤ 3

end

/-- **The runs**: the four rows of section 1 and the two of section 2; nothing is left.  (That the records cover all such families is part of the hypothesis.) -/
structure Runs : Prop where
  r12 : RowZero 12
  r13 : RowZero 13
  r14 : RowZero 14
  r15 : RowZero 15
  absent : ∀ {V : Type} [Fintype V] (x : V → E) (S F : Finset V) (D : V), ¬Without x S F D
  present : ∀ {V : Type} [Fintype V] (x : V → E) (S F : Finset V) (D : V), ¬With x S F D

/-! ### Hypotheses: earlier results -/

/-- **097b**: six independent rays that meet all bases except `F` have an interior member, through 30 rays. -/
def SixInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ S F, SlidingBasis.Choice (orthGraph x) S F → ∃ s ∈ S, ∀ a ∈ F, ¬(orthGraph x).Adj a s

/-- **056x**: at least twelve bases through 30 rays. -/
def TwelveBases : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → 12 ≤ (bases (orthGraph x)).card

/-- **066k**: at twelve bases, through 30 rays, rays in two bases each are at a right angle only in a common base. -/
def NoOrdinary : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → (bases (orthGraph x)).card = 12 →
  ∀ u v, 2 ≤ mul (orthGraph x) u → 2 ≤ mul (orthGraph x) v → ¬Extra (orthGraph x) u v

/-- What section 1 uses: 064zzh, 097b, 048f, 056x, 066k. -/
structure CitedZero : Prop where
  five : SharedRays.FiveMissTwo
  six : SixInterior
  least : SlidingBasis.AtLeast26
  twelve : TwelveBases
  ordinary : NoOrdinary

/-- What section 2 uses besides: 087g, 094g section 3 (three odd components), 094, 094b, 094e, 094f, and 094g section 1 (two extra neighbours at `z = 0`). -/
structure CitedOne : Prop where
  thirteen : LooseFull.ThirteenBases
  odd : NoSharedExtra.ThreeOdd
  loose : LooseFull.AtMostTwoLoose
  disjoint : LooseFull.FullDisjoint
  pendants : SlidingBasis.TwoPendants
  mates : OrdinaryExtra.FewMates
  reserve : ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ v, mul (orthGraph x) v = 2 → sharedMates (orthGraph x) v = 0 → 2 ≤ extraDeg (orthGraph x) v

/-! ### The theorems -/

/-- **The first statement of 107m**: through 30 rays, no ray in more than two bases: some member of `S` is interior. -/
def OneInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → (∀ v, mul (orthGraph x) v ≤ 2) → ∀ S F, Choice x S F → ∃ s ∈ S, s ∈ interiors x F

/-- **The second statement of 107m**: 29 rays, thirteen bases that cover every ray: at least two members of `S` are interior. -/
def TwoInterior : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ S F, Choice x S F → 2 ≤ (S.filter fun s => s ∈ interiors x F).card

/-- **"At least one of the axes of `F` has just one blocker in `S`."** -/
def SoleBlocker : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Flat x → ∀ S F, Choice x S F → ∃ a ∈ F, ∃! s, s ∈ S ∧ (orthGraph x).Adj a s

end TwoInteriors
