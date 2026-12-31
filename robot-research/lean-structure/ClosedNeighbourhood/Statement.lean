import OneSide.Statement
import TwoZeros.Statement
import NineRequired.Statement

/-!
# Deleting a ray and all its neighbours: definitions (math-model 058)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (a Kochen-Specker system).  From `BowTies`: `IsRays x` (nonzero
vectors on different lines), `Orth x a b` (a right angle), `IsBase x T` (`T 0`, `T 1`, `T 2` pairwise at right angles),
`IsColouring x A c` (`c` is the set of the 1s among the rays `A`: no two at a right angle, one in every base that
consists of rays of `A`).  From `OneCut`: `RayCritical x` (no colouring, but one after deleting any one ray), `AllZero`,
`AllOne`.  From `OneSide`: `horizontal x v` (the set `H = N(v)`), `active x v` (the set `R`: neither `v` nor in `H`).
From `Cutting`: `bases x` (all bases, as sets of three rays), `through x v` (those that contain `v`).

All right angles and all bases count.  `Wᶜ` is the system without the rays `W`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type}

/-! ### Section 1: what a colouring of the active rays records -/

section one
variable (x : V → E) (v : V)

/-- `S` is a *row*: a colouring of the active rays `R` (a set without a right angle that meets every untouched base). -/
abbrev IsRow (S : Set V) : Prop := IsColouring x (active x v) S

/-- `C_h`: the active neighbours of `h`. -/
def contact (h : V) : Set V := {a | a ∈ active x v ∧ Orth x h a}

/-- `{a, b}` is a member of `M_h`: two active rays that make a base with `h`. -/
structure IsPair (h a b : V) : Prop where
  left : a ∈ active x v
  right : b ∈ active x v
  ab : Orth x a b
  ha : Orth x h a
  hb : Orth x h b

/-- `P`: the horizontal rays `h` with a pair of `M_h` outside `S`.  They must be 1. -/
def mustOne (S : Set V) : Set V := {h | Orth x v h ∧ ∃ a b, IsPair x v h a b ∧ a ∉ S ∧ b ∉ S}

/-- `Q`: the horizontal rays `h` with a member of `S` in `C_h`.  They must be 0. -/
def mustZero (S : Set V) : Set V := {h | Orth x v h ∧ ∃ a ∈ contact x v h, a ∈ S}

/-- The *obstructions* of a row (the list `L` of the text), as sets of horizontal rays:
1. `{h}` with `h` in `P` and in `Q` (letter D);
2. `{h, k}` at a right angle, both in `Q` and not in `P` (letters ZZ);
3. `{h, k}` at a right angle, both in `P` and not in `Q` (letters OO). -/
def obstructions (S : Set V) : Set (Set V) :=
  {l | (∃ h, h ∈ mustOne x v S ∧ h ∈ mustZero x v S ∧ l = {h}) ∨
    (∃ h k, Orth x h k ∧ h ∈ mustZero x v S \ mustOne x v S ∧ k ∈ mustZero x v S \ mustOne x v S ∧ l = {h, k}) ∨
    ∃ h k, Orth x h k ∧ h ∈ mustOne x v S \ mustZero x v S ∧ k ∈ mustOne x v S \ mustZero x v S ∧ l = {h, k}}

/-- The row `S` extends over the system without `W`, with `v = 1`. -/
def ExtendsOne (W S : Set V) : Prop := ∃ c, IsColouring x Wᶜ c ∧ c ∩ active x v = S ∧ v ∈ c

/-- The row `S` extends over the system without `W`, with `v = 0`. -/
def ExtendsZero (W S : Set V) : Prop := ∃ c, IsColouring x Wᶜ c ∧ c ∩ active x v = S ∧ v ∉ c

/-- The horizontal rays without a horizontal neighbour. -/
def unpaired : Set V := {h | Orth x v h ∧ ∀ k, Orth x v k → ¬Orth x h k}

/-- The different joint states `(P, Q)` of the rows. -/
def states : Set (Set V × Set V) := {p | ∃ S, IsRow x v S ∧ p = (mustOne x v S, mustZero x v S)}

end one

/-! ### Section 3: the rays that are left, and their numbers -/

section three
variable (x : V → E)

/-- The bases that consist of rays of `A`. -/
noncomputable def basesIn [Fintype V] (A : Set V) : Finset (Finset V) := by
  classical exact (Cutting.bases x).filter fun t => ∀ a ∈ t, a ∈ A

/-- `r_A(h)`: the number of bases in `A` that contain `h`. -/
noncomputable def multIn [Fintype V] (A : Set V) (h : V) : ℕ := by
  classical exact ((basesIn x A).filter fun t => h ∈ t).card

/-- `d_A(h)`: the number of neighbours of `h` in `A`. -/
noncomputable def degIn (A : Set V) (h : V) : ℕ := {w | w ∈ A ∧ Orth x h w}.ncard

/-- `Y`: the ray `v` and all rays of the bases that avoid `W`. -/
def kept (v : V) (W : Set V) : Set V :=
  {w | w = v ∨ ∃ T : Fin 3 → V, IsBase x T ∧ (∀ i, T i ∉ W) ∧ ∃ i, T i = w}

/-- 037 as a number: a neighbour of a forced one has at most `n - m` neighbours. -/
def OneDegree (m : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (u w : Y), IsRays y → ForcedOne.AlwaysOne y u → Orth y u w →
    (horizontal y w).ncard + m ≤ Fintype.card Y

/-- 051e, last part: a forced 0 that is in a base needs `N` rays. -/
def ZeroInBaseNeeds (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (u a b : Y), IsRays y → (∀ c, IsColouring y Set.univ c → u ∉ c) →
    Orth y u a → Orth y u b → Orth y a b → N ≤ Fintype.card Y

/-- 051g: a colourable set of rays with a forced one, all of whose mates have at most three neighbours, has at least
`N` rays. -/
def LowMatesNeed (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (u : Y), IsRays y → (∃ c, IsColouring y Set.univ c) → ForcedOne.AlwaysOne y u →
    (∀ a b, Orth y u a → Orth y u b → Orth y a b → (horizontal y a).ncard ≤ 3) → N ≤ Fintype.card Y

end three

/-! ### Section 4: a set of horizontal rays that can be deleted together -/

section four
variable (x : V → E) (v : V)

/-- A *marked* ray: a member of an untouched base. -/
def Marked (a : V) : Prop := ∃ T : Fin 3 → V, IsBase x T ∧ (∀ i, T i ∈ active x v) ∧ ∃ i, T i = a

/-- The set `W` of section 4: the unpaired horizontal rays `h` for which `C_h` has no marked member, or two members. -/
def removable : Set V :=
  {h | h ∈ unpaired x v ∧ ((∀ a ∈ contact x v h, ¬Marked x v a) ∨ (contact x v h).ncard = 2)}

variable [Fintype V]

/-- `M_h` as a set of bases: those that contain `h` and not `v`. -/
noncomputable def pairBases (h : V) : Finset (Finset V) := by
  classical exact (Cutting.bases x).filter fun t => h ∈ t ∧ v ∉ t

/-- `b = ∑ |M_h|` over the deleted rays `U`. -/
noncomputable def lostBases (U : Set V) : ℕ := by
  classical exact ∑ h with h ∈ U, (pairBases x v h).card

/-- `c = |U| + ∑ |unmarked members of C_h|` over the deleted rays `U`. -/
noncomputable def lostRays (U : Set V) : ℕ := by
  classical exact U.ncard + ∑ h with h ∈ U, {a | a ∈ contact x v h ∧ ¬Marked x v a}.ncard

/-- `h` *points to* `v`: a private ray (in exactly one base) with exactly three neighbours, and `v` is the neighbour
outside its base. -/
structure PointsTo (h v : V) : Prop where
  priv : (Cutting.through x h).card = 1
  three : (horizontal x h).ncard = 3
  orth : Orth x h v
  extra : ∀ t ∈ Cutting.through x h, v ∉ t

end four

end ClosedNeighbourhood
