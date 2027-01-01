import FiveShared.Basics
import ClosedNeighbourhood.Examples
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Two exceptional bases, and bases through one supported position: definitions, named inputs, statements (math-model 049zza, 049zzc)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  A ray is a point of the projective plane (`Ray`), a family is a finite set of rays.  From other libraries: `E` (Euclidean 3-space); `Orth x a b`: a right
angle; `IsColouring x X c`: `c` is the set of the ones among the rays `X`: no two at a right angle, one in every base that consists of rays of `X`; `BalancedCuts.Base x a b c`: a base; `vec p`: the vector with the whole coordinates `p`;
`dot`: the scalar product of whole vectors; `ck i`, `z i`: the 31 rays of Conway and Kochen and their coordinates.  The thirteen Yu–Oh rays are taken in their usual coordinates; for a family with an orthogonal copy of them turn the family.
-/

open TriangleRules BowTies BalancedCuts
open Exchange.Examples (vec dot ck z)

namespace ExceptionalBases

open Classical

noncomputable section

/-- A line through the origin. -/
abbrev Ray := Projectivization ℝ E

/-- A vector on the line. -/
def ray (v : Ray) : E := v.rep

/-- The ray `v` has the coordinates `p`, up to a factor. -/
def At (v : Ray) (p : ℤ × ℤ × ℤ) : Prop := ∃ c : ℝ, c ≠ 0 ∧ ray v = c • vec p

def Rational (v : Ray) : Prop := ∃ p, At v p

/-- The thirteen rays of Yu and Oh. -/
def yuList : List (ℤ × ℤ × ℤ) := [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0), (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]

/-- With the twelve terminal completions. -/
def oldList : List (ℤ × ℤ × ℤ) := yuList ++ [(1, 1, 2), (1, -1, 2), (-1, 1, 2), (1, 1, -2), (1, 2, 1), (1, 2, -1), (-1, 2, 1), (1, -2, 1), (2, 1, 1), (2, 1, -1), (2, -1, 1), (-2, 1, 1)]

/-- The ray with the coordinates `p`. -/
def point (p : ℤ × ℤ × ℤ) : Ray := if h : vec p ≠ 0 then Projectivization.mk ℝ (vec p) h else Classical.arbitrary Ray

/-- **`Y`**: the thirteen rays.  **`Z`**: the 25 rays, `Y` with the twelve terminal completions. -/
def Y : Finset Ray := yuList.toFinset.image point
def Z : Finset Ray := oldList.toFinset.image point

/-- The family `X` has no colouring. -/
def Uncol (X : Finset Ray) : Prop := ¬∃ c, IsColouring ray X c

/-- **`P = X ∩ Z`**, and the other rays of `X`. -/
def old (X : Finset Ray) : Finset Ray := X ∩ Z
def new (X : Finset Ray) : Finset Ray := X \ Z

/-- **`X` is the system of Conway and Kochen**, up to an orthogonal map. -/
def IsCK (X : Finset Ray) : Prop := ∃ (U : E ≃ₗᵢ[ℝ] E) (σ : Fin 31 → Ray), Function.Injective σ ∧ X = Finset.univ.image σ ∧ ∀ i, ∃ c : ℝ, c ≠ 0 ∧ ray (σ i) = c • U (ck i)

/-- **The families of both texts.** -/
structure Family (X : Finset Ray) : Prop where
  yu : Y ⊆ X
  card : X.card ≤ 31
  outside : (new X).card ≤ 14
  uncol : Uncol X
  notCK : ¬IsCK X

/-- **Generation** from `S` within `X`: a ray of `X` at a right angle to two rays already present. -/
inductive Gen (X S : Finset Ray) : Ray → Prop
  | base {v : Ray} : v ∈ S → Gen X S v
  | step {v a b : Ray} : v ∈ X → a ≠ b → Gen X S a → Gen X S b → Orth ray v a → Orth ray v b → Gen X S v

/-- `v` is in the closure **`Q`** of `P` within `X`. -/
def Closed (X : Finset Ray) (v : Ray) : Prop := Gen X (old X) v

/-- `v` is at a right angle to a ray of `P`. -/
def Supported (X : Finset Ray) (v : Ray) : Prop := ∃ p ∈ old X, Orth ray v p

/-- `t` is a base. -/
def IsBasis (t : Finset Ray) : Prop := ∃ a b c, Base ray a b c ∧ t = {a, b, c}

/-- **An exceptional base**: in `Q`, disjoint from `P`, and some member has no neighbour in `P`. -/
structure Exceptional (X t : Finset Ray) : Prop where
  basis : IsBasis t
  closed : ∀ v ∈ t, Closed X v
  new : ∀ v ∈ t, v ∉ Z
  bare : ∃ v ∈ t, ¬Supported X v

/-! ### The results of other notes, only ever hypotheses -/

/-- The nineteen positions of 049q. -/
def labels : Fin 19 → Fin 31 := ![0, 2, 3, 4, 9, 10, 11, 14, 15, 16, 19, 20, 21, 23, 24, 25, 26, 27, 28]

/-- `X` has nineteen rays with at least the right angles of these positions. -/
def Nineteen (X : Finset Ray) : Prop := ∃ p : Fin 19 → Ray, Function.Injective p ∧ (∀ i, p i ∈ X) ∧ ∀ i j, dot (z (labels i)) (z (labels j)) = 0 → Orth ray (p i) (p j)

/-- **049q**: with these nineteen positions at most 31 rays without a colouring are the system of Conway and Kochen. -/
def NineteenFixed : Prop := ∀ X, Uncol X → X.card ≤ 31 → Nineteen X → IsCK X

/-- **The last base** of 049zn: the rays of `X` outside `Q` are one base `H`; its members have different supports in `Q`, which every colouring of `Q` selects. -/
structure Last (X H : Finset Ray) : Prop where
  basis : IsBasis H
  sub : H ⊆ X
  mem : ∀ v ∈ X, v ∈ H ↔ ¬Closed X v
  supports : ∃ s : Ray → Ray, Set.InjOn s H ∧ ∀ h ∈ H, s h ∈ X ∧ Closed X (s h) ∧ Orth ray h (s h) ∧ ∀ c, IsColouring ray (X.filter fun v => Closed X v) c → s h ∈ c

/-- Every ray outside `P` is needed. -/
def Essential (X : Finset Ray) : Prop := ∀ v ∈ new X, ∃ c, IsColouring ray (X.erase v) c

/-- **049zn**, for a family in which every ray outside `P` is needed: at least ten generated rays outside `P`, all on bases of `Q`; and `X` is generated, but for at most one last base. -/
def TenActive : Prop := ∀ X, Family X → Essential X → 10 ≤ ((new X).filter fun v => Closed X v).card ∧ (∀ v ∈ new X, Closed X v → ∃ t, IsBasis t ∧ v ∈ t ∧ ∀ w ∈ t, Closed X w) ∧ ((∀ v ∈ X, Closed X v) ∨ ∃ H, Last X H)

/-- **049zr**: there is an exceptional base. -/
def OneExceptional : Prop := ∀ X, Family X → ∃ t, Exceptional X t

/-- **049zy** (with 049zv, 049zx): if there is only one, none of its three members has a neighbour in `P`. -/
def AllBare : Prop := ∀ X, Family X → ∀ T, Exceptional X T → (∀ t, Exceptional X t → t = T) → ∀ v ∈ T, ¬Supported X v

/-! ### What the program of 049zza looks for -/

/-- Common to both modes: the thirteen rays and rational positions, not the nineteen of 049q; a base `T` outside `Z`; all other bases outside `Z` are supported at each slot; every new position is on a base. -/
structure Core (W T : Finset Ray) : Prop where
  yu : Y ⊆ W
  rational : ∀ v ∈ W, Rational v
  noNineteen : ¬Nineteen W
  basis : IsBasis T
  sub : T ⊆ new W
  others : ∀ t, IsBasis t → t ⊆ new W → t ≠ T → ∀ v ∈ t, Supported W v
  onBase : ∀ v ∈ new W, ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ W

/-- **`B`**: the ordinary positions with a neighbour in `T`. -/
def contacts (W T : Finset Ray) : Finset Ray := (new W \ T).filter fun v => ∃ t ∈ T, Orth ray v t

/-- Section 2: each has one neighbour in `T`, no two are at a right angle, and there are at least `m`. -/
structure Contacts (W T : Finset Ray) (m : ℕ) : Prop where
  once : ∀ v ∈ contacts W T, ∀ t ∈ T, ∀ t' ∈ T, Orth ray v t → Orth ray v t' → t = t'
  independent : ∀ v ∈ contacts W T, ∀ w ∈ contacts W T, ¬Orth ray v w
  enough : m ≤ (contacts W T).card

/-- **`L`**: the union of the bases outside `Z` other than `T`. -/
def basesUnion (W T : Finset Ray) : Finset Ray := (new W).filter fun v => ∃ t, IsBasis t ∧ t ⊆ new W ∧ t ≠ T ∧ v ∈ t

/-- At least three right angles. -/
def Degree (W : Finset Ray) : Prop := ∀ v ∈ new W, ¬∃ a b, ∀ w ∈ W, Orth ray v w → w = a ∨ w = b

/-- **Full mode**: 31 rays, `18 - c` of them new with `4 ≤ c ≤ 8`, no colouring; all new positions of degree at least three and generated from `P ∪ L`; no slot of `T` has an old neighbour; at least four contacts. -/
structure FullListed (W T : Finset Ray) : Prop extends Core W T where
  uncol : Uncol W
  card : W.card = 31
  size : 10 ≤ (new W).card ∧ (new W).card ≤ 14
  degree : Degree W
  generated : ∀ v ∈ W, Gen W (old W ∪ basesUnion W T) v
  bare : ∀ v ∈ T, ¬Supported W v
  touch : Contacts W T 4

/-- **Forced mode**, before the distinction by the slots of `T`: 28 rays, ten or eleven of them new, generated from `P`; three different rays are selected in every colouring, and some old ray in none. -/
structure ForcedCore (W T : Finset Ray) (s : Fin 3 → Ray) : Prop extends Core W T where
  card : W.card = 28
  size : 10 ≤ (new W).card ∧ (new W).card ≤ 11
  generated : ∀ v ∈ W, Closed W v
  injective : Function.Injective s
  mem : ∀ i, s i ∈ W
  forced : ∀ i c, IsColouring ray W c → s i ∈ c
  missing : ∃ n ∈ old W, ∀ c, IsColouring ray W c → n ∉ c

/-- **The search of 049zza, full mode** (`yu_empty_basis.py walk`): every list has a colouring. -/
def FullTest : Prop := ∀ W T, ¬FullListed W T

/-- **The search of 049zza, forced mode** (`yu_empty_basis.py forced`): no list keeps three common selections. -/
def ForcedTest : Prop := ∀ W T s, ForcedCore W T s → (∀ v ∈ T, ¬Supported W v) → ¬Contacts W T 3

/-- **The tests with three forced selections of 049zr, 049zt, 049zv and 049zy**, as 049zza uses them: the same if some slot of `T` has an old neighbour. -/
def EarlierForced : Prop := ∀ W T s, ForcedCore W T s → ¬∃ v ∈ T, Supported W v

/-- **What 049zza uses and is not proved here.** -/
structure Inputs : Prop where
  nineteen : NineteenFixed
  ten : TenActive
  one : OneExceptional
  bare : AllBare
  earlier : EarlierForced
  full : FullTest
  forced : ForcedTest

/-! ### What the program of 049zzc looks for -/

/-- The union of the bases outside `Z` with a support at each slot. -/
def firm (W : Finset Ray) : Finset Ray := (new W).filter fun v => ∃ t, IsBasis t ∧ t ⊆ new W ∧ (∀ w ∈ t, Supported W w) ∧ v ∈ t

/-- **The lists of 049zzc**: 31 rays without a colouring, and a supported new position `z` such that all bases outside `Z` with an unsupported slot pass through `z`. -/
structure StarListed (W : Finset Ray) (z : Ray) : Prop where
  yu : Y ⊆ W
  rational : ∀ v ∈ W, Rational v
  noNineteen : ¬Nineteen W
  uncol : Uncol W
  card : W.card = 31
  size : 10 ≤ (new W).card ∧ (new W).card ≤ 14
  onBase : ∀ v ∈ new W, ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ W
  degree : Degree W
  centre : z ∈ new W ∧ Supported W z
  /-- every unsupported position is at a right angle to `z` and on exactly one base, which passes through `z` -/
  star : ∀ v ∈ new W, ¬Supported W v → Orth ray v z ∧ ∃ t, IsBasis t ∧ t ⊆ new W ∧ v ∈ t ∧ z ∈ t ∧ ∀ t', IsBasis t' → t' ⊆ W → v ∈ t' → t' = t
  two : ∃ u ∈ new W, ∃ v ∈ new W, u ≠ v ∧ ¬Supported W u ∧ ¬Supported W v
  /-- every other supported position outside the union `L` of the firm bases is on a base through `z` or on a mixed base -/
  ordinary : ∀ v ∈ new W, Supported W v → v ∉ firm W → ∃ t, IsBasis t ∧ v ∈ t ∧ t ⊆ W ∧ (z ∈ t ∧ t ⊆ new W ∨ ∃ p ∈ t, p ∈ Z)
  generated : ∀ v ∈ W, Gen W (old W ∪ firm W) v
  /-- some position has two supports -/
  first : ∃ v ∈ new W, ∃ p ∈ old W, ∃ q ∈ old W, p ≠ q ∧ Orth ray v p ∧ Orth ray v q

/-- **The search of 049zzc** (`yu_common_star.py`): every list has a colouring. -/
def StarTest : Prop := ∀ W z, ¬StarListed W z

/-! ### The statements -/

/-- **049zza**: at least two different exceptional bases, and all their rays are rational. -/
def TwoExceptional : Prop := ∀ X, Family X → ∃ t t', t ≠ t' ∧ Exceptional X t ∧ Exceptional X t' ∧ ∀ v, v ∈ t ∨ v ∈ t' → Rational v

/-- **049zzc**: if all exceptional bases pass through one supported position, then `X - Q` contains a base. -/
def SupportedCentre : Prop := ∀ X, Family X → ∀ z, Supported X z → (∀ t, Exceptional X t → z ∈ t) → ∃ t, IsBasis t ∧ t ⊆ X ∧ ∀ v ∈ t, ¬Closed X v

/-- **049zzc, the case `X = Q`**: no supported position is in all exceptional bases. -/
def NoCentre : Prop := ∀ X, Family X → (∀ v ∈ X, Closed X v) → ¬∃ z, Supported X z ∧ ∀ t, Exceptional X t → z ∈ t

end

end ExceptionalBases
