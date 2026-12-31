import EvenBases.Statement

/-!
# The rank of the bases over F₃ and over ℝ: definitions (057zzav, 057zzaw)

Definitions only.  From `EvenBases` (M413): `mult T v`, the number of members of `T` that contain `v`; `used T`, the rays in some member; `orthGraph x`, all right angles
between the rays `x v`; `RealRays x`: nonzero vectors on different lines.  `T` is always a finite list of different bases, not necessarily all of them.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V]

/-- Entry `v` of the sum of the rows of `T` with coefficients `c`. -/
def rel {R : Type*} [AddCommMonoid R] (T : Finset (Finset V)) (c : Finset V → R) (v : V) : R := ∑ t ∈ T.filter (fun t => v ∈ t), c t

/-- The rows of `T` are linearly independent over `R`. -/
def Indep (R : Type*) [AddCommMonoid R] (T : Finset (Finset V)) : Prop := ∀ c : Finset V → R, (∀ v, rel T c v = 0) → ∀ t ∈ T, c t = 0

/-- The row of a triple. -/
def row (R : Type*) [Zero R] [One R] (t : Finset V) : V → R := fun v => if v ∈ t then 1 else 0

/-- **The rank** of the incidence matrix of `T` over the field `R`: the dimension of the space spanned by the rows. -/
noncomputable def rowRank (R : Type*) [Field R] (T : Finset (Finset V)) : ℕ := Module.finrank R (Submodule.span R (row R '' (T : Set (Finset V))))

/-- All members of `T` are bases of the rays `x`. -/
def Bases (x : V → E) (T : Finset (Finset V)) : Prop := ∀ t ∈ T, (orthGraph x).IsNClique 3 t

/-- The other rays of the bases of `T` through `v`. -/
def mate (T : Finset (Finset V)) (v : V) : Finset V := (T.filter fun t => v ∈ t).biUnion fun t => t.erase v

/-- `s(v) = r(v) - μ`; in the text mostly `μ = 2`. -/
def exc (μ : ℕ) (T : Finset (Finset V)) (v : V) : ℕ := mult T v - μ

/-- `d(v)`: the sum of `s` over the mates of `v`. -/
def dsum (μ : ℕ) (T : Finset (Finset V)) (v : V) : ℕ := ∑ y ∈ mate T v, exc μ T y

/-- `E`, the sum of `s`. -/
def total (μ : ℕ) (T : Finset (Finset V)) : ℕ := ∑ v ∈ used T, exc μ T v

/-- `A`: the sum of `s(p) s(q)` over the unordered pairs `p, q` in a common base (over ordered pairs, halved). -/
noncomputable def pairSum (μ : ℕ) (T : Finset (Finset V)) : ℝ := (∑ t ∈ T, ∑ p ∈ t.offDiag, (exc μ T p.1 * exc μ T p.2 : ℝ)) / 2

/-- **A frame identity**: `Σ f(v) P_v = a I`, `P_v` the orthogonal projector on the line of `x v` (as an equation between bilinear forms). -/
def FrameIdentity (x : V → E) (S : Finset V) (f : V → ℝ) (a : ℝ) : Prop := ∀ w w' : E, ∑ v ∈ S, f v * (⟪w, x v⟫_ℝ * ⟪x v, w'⟫_ℝ / ‖x v‖ ^ 2) = a * ⟪w, w'⟫_ℝ

/-- `v` is a sum of at most three rows, with signs, of geometric bases (three mutually perpendicular rays) of the rays that `T` uses; the bases need not be in `T`. -/
def SignedSum (x : V → E) (T : Finset (Finset V)) (v : V → ℤ) : Prop := ∃ L : List (ℤ × Finset V), L.length ≤ 3 ∧
  (∀ p ∈ L, (p.1 = 1 ∨ p.1 = -1) ∧ p.2 ⊆ used T ∧ (orthGraph x).IsNClique 3 p.2) ∧ ∀ w, v w = (L.map fun p => if w ∈ p.2 then p.1 else 0).sum

/-- The signs of 057zzav, section 1: every coefficient is 1 or -1, and every entry of the sum of the rows is divisible by 3. -/
structure Signs (T : Finset (Finset V)) (c : Finset V → ℤ) : Prop where
  unit : ∀ t ∈ T, c t = 1 ∨ c t = -1
  div : ∀ v, (3 : ℤ) ∣ rel T c v

/-- The number of bases of `T` through `v` with sign 1. -/
def plus (T : Finset (Finset V)) (c : Finset V → ℤ) (v : V) : ℕ := (T.filter fun t => v ∈ t ∧ c t = 1).card

/-- The pattern of signs at a ray: opposite at multiplicity two, equal at three, two and two at four, four to one at five. -/
def Pattern (T : Finset (Finset V)) (c : Finset V → ℤ) (v : V) : Prop := mult T v = 2 ∧ plus T c v = 1 ∨ mult T v = 3 ∧ (plus T c v = 0 ∨ plus T c v = 3) ∨
  mult T v = 4 ∧ plus T c v = 2 ∨ mult T v = 5 ∧ (plus T c v = 1 ∨ plus T c v = 4)

/-! ### Results of computer searches, as hypotheses -/

/-- **From 057zzau, section 1**: in a real linear relation between bases on at most 31 rays all nonzero coefficients have the same absolute value. -/
def EqualAbs : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 31 →
  ∀ c : Finset V → ℝ, (∀ v, rel T c v = 0) → ∀ s ∈ T, ∀ t ∈ T, c s ≠ 0 → c t ≠ 0 → |c s| = |c t|

/-- The configuration of 057zzav, section 4: rays `x`, `y`, `z` and three bases `a i, b i, c i` with `a i ⟂ x`, `b i ⟂ y`, `c i ⟂ z` and three different `a i`. -/
structure LastFour (x : V → E) (p q r : V) (a b c : Fin 3 → V) : Prop where
  pq : p ≠ q
  pr : p ≠ r
  inj : Function.Injective a
  base : ∀ i, (orthGraph x).Adj (a i) (b i) ∧ (orthGraph x).Adj (a i) (c i) ∧ (orthGraph x).Adj (b i) (c i)
  orth : ∀ i, (orthGraph x).Adj (a i) p ∧ (orthGraph x).Adj (b i) q ∧ (orthGraph x).Adj (c i) r

/-- **The search of 057zzav** (sections 3 and 4): a list of bases on at most 31 real rays with signs as above, and with all the properties that sections 1 and 2 prove,
contains the configuration `LastFour` (this was so for the four graphs that the tests of 057zzaj left; all others have no real rays). -/
def SearchResult : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (c : Finset V → ℤ), RealRays x → Bases x T → (used T).card ≤ 31 → T.Nonempty → Signs T c →
  Indep ℝ T → (∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5 ∧ 1 + 6 * mult T v + 2 * dsum 2 T v ≤ (used T).card ∧ 5 * mult T v + 2 * dsum 2 T v ≤ T.card) →
  4 ≤ ((used T).filter fun v => Odd (mult T v)).card → 6 * (∑ v ∈ used T, (exc 2 T v : ℝ) ^ 2 + pairSum 2 T) ≤ ((used T).card - 15) * total 2 T → T.card + 5 ≤ (used T).card → ∃ p q r a b c, LastFour x p q r a b c

/-! ### The statements -/

/-- **057zzav, section 1.**  Bases on at most 31 real rays, independent over ℝ and dependent modulo 3: some of them carry signs with every entry of the signed sum divisible by 3; every ray used by these
is in two to five of them, with the pattern of signs and `n ≥ 1 + 6 r + 2 d`; the frame identity (1) holds with `f` a third of the signed sum (`f = 0` at even, `±1` at odd multiplicity);
and at least four rays have odd multiplicity (this last part with `EqualAbs`). -/
def SignedStructure : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 31 → Indep ℝ T → ¬Indep (ZMod 3) T →
  ∃ S ⊆ T, S.Nonempty ∧ ∃ c, Signs S c ∧ (∀ v ∈ used S, Pattern S c v ∧ 1 + 6 * mult S v + 2 * dsum 2 S v ≤ (used S).card) ∧
    (∃ f : V → ℤ, (∀ v, rel S c v = 3 * f v) ∧ (∀ v ∈ used S, |f v| = if Odd (mult S v) then 1 else 0) ∧ FrameIdentity x (used S) (fun v => f v) ((∑ v ∈ used S, f v : ℤ) / 3)) ∧
    (EqualAbs → 4 ≤ ((used S).filter fun v => Odd (mult S v)).card)

/-- **057zzav, section 2, (2) and (3)**, for a lower bound `μ ≥ 1` of all multiplicities.  In (3) `s(v) ≤ H(v)`, `H(v) = Σ s(z) (x v · x z)²` for unit vectors; the middle term is left out here
(`row_bound` has it). -/
def DensityInequality : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (μ : ℕ), RealRays x → Bases x T → 1 ≤ μ → (∀ v ∈ used T, μ ≤ mult T v) →
  (∀ v ∈ used T, (exc μ T v : ℝ) ≤ T.card - μ * (1 + (2 * (μ - 1) * mult T v + dsum μ T v))) ∧
  6 * ((μ - 1) * ∑ v ∈ used T, (exc μ T v : ℝ) ^ 2 + pairSum μ T) ≤ ((used T).card - 3 - 6 * μ * (μ - 1)) * total μ T

/-- **057zzav, section 2, for `μ = 2`**: `E = 3 t - 2 n`, (2), `t ≥ 5 r + 2 d`, and equality there only for `n = 1 + 6 r + 2 d`. -/
def DensityTwo : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (∀ v ∈ used T, 2 ≤ mult T v) →
  (total 2 T : ℝ) = 3 * T.card - 2 * (used T).card ∧ 6 * (∑ v ∈ used T, (exc 2 T v : ℝ) ^ 2 + pairSum 2 T) ≤ ((used T).card - 15) * total 2 T ∧
  ∀ v ∈ used T, 5 * mult T v + 2 * dsum 2 T v ≤ T.card ∧ (T.card = 5 * mult T v + 2 * dsum 2 T v → (used T).card = 1 + 6 * mult T v + 2 * dsum 2 T v)

/-- **057zzav, end of section 2**: independent rows, every ray in at least two bases: `t ≤ n - 5`. -/
def FiveLess : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → T.Nonempty → (∀ v ∈ used T, 2 ≤ mult T v) → Indep ℝ T → T.card + 5 ≤ (used T).card

/-- **057zzav, section 4**: the configuration with three different `a i` has no real rays. -/
def TwoChoices : Prop := ∀ (V : Type) (x : V → E) (p q r : V) (a b c : Fin 3 → V), RealRays x → ¬LastFour x p q r a b c

/-- **057zzav, the theorem**: through 31 rays the rank over the field with three elements is the real rank. -/
def TernaryRank : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)), RealRays x → Bases x T → (used T).card ≤ 31 → rowRank (ZMod 3) T = rowRank ℝ T

/-- **057zzaw, the theorem**: at most 31 rays, every ray in at least two bases; an integer vector `v` on the rays in at least three bases with `Σ v(x) P_x = a I`, `a` an integer, and `Σ |v(x)| ≤ 5`. -/
def SparseIdentities : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (v : V → ℤ) (a : ℤ), RealRays x → Bases x T → (used T).card ≤ 31 → (∀ w ∈ used T, 2 ≤ mult T w) →
  (∀ w, v w ≠ 0 → 3 ≤ mult T w) → FrameIdentity x (used T) (fun w => v w) a → ∑ w ∈ used T, |v w| ≤ 5 → SignedSum x T v

/-- The number of rays in exactly `m` bases of `T`. -/
def numOf (m : ℕ) (T : Finset (Finset V)) : ℕ := ((used T).filter fun v => mult T v = m).card

/-- **057zzaw, section 4, (4)**: bases on at most 31 real rays, independent over ℝ and dependent modulo a prime `p ≥ 5`: the terms of a dependence form a list `S` with multiplicities two to five and
`4 h + 6 k + 9 l ≥ 36`; with equality either `h = 0`, or `k = 0` and `p = 7`. -/
def PrimeBound : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (p : ℕ), p.Prime → 5 ≤ p → RealRays x → Bases x T → (used T).card ≤ 31 → Indep ℝ T →
  ∀ c : Finset V → ZMod p, T.Nonempty → (∀ t ∈ T, c t ≠ 0) → (∀ v, rel T c v = 0) → (∀ v ∈ used T, 2 ≤ mult T v ∧ mult T v ≤ 5) ∧
    36 ≤ 4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T ∧ (4 * numOf 3 T + 6 * numOf 4 T + 9 * numOf 5 T = 36 → numOf 3 T = 0 ∨ numOf 4 T = 0 ∧ p = 7)

/-- The same for a list that is dependent modulo `p`: some sublist satisfies (4). -/
def PrimeDependence : Prop := ∀ (V : Type) [DecidableEq V] (x : V → E) (T : Finset (Finset V)) (p : ℕ), p.Prime → 5 ≤ p → RealRays x → Bases x T → (used T).card ≤ 31 → Indep ℝ T → ¬Indep (ZMod p) T →
  ∃ S ⊆ T, S.Nonempty ∧ (∀ v ∈ used S, 2 ≤ mult S v ∧ mult S v ≤ 5) ∧ 36 ≤ 4 * numOf 3 S + 6 * numOf 4 S + 9 * numOf 5 S

end ModularRank
