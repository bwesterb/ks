import Cutting.Main
import Interval.Statement
import CapRule.Exact
import Mates.Main

/-!
# Independent touched pairs, the sharp cap constant, the ring of five: definitions and statements

Only definitions and statements (as `Prop`s).  The mathematics is by the *math model*:
`math-model/forcing-extension/007`, `math-model/cap-bound/002`, `math-model/pentagon-loss/001`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x` (`lean-rules`); `IsBase x t`
(`Exchange`); `IsRays x` (nonzero vectors on different lines), `Forces x F v` (every set of rays that
contains `v` and has no right angle misses some base of `F` completely) (`Cutting`); `csq a b`, the
squared cosine of the angle of two lines (`Interval`); `Counts G T t v u`: `u` is a neighbour of `v`
that counts for the base `t` (`TakeOver`); `cap`, `gap`, `sh` (`StarBases`), `Numbers k h` (`CapRule`).
-/

open scoped InnerProductSpace Classical
open TriangleRules Exchange Cutting Interval

namespace Independent

/-! ### 1. Note 007: forcing a zero with independent touched pairs -/

section Forcing
variable {V : Type}

/-- The base `t` is *untouched* by `v`: none of its rays is orthogonal to `v`. -/
def Untouched (x : V → E) (v : V) (t : Finset V) : Prop := ∀ a ∈ t, ⟪x a, x v⟫_ℝ ≠ 0

/-- **Independent touched pairs.**  An *option* of a touched base is a ray of it that is not orthogonal
to `v`.  No option of one touched base of `F` is orthogonal to an option of another one. -/
def IndependentPairs (x : V → E) (F : Set (Finset V)) (v : V) : Prop :=
  ∀ t ∈ F, ∀ s ∈ F, t ≠ s → ¬Untouched x v t → ¬Untouched x v s →
    ∀ a ∈ t, ∀ b ∈ s, ⟪x a, x v⟫_ℝ ≠ 0 → ⟪x b, x v⟫_ℝ ≠ 0 → ⟪x a, x b⟫_ℝ ≠ 0

/-- The planar vector `r` of the ray `a`, if `a` is not orthogonal to `n`: the line of `a` meets the
plane at height 1 above the origin (height measured along `n`) in the point `n/‖n‖ + r`. -/
noncomputable def planar (n a : E) : E := (‖n‖ / ⟪a, n⟫_ℝ) • a - ‖n‖⁻¹ • n

/-- The condition `|r||s| - r·s < 2` for the planar vectors `r`, `s` of two rays. -/
def Compatible (n a b : E) : Prop :=
  ‖planar n a‖ * ‖planar n b‖ - ⟪planar n a, planar n b⟫_ℝ < 2

/-- A family of bases that miss `v`, with independent touched pairs (any number of bases, also
infinitely many). -/
structure Family (x : V → E) (F : Set (Finset V)) (v : V) : Prop where
  rays : IsRays x
  misses : ∀ t ∈ F, IsBase x t ∧ v ∉ t
  independent : IndependentPairs x F v

/-- **Selection.**  If one can select a ray in every untouched base so that the selected rays are
pairwise compatible, `v` is not forced to 0. -/
def Selection : Prop :=
  ∀ {V : Type} (x : V → E) (F : Set (Finset V)) (v : V), Family x F v →
    ∀ r : Finset V → V, (∀ t ∈ F, Untouched x v t → r t ∈ t) →
      (∀ t ∈ F, ∀ s ∈ F, Untouched x v t → Untouched x v s →
        Compatible (x v) (x (r t)) (x (r s))) → ¬Forces x F v

/-- **At most two untouched bases never force.** -/
def TwoUntouched : Prop :=
  ∀ {V : Type} (x : V → E) (F : Set (Finset V)) (v : V), Family x F v →
    {t ∈ F | Untouched x v t}.encard ≤ 2 → ¬Forces x F v

/-- **Two untouched bases always have a compatible pair**, whatever else is there: `a`, `b` two bases,
`n` a direction orthogonal to none of their rays. -/
def TwoBases : Prop :=
  ∀ (a b : Fin 3 → E) (n : E), n ≠ 0 → (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    (∀ i j, i ≠ j → ⟪a i, a j⟫_ℝ = 0) → (∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0) →
    (∀ i, ⟪a i, n⟫_ℝ ≠ 0) → (∀ i, ⟪b i, n⟫_ℝ ≠ 0) → ∃ i j, Compatible n (a i) (b j)

/-- `B(c) = K + (L/2) log(c/(1-c))` with `K = 1.18577`, `L = 47/40`. -/
noncomputable def halfWidth (c : ℝ) : ℝ := 1.18577 + 47 / 80 * Real.log (c / (1 - c))

/-- `B(c)` cut off at 0 and at `π`. -/
noncomputable def clipped (c : ℝ) : ℝ := max 0 (min Real.pi (halfWidth c))

/-- `W(t)`: the sum of the clipped half-widths of the three rays of `t`. -/
noncomputable def W (x : V → E) (v : V) (t : Finset V) : ℝ := ∑ a ∈ t, clipped (csq (x a) (x v))

/-- **The test with arcs.**  `R` a finite list with all untouched bases of `F`, except that untouched
bases with a ray of `cos² ≥ 0.883` may be left out.  If `∑ (π - W t) < π`, `v` is not forced to 0. -/
def ArcTest : Prop :=
  ∀ {V : Type} (x : V → E) (F : Set (Finset V)) (v : V), Family x F v →
    ∀ R : Finset (Finset V), (∀ t ∈ R, IsBase x t ∧ Untouched x v t) →
      (∀ t ∈ F, Untouched x v t → t ∈ R ∨ ∃ a ∈ t, 0.883 ≤ csq (x a) (x v)) →
      ∑ t ∈ R, (Real.pi - W x v t) < Real.pi → ¬Forces x F v

/-- **Three untouched bases.**  With at most three, forcing requires a ray in one of them with
`0.45 < cos² < 0.883`, and there is none with `cos² ≥ 0.883`.  (The text has only `0.45 <`.) -/
def ThreeUntouched : Prop :=
  ∀ {V : Type} (x : V → E) (F : Set (Finset V)) (v : V), Family x F v →
    {t ∈ F | Untouched x v t}.encard ≤ 3 → Forces x F v →
    (∃ t ∈ F, Untouched x v t ∧ ∃ a ∈ t, 0.45 < csq (x a) (x v)) ∧
      ∀ t ∈ F, Untouched x v t → ∀ a ∈ t, csq (x a) (x v) < 0.883

/-- **Four untouched bases.**  With at most four, `v` is not forced if one of them, `t`, has a ray with
`cos² ≥ 0.883` and either all others have `cos² ≤ 0.45` throughout, or a second one has such a ray. -/
def FourUntouched : Prop :=
  ∀ {V : Type} (x : V → E) (F : Set (Finset V)) (v : V), Family x F v →
    {t ∈ F | Untouched x v t}.encard ≤ 4 →
    ∀ t ∈ F, Untouched x v t → (∃ a ∈ t, 0.883 ≤ csq (x a) (x v)) →
      ((∀ s ∈ F, Untouched x v s → s ≠ t → ∀ a ∈ s, csq (x a) (x v) ≤ 0.45) ∨
        ∃ s ∈ F, Untouched x v s ∧ s ≠ t ∧ ∃ a ∈ s, 0.883 ≤ csq (x a) (x v)) →
      ¬Forces x F v

end Forcing

/-! ### 2. Note 002: the sharp constant for two neighbours -/

/-- Half the length of the slice at height `t` (`0 ≤ t ≤ 1/√2`) of a cap whose centre is orthogonal to
the axis: `arccos (1/√(2(1-t²))) = arctan √(1-2t²)`. -/
noncomputable def al (t : ℝ) : ℝ := Real.arctan √(1 - 2 * t ^ 2)

/-- `arccos (t/√(1-t²)) = arctan (√(1-2t²)/t)`: from this angle on, the coordinate `y` is at most `t`. -/
noncomputable def lo (t : ℝ) : ℝ := Real.arctan (√(1 - 2 * t ^ 2) / t)

/-- `hx = (1/π) ∫ min(π/2 - al - lo, 2 al)` over `1/2 ≤ t ≤ 1/√2`; `0.022377…`. -/
noncomputable def hx : ℝ :=
  1 / Real.pi * ∫ t in (1 / 2)..(1 / √2), min (Real.pi / 2 - al t - lo t) (2 * al t)

/-- **The constant for two neighbours**: `hx` can be used as `h` in the cap rule, together with the exact
`k` of `CapRule`. -/
def SharpNumbers : Prop := CapRule.Numbers CapRule.kx hx

/-- **The number**: `hx < 0.0223781`, the number the text recommends. -/
def SharpValue : Prop := hx < 0.0223781

/-! ### 3. Note 001: no ring of five of extra right angles -/

section Ring
variable {V : Type}

/-- `v 0 ⟂ v 1 ⟂ v 2 ⟂ v 3 ⟂ v 4 ⟂ v 0`, all five right angles *extra* (in no base), every ray in a
base. -/
structure ExtraRing [Fintype V] (x : V → E) (v : Fin 5 → V) : Prop where
  adj : ∀ i, (orthGraph x).Adj (v i) (v (i + 1))
  extra : ∀ i, ∀ t ∈ (orthGraph x).cliqueFinset 3, ¬(v i ∈ t ∧ v (i + 1) ∈ t)
  inBase : ∀ i, ∃ t ∈ (orthGraph x).cliqueFinset 3, v i ∈ t

/-- **No ring of five.**  A Kochen-Specker system with at most 11 bases in which every ray of every base
has at most two neighbours that count for this base has no ring of five of extra right angles. -/
def NoRing : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ((orthGraph x).cliqueFinset 3).card ≤ 11 →
    (∀ t ∈ (orthGraph x).cliqueFinset 3, ∀ v ∈ t,
      TakeOver.deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t v ≤ 2) →
    ¬∃ v : Fin 5 → V, ExtraRing x v

/-- **At most one exception.**  Under the same conditions at most one ray of one base has fewer than two
neighbours that count.  (The second statement of note 001.) -/
def AtMostOne : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → ((orthGraph x).cliqueFinset 3).card ≤ 11 →
    (∀ t ∈ (orthGraph x).cliqueFinset 3, ∀ v ∈ t,
      TakeOver.deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t v ≤ 2) →
    ∀ t ∈ (orthGraph x).cliqueFinset 3, ∀ a ∈ t, ∀ s ∈ (orthGraph x).cliqueFinset 3, ∀ b ∈ s,
      TakeOver.deg (orthGraph x) ((orthGraph x).cliqueFinset 3) t a < 2 →
      TakeOver.deg (orthGraph x) ((orthGraph x).cliqueFinset 3) s b < 2 → t = s ∧ a = b

end Ring

end Independent
