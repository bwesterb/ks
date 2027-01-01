import HoleLimits.Main
import DenseStarts.Main

/-!
# Two holes on thirty covered rays with at most 69 right angles: statement and hypotheses (062h)

Angles are in radians, decimals are exact.  `LossTable`, `Q`, `Beats`, `coo`, `Holes`, `Covered` are from `HoleLimits` (062d, 062e).
-/

open TriangleRules SeventyTwo FrameCover HoleLimits MeasureTheory

namespace RestoredHoles

/-- One millionth, the unit of the text. -/
noncomputable def mil : ℝ := 1 / 1000000

/-- **The restoration event of 062d §3** for three perpendicular unit vectors `X`, `Y`, `N`, a gap `a` at `X` and a gap `b` at `Y`: in the
frame `e` the rays `X` and `Y` have the same label `i`; with the signs for which the coordinates `i` of `X` and `Y` are positive, that of
`N` is positive too; `Y` erases `X`; the ray at the angle `b` from `X` towards `N` erases `Y`; and no ray at an angle between `a` and 170°
from `Y` towards `N` has the label `i`. -/
def Evt (X Y N : E) (a b : ℝ) : Set (Fin 3 → E) :=
  {e | ∃ i, ((∀ j, j ≠ i → |coo e X j| < |coo e X i|) ∧ (∀ j, j ≠ i → |coo e Y j| < |coo e Y i|)) ∧
    (0 < coo e X i * coo e N i ∧ 0 < coo e Y i * coo e N i) ∧
    (Beats (coo e Y) (coo e X) ∧ Beats (coo e (Real.cos b • X + Real.sin b • N)) (coo e Y)) ∧
    ∀ t ∈ Set.Icc a (Real.pi - Real.pi / 18),
      |coo e (Real.cos t • Y + Real.sin t • N) i| < mx (coo e (Real.cos t • Y + Real.sin t • N))}

/-- **More values of the computed integral (hypothesis)**: further rows of the table of `loss_arcs.cpp` (resolution 11), for the same function
`U`, at 10°, 18°, 22.5°, 40° and 90°. -/
structure MoreLoss (U : ℝ → ℝ) : Prop extends LossTable U where
  at10 : U (Real.pi / 18) ≤ 0.007103302435
  at18 : U (Real.pi / 10) ≤ 0.011977826505
  at22 : U (Real.pi / 8) ≤ 0.014467647120
  at22' : 0.014467647118 ≤ U (Real.pi / 8)
  at40 : U (2 * Real.pi / 9) ≤ 0.022605823920
  at90 : U (Real.pi / 2) ≤ 0.025087824399

/-- The lower bounds in the table of 062h §2, in millionths; `a`, `d` are the numbers at the two ends. -/
def endTable : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | 0, 1 => 175 | 1, 0 => 175
  | 0, 2 => 277 | 2, 0 => 277
  | 1, 1 => 420
  | 1, 2 => 556 | 2, 1 => 556
  | 2, 2 => 714
  | _, _ => 0

/-- **The computed restorations (hypothesis)**: what `restore_leaf.cpp` and `extra_pairs.py` check.
* `F a b` is a lower bound for the chance of the restoration event, for gaps `a` from 10° to 60° and `b` up to 60°.
* `c45`, `c30` are slopes of lines through the points of `U` at 45° and 30° that lie above `U`; the slack of a gap is the distance to the line.
* `w` is the amount `v(B)` of 062h (2): between 0 and 280, at most `F(A, B)` plus a quarter of the slack of the long gap `A`, for every `A`
  from 10°; above 60° the value at 60° is used for `A`, and nothing for `B`.
* `half`: the table of 062h §2 for (3), for any three gaps of sum 90° and inner numbers 0 or 2. -/
structure RestTable (U : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (c45 c30 : ℝ) (w : ℝ → ℝ) : Prop where
  chance : ∀ μ : Measure (Fin 3 → E), Uniform μ → ∀ a b, Real.pi / 18 ≤ a → a ≤ Real.pi / 3 → 0 < b → b < Real.pi / 3 →
    ENNReal.ofReal (F a b) ≤ μ (Evt (ax 0) (ax 1) (ax 2) a b)
  line45 : ∀ t, 0 ≤ t → U t ≤ U (Real.pi / 4) + c45 * (t - Real.pi / 4)
  line30 : ∀ t, 0 ≤ t → U t ≤ U (Real.pi / 6) + c30 * (t - Real.pi / 6)
  w_nonneg : ∀ t, 0 ≤ w t
  w_le : ∀ t, w t ≤ 280 * mil
  w_low : ∀ A t, Real.pi / 18 ≤ A → A < Real.pi / 2 → 0 < t → t < Real.pi / 3 →
    w t ≤ F (min A (Real.pi / 3)) t + (U (Real.pi / 4) + c45 * (A - Real.pi / 4) - U A) / 4
  w_high : ∀ A t, Real.pi / 18 ≤ A → A < Real.pi / 2 → Real.pi / 3 ≤ t → t < Real.pi / 2 →
    w t ≤ (U (Real.pi / 4) + c45 * (A - Real.pi / 4) - U A) / 4
  half : ∀ r s t, 0 < r → 0 < s → 0 < t → r + s + t = Real.pi / 2 → ∀ a d, a ≤ 2 → d ≤ 2 → ∀ b c : ℕ, (b = 0 ∨ b = 2) → (c = 0 ∨ c = 2) →
    (276 * (b + c) + endTable a d) * mil ≤ (U (Real.pi / 6) + c30 * (r - Real.pi / 6) - U r) + (U (Real.pi / 6) + c30 * (s - Real.pi / 6) - U s) +
      (U (Real.pi / 6) + c30 * (t - Real.pi / 6) - U t) + (a + b) * w r + (b + c) * w s + (c + d) * w t

/-- The two computed tables. -/
def Tables : Prop := ∃ U F c45 c30 w, MoreLoss U ∧ RestTable U F c45 c30 w

/-- **Theorem of 062h**: thirty rays, each in a base, with at most 69 right angles: two holes suffice. -/
def SixtyNine : Prop := Tables → ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V = 30 → (∀ v, Covered x v) → angles x ≤ 69 →
  HolesSuffice x 2

end RestoredHoles
