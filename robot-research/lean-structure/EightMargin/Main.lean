import EightMargin.General

/-!
# Eight bases leave a margin above the equator: main theorems (math-model 027d)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart

namespace EightMargin

/-- **Theorem of 027d**: at most eight bases leave the margin `1/3200`. -/
theorem margin_eight : Margin 8 (1 / 3200) := eight.mono le_rfl (by norm_num)

/-- **A larger margin** from the same three tables: `1/1764`. -/
theorem margin_eight' : Margin 8 (1 / 1764) := eight

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)}

theorem sin_one_degree : Real.sin (Real.pi / 180) ^ 2 < 1 / 3200 := by
  have h1 := Real.sin_le (x := Real.pi / 180) (by positivity)
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 180) (by positivity) (by linarith [Real.pi_pos])
  have := Real.pi_lt_d2
  nlinarith

/-- `1.35` degrees. -/
theorem sin_larger : Real.sin (3 * Real.pi / 400) ^ 2 < 1 / 1764 := by
  have h1 := Real.sin_le (x := 3 * Real.pi / 400) (by positivity)
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := 3 * Real.pi / 400) (by positivity) (by linarith [Real.pi_pos])
  have := Real.pi_lt_d2
  nlinarith

open Classical in
/-- **Consequence 1**: every closed cap of radius 1 degree meets at most `T - 9` of the `T` bases of an uncolourable list. -/
theorem cap_one_degree (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hv : v ≠ 0) :
    {t ∈ F | ∃ a ∈ t, Real.cos (Real.pi / 180) ^ 2 ≤ cosSq v (x a)}.card + 9 ≤ F.card :=
  cap_meets margin_eight (by norm_num) hx hF hU sin_one_degree.le hv

open Classical in
/-- **Consequence 2**: two rays missed together by at most eight bases of an uncolourable list make an angle of more than 2 degrees. -/
theorem two_degrees (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a b : V} (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 8) :
    Real.pi / 90 < InnerProductGeometry.angle (x a) (x b) ∧ Real.pi / 90 < Real.pi - InnerProductGeometry.angle (x a) (x b) := by
  have := angle_gt margin_eight (by norm_num) hx hF hU (ρ := Real.pi / 180) (by linarith [Real.pi_pos]) sin_one_degree.le (by convert h)
  rwa [show 2 * (Real.pi / 180) = Real.pi / 90 by ring] at this

open Classical in
/-- The same with 2.7 degrees. -/
theorem larger_angle (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) {a b : V} (h : {t ∈ F | a ∉ t ∧ b ∉ t}.card ≤ 8) :
    3 * Real.pi / 200 < InnerProductGeometry.angle (x a) (x b) ∧ 3 * Real.pi / 200 < Real.pi - InnerProductGeometry.angle (x a) (x b) := by
  have := angle_gt margin_eight' (by norm_num) hx hF hU (ρ := 3 * Real.pi / 400) (by linarith [Real.pi_pos]) sin_larger.le
    (by convert h)
  rwa [show 2 * (3 * Real.pi / 400) = 3 * Real.pi / 200 by ring] at this

open Classical in
/-- The first consequence with radius 1.35 degrees. -/
theorem larger_cap (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hU : Uncolourable x F) (hv : v ≠ 0) :
    {t ∈ F | ∃ a ∈ t, Real.cos (3 * Real.pi / 400) ^ 2 ≤ cosSq v (x a)}.card + 9 ≤ F.card :=
  cap_meets margin_eight' (by norm_num) hx hF hU sin_larger.le hv

/-- **Consequence 3**: nine bases that force the pole `v` to 0: every ray `a` of them not perpendicular to `v` has a horizontal ray `h` of
them with `|h·a|² > δ`, and `c(a) < 1 - δ`. -/
theorem nine_bases (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h9 : F.card ≤ 9) {t : Finset V}
    (ht : t ∈ F) {a : V} (ha : a ∈ t) (h0 : ⟪v, x a⟫_ℝ ≠ 0) :
    (∃ h, Horizontal x v F h ∧ 1 / 1764 < cosSq (x h) (x a)) ∧ cosSq v (x a) < 1 - 1 / 1764 := by
  classical
  exact ⟨horizontal_near margin_eight' (by norm_num) hx hF hf h0 (missed_le h9 ht ha),
    below_pole margin_eight' (by norm_num) hx hv hF hf h9 ht ha h0⟩

/-- **Consequence 3, two horizontal rays**: the squared sine of their angle exceeds `2 δ`. -/
theorem nine_bases_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : ForcesPole x v F) (h9 : F.card ≤ 9) {h₁ h₂ : V}
    (hh : ∀ h, Horizontal x v F h → h = h₁ ∨ h = h₂) {t : Finset V} (ht : t ∈ F) (h1 : h₁ ∈ t) :
    2 * (1 / 1764) < 1 - cosSq (x h₁) (x h₂) :=
  two_horizontals margin_eight' (by norm_num) (by norm_num) hx hF hf h9 hh ht h1

/-- **Pairs as contexts**: at most eight bases and orthogonal pairs, each pair with a normal of height at most `δ`. -/
theorem eight_contexts (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsContext x v (1 / 1764) t) (h8 : F.card ≤ 8) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, 1 / 1764 < cosSq v (x a) :=
  contexts margin_eight' hx hv hF h8

/-- **027c again**: at most eight bases do not force a pole to 0. -/
theorem not_forced (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (h8 : F.card ≤ 8) : ¬ForcesPole x v F := by
  intro hf
  obtain ⟨c, c1, c2, c3⟩ := margin_eight V x v F hx hv hF h8
  obtain ⟨a, ha, h0⟩ := hf c c1 c2
  have := c3 a ha
  unfold cosSq at this
  rw [h0] at this
  norm_num at this

end EightMargin
