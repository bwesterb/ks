import NineRequired.Planar

/-!
# The shape of `D` (027b, "Verifying all heights")

On `c + d = const` it is concave; for fixed `c` it grows with `d`, first concave then convex.
-/

open Real Set

namespace NineRequired

theorem D_eq {c d : ℝ} (h : c + d < 1) : D c d = 1 / 2 + arctan √(c * d / (1 - c - d)) / π := by
  unfold D; rw [ite_eq_right (by rintro ⟨h1, _⟩; linarith)]

theorem D_one {c d : ℝ} (h : c + d = 1) (hc : 0 < c) (hd : 0 < d) : D c d = 1 := by
  unfold D; rw [ite_eq_left ⟨h, hc, hd⟩]

theorem arctan_concave : ConcaveOn ℝ (Ici 0) arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) continuous_arctan.continuousOn differentiable_arctan.differentiableOn ?_
  rw [interior_Ici]
  intro a ha b hb hab
  rw [Real.deriv_arctan]
  change 1 / (1 + b ^ 2) ≤ 1 / (1 + a ^ 2)
  have ha : (0 : ℝ) < a := ha
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **`D` is concave on the lines `c + d = const`.** -/
theorem D_concave {c₁ d₁ c₂ d₂ α β : ℝ} (hc₁ : 0 ≤ c₁) (hd₁ : 0 ≤ d₁) (hc₂ : 0 ≤ c₂) (hd₂ : 0 ≤ d₂) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β = 1) (hs : c₁ + d₁ = c₂ + d₂) (h1 : c₁ + d₁ ≤ 1) (hc : 0 < α * c₁ + β * c₂) (hd : 0 < α * d₁ + β * d₂) :
    α * D c₁ d₁ + β * D c₂ d₂ ≤ D (α * c₁ + β * c₂) (α * d₁ + β * d₂) := by
  have e : (α * c₁ + β * c₂) + (α * d₁ + β * d₂) = c₁ + d₁ := by
    linear_combination (c₁ + d₁) * hαβ - β * hs
  rcases h1.eq_or_lt with h | h
  · rw [D_one (e.trans h) hc hd]
    nlinarith [D_le_one c₁ d₁, D_le_one c₂ d₂]
  · rw [D_eq h, D_eq (hs ▸ h), D_eq (e ▸ h), show 1 - c₂ - d₂ = 1 - c₁ - d₁ by linarith,
      show 1 - (α * c₁ + β * c₂) - (α * d₁ + β * d₂) = 1 - c₁ - d₁ by linarith]
    have r0 : 0 < 1 - c₁ - d₁ := by linarith
    set r := 1 - c₁ - d₁
    have q1 : 0 ≤ c₁ * d₁ / r := by positivity
    have q2 : 0 ≤ c₂ * d₂ / r := by positivity
    have s1 := strictConcaveOn_sqrt.concaveOn.2 (show c₁ * d₁ / r ∈ Ici 0 from q1) (show c₂ * d₂ / r ∈ Ici 0 from q2) hα hβ hαβ
    have s2 := arctan_concave.2 (show √(c₁ * d₁ / r) ∈ Ici 0 from sqrt_nonneg _) (show √(c₂ * d₂ / r) ∈ Ici 0 from sqrt_nonneg _)
      hα hβ hαβ
    simp only [smul_eq_mul] at s1 s2
    have s3 : α * (c₁ * d₁ / r) + β * (c₂ * d₂ / r) ≤ (α * c₁ + β * c₂) * (α * d₁ + β * d₂) / r := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ r0.le
      have hd2 : d₂ = c₁ + d₁ - c₂ := by linarith
      have hb : β = 1 - α := by linarith
      subst hb; subst hd2
      nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (c₁ - c₂))]
    have s4 := s2.trans (arctan_mono (s1.trans (sqrt_le_sqrt s3)))
    have s5 := div_le_div_of_nonneg_right s4 pi_pos.le
    have : α * (1 / 2 + arctan √(c₁ * d₁ / r) / π) + β * (1 / 2 + arctan √(c₂ * d₂ / r) / π) =
        1 / 2 + (α * arctan √(c₁ * d₁ / r) + β * arctan √(c₂ * d₂ / r)) / π := by
      linear_combination hαβ / 2
    rw [this]; linarith

theorem D_mono {c d₁ d₂ : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ d₁) (h : d₁ ≤ d₂) (h1 : c + d₂ ≤ 1) : D c d₁ ≤ D c d₂ := by
  rcases h1.eq_or_lt with h2 | h2
  · rcases hc.eq_or_lt with rfl | hc
    · have : D 0 d₁ = 1 / 2 := by unfold D; simp
      rw [this]; exact D_ge_half _ _
    · rcases (h0.trans h).eq_or_lt with h3 | h3
      · have : d₁ = d₂ := by linarith
        rw [this]
      · rw [D_one h2 hc h3]; exact D_le_one _ _
  · rw [D_eq (by linarith), D_eq h2]
    have : c * d₁ / (1 - c - d₁) ≤ c * d₂ / (1 - c - d₂) :=
      div_le_div₀ (mul_nonneg hc (h0.trans h)) (mul_le_mul_of_nonneg_left h hc) (by linarith) (by linarith)
    have := div_le_div_of_nonneg_right (arctan_mono (sqrt_le_sqrt this)) pi_pos.le
    linarith

/-- The derivative of `D c` at `d`. -/
noncomputable def DK (c d : ℝ) : ℝ := √(c / (d * (1 - c - d))) / (2 * π * (1 - d))

theorem D_deriv {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c + d < 1) : HasDerivAt (D c) (DK c d) d := by
  have r0 : 0 < 1 - c - d := by linarith
  have c1 : 0 < 1 - c := by linarith
  have d1 : 0 < 1 - d := by linarith
  have e : D c =ᶠ[nhds d] fun d => 1 / 2 + arctan √(c * d / (1 - c - d)) / π := by
    filter_upwards [(isOpen_Iio (a := 1 - c)).mem_nhds (show d < 1 - c by linarith)] with y hy
    exact D_eq (by have : y < 1 - c := hy; linarith)
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  have q0 : 0 < c * d / (1 - c - d) := by positivity
  have k1 : HasDerivAt (fun d => c * d / (1 - c - d)) ((c * 1 * (1 - c - d) - c * d * (-1)) / (1 - c - d) ^ 2) d := by
    refine ((hasDerivAt_id d).const_mul c).div ?_ r0.ne'
    simpa using (hasDerivAt_id d).const_sub (1 - c)
  have k2 := ((k1.sqrt q0.ne').arctan.div_const π).const_add (1 / 2)
  convert k2 using 1
  unfold DK
  rw [sq_sqrt q0.le]
  have s1 : √(c / (d * (1 - c - d))) = √(c * d / (1 - c - d)) / d := by
    rw [eq_div_iff hd.ne', ← sqrt_sq hd.le, ← sqrt_mul (show 0 ≤ c / (√(d ^ 2) * (1 - c - √(d ^ 2))) by rw [sqrt_sq hd.le]; positivity), sqrt_sq hd.le]
    congr 1; field_simp
  have s0 := sqrt_pos.2 q0
  have s2 := sq_sqrt q0.le
  rw [s1]
  set s := √(c * d / (1 - c - d))
  have e1 : 1 + c * d / (1 - c - d) = (1 - c) * (1 - d) / (1 - c - d) := by field_simp; ring
  rw [e1]
  have hπ := pi_pos
  have s3 : s ^ 2 * (1 - c - d) = c * d := by rw [s2]; field_simp
  field_simp
  linear_combination (1 - c) * s3

/-- `hh c d = d (1 - c - d) (1 - d)²`; `DK² = c / (4 π² hh)`. -/
def hh (c d : ℝ) : ℝ := d * (1 - c - d) * (1 - d) ^ 2

/-- The sign of the second derivative. -/
def cv (c d : ℝ) : ℝ := -(1 - c) + (5 - 3 * c) * d - 4 * d ^ 2

theorem hh_deriv (c d : ℝ) : HasDerivAt (hh c) (-(1 - d) * cv c d) d := by
  have k1 : HasDerivAt (fun d => d * (1 - c - d) * (1 - d) ^ 2)
      ((1 * (1 - c - d) + d * (-1)) * (1 - d) ^ 2 + d * (1 - c - d) * ((2 : ℕ) * (1 - d) ^ (2 - 1) * (-1))) d := by
    have a1 : HasDerivAt (fun d : ℝ => 1 - c - d) (-1) d := by simpa using (hasDerivAt_id d).const_sub (1 - c)
    have a2 : HasDerivAt (fun d : ℝ => 1 - d) (-1) d := by simpa using (hasDerivAt_id d).const_sub (1 : ℝ)
    exact ((hasDerivAt_id d).mul a1).mul (a2.pow 2)
  have k2 : HasDerivAt (hh c) _ d := k1
  convert k2 using 1
  unfold cv; push_cast; ring

theorem DK_eq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c + d < 1) : DK c d = √(c / hh c d) / (2 * π) := by
  have r0 : 0 < 1 - c - d := by linarith
  have d1 : 0 < 1 - d := by linarith
  unfold DK hh
  rw [← div_div, sqrt_div hc.le, sqrt_div hc.le, sqrt_mul (by positivity) ((1 - d) ^ 2), sqrt_sq d1.le]
  have := sqrt_pos.2 (show 0 < d * (1 - c - d) by positivity)
  have := pi_pos
  field_simp

theorem DK_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hx1 : c + x < 1) (hy : 0 < y) (hy1 : c + y < 1) (h : hh c y ≤ hh c x) :
    DK c x ≤ DK c y := by
  rw [DK_eq hc hx hx1, DK_eq hc hy hy1]
  have : 0 < hh c y := by unfold hh; exact mul_pos (mul_pos hy (by linarith)) (by nlinarith)
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (div_le_div_of_nonneg_left hc.le this h)) (by positivity)

theorem D_cont {c : ℝ} {s : Set ℝ} (hs : ∀ y ∈ s, c + y < 1) : ContinuousOn (D c) s := by
  have : ContinuousOn (fun d => 1 / 2 + arctan √(c * d / (1 - c - d)) / π) s := by
    refine continuousOn_const.add ((continuous_arctan.comp_continuousOn (continuous_sqrt.comp_continuousOn ?_)).div_const _)
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    have := hs y hy; intro h; linarith
  exact this.congr fun y hy => D_eq (hs y hy)

/-- **Chord**: where the second derivative is nonpositive, `D` is above its chords. -/
theorem D_chord {c a b α β : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : c + b < 1) (hcv : cv c b ≤ 0) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) : α * D c a + β * D c b ≤ D c (α * a + β * b) := by
  have cvn : ∀ y ≤ b, cv c y ≤ 0 := by
    intro y hy
    by_contra hcon
    push Not at hcon
    unfold cv at hcon hcv
    -- `cv` is concave and positive at `1 - c`
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (show (0 : ℝ) ≤ 1 - c - b by linarith), mul_pos hc (show 0 < 1 - c by linarith),
      mul_pos hcon (show 0 < 1 - c - b by linarith), mul_nonneg (sub_nonneg.2 hy) (mul_pos hc (show 0 < 1 - c by linarith)).le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hy) (show (0 : ℝ) ≤ 1 - c - b by linarith)) (show (0 : ℝ) ≤ 1 - c - y by linarith)]
  have hm : MonotoneOn (hh c) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun y _ => (hh_deriv c y).continuousAt.continuousWithinAt)
      (fun y _ => (hh_deriv c y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hh_deriv c y).deriv]
    nlinarith [cvn y hy.2.le, hy.2]
  have : ConcaveOn ℝ (Icc a b) (D c) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc a b) (D_cont fun y hy => by linarith [hy.2]) ?_ ?_ <;> rw [interior_Icc]
    · exact fun y hy => (D_deriv hc (ha.trans_lt hy.1) (by linarith [hy.2])).differentiableAt.differentiableWithinAt
    · intro y hy z hz hyz
      rw [(D_deriv hc (ha.trans_lt hy.1) (by linarith [hy.2])).deriv, (D_deriv hc (ha.trans_lt hz.1) (by linarith [hz.2])).deriv]
      exact DK_le hc (ha.trans_lt hz.1) (by linarith [hz.2]) (ha.trans_lt hy.1) (by linarith [hy.2])
        (hm (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hz) hyz)
  exact this.2 (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hα hβ hαβ

/-- **Tangent**: where the second derivative is nonnegative, `D` is above its tangents. -/
theorem D_tangent {c a m y : ℝ} (hc : 0 < c) (ha : 0 < a) (ham : a ≤ m) (hm : c + m < 1) (hay : a ≤ y) (hy : c + y < 1)
    (hcv : 0 ≤ cv c a) : D c m + DK c m * (y - m) ≤ D c y := by
  have cvp : ∀ z, a ≤ z → c + z < 1 → 0 ≤ cv c z := by
    intro z hz hz1
    by_contra hcon
    push Not at hcon
    unfold cv at hcon hcv
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (show (0 : ℝ) ≤ 1 - c - z by linarith), mul_pos hc (show 0 < 1 - c by linarith),
      mul_nonneg hcv (show 0 ≤ 1 - c - z by linarith), mul_nonneg (sub_nonneg.2 hz) (mul_pos hc (show 0 < 1 - c by linarith)).le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hz) (show (0 : ℝ) ≤ 1 - c - z by linarith)) (show (0 : ℝ) ≤ 1 - c - a by linarith)]
  have hanti : AntitoneOn (hh c) (Ico a (1 - c)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) (fun y _ => (hh_deriv c y).continuousAt.continuousWithinAt)
      (fun y _ => (hh_deriv c y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ico] at hy
    rw [(hh_deriv c y).deriv]
    nlinarith [cvp y hy.1.le (by linarith [hy.2]), hy.2]
  rcases lt_trichotomy y m with h | h | h
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (D c) (DK c) h (D_cont fun z hz => by linarith [hz.2])
      fun z hz => D_deriv hc (by linarith [hz.1]) (by linarith [hz.2])
    have := DK_le hc (by linarith [hξ.1]) (by linarith [hξ.2]) (ha.trans_le ham) hm
      (hanti ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨ham, by linarith⟩ hξ.2.le)
    rw [he, div_le_iff₀ (by linarith)] at this
    linarith
  · rw [h]; simp
  · obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (D c) (DK c) h (D_cont fun z hz => by linarith [hz.2])
      fun z hz => D_deriv hc (by linarith [hz.1]) (by linarith [hz.2])
    have := DK_le hc (ha.trans_le ham) hm (by linarith [hξ.1]) (by linarith [hξ.2])
      (hanti ⟨ham, by linarith⟩ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ hξ.1.le)
    rw [he, le_div_iff₀ (by linarith)] at this
    linarith

end NineRequired
