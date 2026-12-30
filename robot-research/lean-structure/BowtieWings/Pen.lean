import BowtieWings.Quarter

/-!
# The price of unequal gaps

`pen_one`, `pen_two`: if the first of one (two) lines in a quarter is not near the middle (the third), the free
part of the quarter is larger; the number at one angle decides, by convexity of `f`.
-/

namespace BowtieWings

open Real Mates Set
open TwoStars (f_eq arctan_refl)

lemma f_conv {x y l m : ℝ} (hx : x ∈ Icc 0 π) (hy : y ∈ Icc 0 π) (l0 : 0 ≤ l) (m0 : 0 ≤ m) (e : l + m = 1) :
    f (l * x + m * y) ≤ l * f x + m * f y := by
  have := f_convex.2 hx hy l0 m0 e; simpa only [smul_eq_mul] using this

/-- A convex function that does not fall from `a` to `b` does not fall from `b` to `c`. -/
lemma climb {g : ℝ → ℝ} (hg : ∀ x ∈ Icc 0 (π / 2), ∀ y ∈ Icc 0 (π / 2), ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
      g (l * x + m * y) ≤ l * g x + m * g y) {a b c : ℝ} (ha : a ∈ Icc 0 (π / 2)) (hc : c ∈ Icc 0 (π / 2))
    (h : a < b ∧ b < c ∨ c < b ∧ b < a) (hab : g a ≤ g b) : g b ≤ g c := by
  have ca : c - a ≠ 0 := by rcases h with h | h <;> [exact (by linarith : 0 < c - a).ne'; exact (by linarith : c - a < 0).ne]
  have l0 : 0 < (c - b) / (c - a) := by
    rcases h with h | h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have m0 : 0 < (b - a) / (c - a) := by
    rcases h with h | h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have e : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by field_simp; ring
  have k := hg a ha c hc _ _ l0.le m0.le e
  rw [show (c - b) / (c - a) * a + (b - a) / (c - a) * c = b by field_simp; ring] at k
  set l := (c - b) / (c - a)
  set m := (b - a) / (c - a)
  have : m * g b ≤ m * g c := by
    have : l * g b + m * g b = g b := by rw [← add_mul, e, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hab l0.le]
  exact le_of_mul_le_mul_left this m0

/-- One line. -/
lemma pen_one {θ₁ N : ℝ} (h1 : π / 4 < θ₁) (h2 : θ₁ < π / 2) (hN : N ≤ f θ₁ + f (π / 2 - θ₁)) {θ : ℝ}
    (t0 : 0 < θ) (t1 : θ < π / 2) (h : θ < π / 2 - θ₁ ∨ θ₁ < θ) : N ≤ f θ + f (π / 2 - θ) := by
  have hπ := pi_pos
  refine hN.trans ?_
  have hg : ∀ x ∈ Icc 0 (π / 2), ∀ y ∈ Icc 0 (π / 2), ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
      (fun θ => f θ + f (π / 2 - θ)) (l * x + m * y) ≤
        l * (fun θ => f θ + f (π / 2 - θ)) x + m * (fun θ => f θ + f (π / 2 - θ)) y := by
    intro x hx y hy l m l0 m0 e
    have k1 := f_conv (x := x) (y := y) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ l0 m0 e
    have k2 := f_conv (x := π / 2 - x) (y := π / 2 - y) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ l0 m0 e
    rw [show l * (π / 2 - x) + m * (π / 2 - y) = π / 2 - (l * x + m * y) by linear_combination (π / 2) * e] at k2
    dsimp only; linarith
  have up : ∀ c, θ₁ < c → c < π / 2 → f θ₁ + f (π / 2 - θ₁) ≤ f c + f (π / 2 - c) := fun c c1 c2 =>
    climb (g := fun θ => f θ + f (π / 2 - θ)) hg (a := π / 2 - θ₁) (b := θ₁) (c := c) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (Or.inl ⟨by linarith, c1⟩) (by rw [sub_sub_cancel]; linarith)
  rcases h with h | h
  · have := up (π / 2 - θ) (by linarith) (by linarith)
    rw [sub_sub_cancel] at this; linarith
  · exact up θ h t1

/-- Two lines. -/
lemma pen_two {θ₀ θ₂ N : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ < π / 6) (h2 : π / 6 < θ₂) (h3 : θ₂ < π / 2)
    (hN : N ≤ f θ₀ + 2 * f ((π / 2 - θ₀) / 2)) (hN' : N ≤ f θ₂ + 2 * f ((π / 2 - θ₂) / 2)) {θ : ℝ}
    (t0 : 0 < θ) (t1 : θ < π / 2) (h : θ < θ₀ ∨ θ₂ < θ) : N ≤ f θ + 2 * f ((π / 2 - θ) / 2) := by
  have hπ := pi_pos
  have hg : ∀ x ∈ Icc 0 (π / 2), ∀ y ∈ Icc 0 (π / 2), ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
      (fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) (l * x + m * y) ≤
        l * (fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) x + m * (fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) y := by
    intro x hx y hy l m l0 m0 e
    have k1 := f_conv (x := x) (y := y) ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ l0 m0 e
    have k2 := f_conv (x := (π / 2 - x) / 2) (y := (π / 2 - y) / 2) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ l0 m0 e
    rw [show l * ((π / 2 - x) / 2) + m * ((π / 2 - y) / 2) = (π / 2 - (l * x + m * y)) / 2 by
      linear_combination (π / 4) * e] at k2
    dsimp only; linarith
  have low : ∀ c, 0 < c → c < π / 2 → (fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) (π / 6) ≤
      (fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) c := by
    intro c c0 c1
    have j := joint (k := 1) (l := 2) (K := c) (L := π / 2 - c) one_pos two_pos c0.le (by linarith)
      (by linarith) (by linarith)
    rw [show (c + (π / 2 - c)) / (1 + 2) = π / 6 by ring] at j
    dsimp only
    rw [show (π / 2 - π / 6) / 2 = π / 6 by ring]
    rw [div_one] at j; linarith
  rcases h with h | h
  · have k := climb (g := fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) hg (a := π / 6) (b := θ₀) (c := θ) ⟨by linarith, by linarith⟩ ⟨t0.le, t1.le⟩
      (Or.inr ⟨h, h1⟩) (low θ₀ h0 (by linarith))
    exact hN.trans k
  · have k := climb (g := fun θ => f θ + 2 * f ((π / 2 - θ) / 2)) hg (a := π / 6) (b := θ₂) (c := θ) ⟨by linarith, by linarith⟩ ⟨t0.le, t1.le⟩
      (Or.inl ⟨h2, h⟩) (low θ₂ (by linarith) h3)
    exact hN'.trans k

/-! ### Values at rational tangents -/

/-- `f` at `2 arctan r`. -/
lemma f_at {r : ℝ} (hr : 0 < r) : f (2 * arctan r) = 2 * arctan r / π - 2 / π * arctan √(r ^ 2 / (2 + r ^ 2)) := by
  refine f_eq (sin_nonneg_of_nonneg_of_le_pi (arctan_pos.2 hr).le (by linarith [arctan_lt_pi_div_two r, pi_pos]))
    (sqrt_nonneg _) ?_
  rw [sin_sq_arctan, sq_sqrt (by positivity)]
  field_simp; ring

lemma one_at {r r' : ℝ} (h0 : 0 < r) (h1 : 0 < r') (e : r' = (1 - r) / (1 + r)) :
    f (2 * arctan r) + f (π / 2 - 2 * arctan r) =
      1 / 2 - 2 / π * (arctan √(r ^ 2 / (2 + r ^ 2)) + arctan √(r' ^ 2 / (2 + r' ^ 2))) := by
  have hπ := pi_pos
  have a := arctan_refl h0
  rw [← e] at a
  rw [show π / 2 - 2 * arctan r = 2 * arctan r' by linarith, f_at h0, f_at h1, a]
  field_simp; ring

lemma two_at {r r' : ℝ} (h0 : 0 < r) (hr : r < 1) (h1 : 0 < r')
    (e : r' = (1 - 2 * r / (1 - r ^ 2)) / (1 + 2 * r / (1 - r ^ 2))) :
    f (2 * arctan r') + 2 * f ((π / 2 - 2 * arctan r') / 2) =
      1 / 2 - 2 / π * (arctan √(r' ^ 2 / (2 + r' ^ 2)) + 2 * arctan √(r ^ 2 / (2 + r ^ 2))) := by
  have hπ := pi_pos
  have d : 2 * arctan r = arctan (2 * r / (1 - r ^ 2)) := two_mul_arctan (by linarith) hr
  have a := arctan_refl (x := 2 * r / (1 - r ^ 2)) (div_pos (by linarith) (by nlinarith))
  rw [← e] at a
  rw [show (π / 2 - 2 * arctan r') / 2 = 2 * arctan r by linarith, f_at h0, f_at h1]
  have : arctan r' = π / 4 - 2 * arctan r := by linarith
  rw [this]; field_simp; ring

lemma num_close {N X : ℝ} (h : 2 * X ≤ (1 / 2 - N) * π) : N ≤ 1 / 2 - 2 / π * X := by
  have hπ := pi_pos
  have : 2 / π * X ≤ 1 / 2 - N := by rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; exact h
  linarith

lemma f_mono : Monotone f := by
  refine monotone_of_deriv_nonneg (fun x => f_deriv.differentiableAt) fun x => ?_
  rw [f_deriv.deriv]
  exact div_nonneg (sub_nonneg.2 (sin_le_one _)) pi_pos.le

/-! ### Corners -/

lemma cos_two_atan (r : ℝ) : cos (2 * arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
  have : (1 + r ^ 2) ≠ 0 := by positivity
  rw [cos_two_mul, cos_sq_arctan]; field_simp; ring

lemma sin_two_atan (r : ℝ) : sin (2 * arctan r) = 2 * r / (1 + r ^ 2) := by
  have h := cos_arctan_pos r
  have t : sin (arctan r) = r * cos (arctan r) := by
    have := tan_arctan r; rw [tan_eq_sin_div_cos, div_eq_iff h.ne'] at this; exact this
  rw [sin_two_mul, t, show 2 * (r * cos (arctan r)) * cos (arctan r) = 2 * r * cos (arctan r) ^ 2 by ring,
    cos_sq_arctan]; ring

lemma two_atan_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : 0 ≤ 2 * arctan r ∧ 2 * arctan r ≤ π / 2 := by
  have := arctan_nonneg.2 h0
  have := arctan_strictMono.monotone h1
  rw [arctan_one] at this
  constructor <;> linarith

/-- A corner that is good at the ends of a range of `s` and of `θ` is good in the whole range. -/
lemma corner_of {r₀ r₁ t₀ t₁ s θ y t : ℝ} (r0 : 0 ≤ r₀) (r1 : r₁ ≤ 2 / 5) (q0 : 0 ≤ t₀) (q1 : t₁ ≤ 1)
    (h1 : 2 * arctan r₀ ≤ s) (h2 : s ≤ 2 * arctan r₁) (h3 : 2 * arctan t₀ ≤ θ) (h4 : θ ≤ 2 * arctan t₁)
    (y0 : 0 < y) (y1 : y < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (c1 : (1 - r₀ ^ 2) / (1 + r₀ ^ 2) - 2 * r₀ / (1 + r₀ ^ 2) * t < y)
    (c2 : 2 * r₁ / (1 + r₁ ^ 2) + (1 - r₁ ^ 2) / (1 + r₁ ^ 2) * t < y)
    (c3 : 1 < (1 - t₀ ^ 2) / (1 + t₀ ^ 2) * y + 2 * t₀ / (1 + t₀ ^ 2) * t)
    (c4 : 1 < (1 - t₁ ^ 2) / (1 + t₁ ^ 2) * y + 2 * t₁ / (1 + t₁ ^ 2) * t) : Corner s θ y t := by
  have hπ := pi_pos
  rw [← cos_two_atan, ← sin_two_atan] at c1 c2 c3 c4
  have s0 : 0 ≤ 2 * arctan r₀ := by have := arctan_nonneg.2 r0; linarith
  have s1 : 2 * arctan r₁ ≤ π / 4 := by
    have h : 2 * arctan (2 / 5) = arctan (2 * (2 / 5) / (1 - (2 / 5) ^ 2)) :=
      two_mul_arctan (by norm_num) (by norm_num)
    have := arctan_strictMono.monotone r1
    have := arctan_strictMono.monotone (show (2 * (2 / 5) / (1 - (2 / 5) ^ 2) : ℝ) ≤ 1 by norm_num)
    rw [arctan_one] at this; linarith
  have cs : sin s ≤ cos s := by
    rw [← cos_pi_div_two_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have ss : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  refine ⟨y0, y1, ht0, ht1, ?_, ?_, ?_⟩
  · have a1 := cos_le_cos_of_nonneg_of_le_pi s0 (by linarith) h1
    have a2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · rw [abs_of_nonneg (by nlinarith)]
    refine lt_of_le_of_lt ?_ c2
    -- `sin s + t cos s` grows with `s` up to `π/4`
    set S := 2 * arctan r₁
    have e1 : sin S - sin s = 2 * sin ((S - s) / 2) * cos ((S + s) / 2) := sin_sub_sin _ _
    have e2 : cos S - cos s = -2 * sin ((S + s) / 2) * sin ((S - s) / 2) := cos_sub_cos _ _
    have p : 0 ≤ sin ((S - s) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have q : sin ((S + s) / 2) ≤ cos ((S + s) / 2) := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have q' : 0 ≤ sin ((S + s) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have : t * sin ((S + s) / 2) ≤ cos ((S + s) / 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this p]
  · obtain ⟨u0, -⟩ := two_atan_mem q0 (r := t₀) (by
      by_contra hc
      have := arctan_strictMono.monotone q1
      have := arctan_strictMono (not_le.1 hc)
      linarith)
    have u1 : 2 * arctan t₁ ≤ π / 2 := by
      have := arctan_strictMono.monotone q1; rw [arctan_one] at this; linarith
    set A := 2 * arctan t₀
    set B := 2 * arctan t₁
    rcases h3.eq_or_lt with e | h3
    · rw [← e]; exact c3
    have D : 0 < sin (B - A) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have l0 : 0 ≤ sin (B - θ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have m0 : 0 < sin (θ - A) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have sub : sin (B - A) ≤ sin (B - θ) + sin (θ - A) := by
      rw [show B - A = (B - θ) + (θ - A) by ring, sin_add]
      nlinarith [cos_le_one (B - θ), cos_le_one (θ - A)]
    have lin : sin (B - A) * (cos θ * y + sin θ * t) =
        sin (B - θ) * (cos A * y + sin A * t) + sin (θ - A) * (cos B * y + sin B * t) := by
      have e1 := sin_sq_add_cos_sq θ
      simp only [sin_sub]; ring
    have : sin (B - A) * 1 < sin (B - A) * (cos θ * y + sin θ * t) := by
      rw [lin]; nlinarith
    exact lt_of_mul_lt_mul_left this D.le

lemma tri_close {N w a₀ a₁ a₂ n₀ n₁ n₂ : ℝ} (h0 : 0 < n₀) (h1 : 0 < n₁) (h2 : 0 < n₂) (hw : 0 ≤ w)
    (e0 : a₀ ≤ n₀ ^ 2) (e1 : a₁ ≤ n₁ ^ 2) (e2 : a₂ ≤ n₂ ^ 2) (a : 0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧
      w * (4 * 3.1416 * (n₀ * n₁ * n₂)) ≤ N) : w ≤ N / (4 * π * (√a₀ * √a₁ * √a₂)) := by
  obtain ⟨p0, p1, p2, h⟩ := a
  have hπ := pi_pos
  have s0 : √a₀ ≤ n₀ := sqrt_le_iff.2 ⟨h0.le, e0⟩
  have s1 : √a₁ ≤ n₁ := sqrt_le_iff.2 ⟨h1.le, e1⟩
  have s2 : √a₂ ≤ n₂ := sqrt_le_iff.2 ⟨h2.le, e2⟩
  have q0 := sqrt_pos.2 p0; have q1 := sqrt_pos.2 p1; have q2 := sqrt_pos.2 p2
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hw) h
  have := pi_lt_d4
  gcongr

end BowtieWings
