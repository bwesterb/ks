import SeparatedIslands.Statement
import FrameRings.Space
import TouchingIslands.Vec
import TouchingIslands.Space

/-! # The distance bound for two caps of any radius, in any dimension -/

open scoped InnerProductSpace
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands

section Vec
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The angle between the lines of two unit vectors. -/
noncomputable def lang (a b : H) : ℝ := arccos |⟪a, b⟫_ℝ|

lemma lang_comm (a b : H) : lang a b = lang b a := by unfold lang; rw [real_inner_comm]

lemma lang_eq {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    lang a b = min (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b)) := by
  rw [lang, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle, ← Real.arccos_neg, ha, hb, mul_one, div_one]
  rcases le_total 0 ⟪a, b⟫_ℝ with h | h
  · rw [abs_of_nonneg h, min_eq_left (Real.antitone_arccos (by linarith))]
  · rw [abs_of_nonpos h, min_eq_right (Real.antitone_arccos (by linarith))]

lemma lang_triangle {a b c : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) : lang a c ≤ lang a b + lang b c := by
  have t := fun x y z : H => InnerProductGeometry.angle_le_angle_add_angle x y z
  have h1 := t a b c
  have h2 := t a b (-c)
  have h3 := t a (-b) c
  have h4 := t a (-b) (-c)
  have e1 : InnerProductGeometry.angle (-b) c = InnerProductGeometry.angle b (-c) := by
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right]
  rw [InnerProductGeometry.angle_neg_neg] at h4
  rw [e1] at h3
  rw [lang_eq ha hc, lang_eq ha hb, lang_eq hb hc]
  rcases min_choice (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b)) with e | e <;>
    rcases min_choice (InnerProductGeometry.angle b c) (InnerProductGeometry.angle b (-c)) with e' | e' <;>
    rw [e, e']
  exacts [(min_le_left _ _).trans h1, (min_le_right _ _).trans h2, (min_le_right _ _).trans h4,
    (min_le_left _ _).trans h3]

lemma self_inner {a : H} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num

lemma abs_le_one {a b : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |⟪a, b⟫_ℝ| ≤ 1 := by
  have := abs_real_inner_le_norm a b; rwa [ha, hb, one_mul] at this

/-- Two orthogonal vectors, one of them a unit vector: Bessel. -/
lemma bessel2 {p y b : H} (hp : ‖p‖ = 1) (hy : ‖y‖ = 1) (o : ⟪y, b⟫_ℝ = 0) : ⟪p, b⟫_ℝ ^ 2 ≤ (1 - ⟪p, y⟫_ℝ ^ 2) * ⟪b, b⟫_ℝ := by
  have h := real_inner_mul_inner_self_le (p - ⟪p, y⟫_ℝ • y) b
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hp, self_inner hy, o,
    real_inner_comm p y] at h
  nlinarith [h]

/-- **The middle of two rays.**  `x`, `z` orthogonal to `y`; `p` has products at least `k ≥ 0` with both; then its product with `y` is small.  No
condition on signs: if `p` is on opposite sides of `x` and `z` (oriented to `x·z ≥ 0`), the bound is even better. -/
lemma middle {p x z y : H} {k : ℝ} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) (yx : ⟪y, x⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0)
    (k0 : 0 ≤ k) (h1 : k ≤ |⟪p, x⟫_ℝ|) (h2 : k ≤ |⟪p, z⟫_ℝ|) : ⟪p, y⟫_ℝ ^ 2 ≤ 1 - 2 * k ^ 2 / (1 + |⟪x, z⟫_ℝ|) := by
  obtain ⟨s, hs, hs3⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * (⟪p, x⟫_ℝ * ⟪p, z⟫_ℝ) := by
    rcases le_total 0 (⟪p, x⟫_ℝ * ⟪p, z⟫_ℝ) with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hs1 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s * ⟪x, z⟫_ℝ ≤ |⟪x, z⟫_ℝ| := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have h := bessel2 (b := x + s • z) hp hy (by rw [inner_add_right, real_inner_smul_right, yx, yz]; ring)
  have e1 : ⟪x + s • z, x + s • z⟫_ℝ = 2 * (1 + s * ⟪x, z⟫_ℝ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hx, self_inner hz, real_inner_comm x z]
    linear_combination hs1
  have e2 : 4 * k ^ 2 ≤ ⟪p, x + s • z⟫_ℝ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right]
    have a1 : k ^ 2 ≤ ⟪p, x⟫_ℝ ^ 2 := by rw [← sq_abs ⟪p, x⟫_ℝ]; exact pow_le_pow_left₀ k0 h1 2
    have a2 : k ^ 2 ≤ ⟪p, z⟫_ℝ ^ 2 := by rw [← sq_abs ⟪p, z⟫_ℝ]; exact pow_le_pow_left₀ k0 h2 2
    have a3 : k ^ 2 ≤ s * (⟪p, x⟫_ℝ * ⟪p, z⟫_ℝ) := by
      refine (sq_le_sq₀ (by positivity) hs3).1 ?_
      calc (k ^ 2) ^ 2 = k ^ 2 * k ^ 2 := by ring
        _ ≤ ⟪p, x⟫_ℝ ^ 2 * ⟪p, z⟫_ℝ ^ 2 := mul_le_mul a1 a2 (by positivity) (by positivity)
        _ = _ := by rw [mul_pow, hs1]; ring
    have : (⟪p, x⟫_ℝ + s * ⟪p, z⟫_ℝ) ^ 2 = ⟪p, x⟫_ℝ ^ 2 + ⟪p, z⟫_ℝ ^ 2 + 2 * (s * (⟪p, x⟫_ℝ * ⟪p, z⟫_ℝ)) := by
      linear_combination ⟪p, z⟫_ℝ ^ 2 * hs1
    rw [this]; linarith
  rw [e1] at h
  have m0 : 0 < 1 + |⟪x, z⟫_ℝ| := by positivity
  have y1 : 0 ≤ 1 - ⟪p, y⟫_ℝ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_le_one hp hy) 2; rw [sq_abs] at this; linarith
  have h' := mul_le_mul_of_nonneg_left (show 2 * (1 + s * ⟪x, z⟫_ℝ) ≤ 2 * (1 + |⟪x, z⟫_ℝ|) by linarith) y1
  have : 2 * k ^ 2 / (1 + |⟪x, z⟫_ℝ|) ≤ 1 - ⟪p, y⟫_ℝ ^ 2 := by rw [div_le_iff₀ m0]; linarith
  linarith

/-- **The distance bound, caps of any radius, any dimension.**  `p` is within `arccos k` of the lines of `x` and `z`, `q` within
`arccos l` of the line of `y`, and `y` is orthogonal to `x` and `z`. -/
theorem cap_distance {p q x z y : H} {k l : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (hy : ‖y‖ = 1)
    (yx : ⟪y, x⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0) (k0 : 0 ≤ k) (h1 : k ≤ |⟪p, x⟫_ℝ|) (h2 : k ≤ |⟪p, z⟫_ℝ|)
    (h3 : l ≤ |⟪q, y⟫_ℝ|) :
    arccos √(1 - 2 * k ^ 2 / (1 + |⟪x, z⟫_ℝ|)) - arccos l ≤ lang p q ∧
      (-1 ≤ l → l < |⟪q, y⟫_ℝ| → arccos √(1 - 2 * k ^ 2 / (1 + |⟪x, z⟫_ℝ|)) - arccos l < lang p q) := by
  have m := middle hp hx hz hy yx yz k0 h1 h2
  have a1 : arccos √(1 - 2 * k ^ 2 / (1 + |⟪x, z⟫_ℝ|)) ≤ lang p y := by
    refine Real.antitone_arccos ?_
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt m
  have a2 : lang q y ≤ arccos l := Real.antitone_arccos h3
  have t := lang_triangle hp hq hy
  refine ⟨by linarith, fun l0 h => ?_⟩
  have a3 : lang q y < arccos l := Real.strictAntiOn_arccos ⟨l0, h3.trans (abs_le_one hq hy)⟩ ⟨by linarith [abs_nonneg ⟪q, y⟫_ℝ], abs_le_one hq hy⟩ h
  linarith

/-- `(2 sin (δ/2))²` for the angle `δ` of two lines. -/
lemma chord_sq {p q : H} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (2 * sin (lang p q / 2)) ^ 2 = 2 - 2 * |⟪p, q⟫_ℝ| := by
  have h : cos (lang p q) = |⟪p, q⟫_ℝ| := Real.cos_arccos (by linarith [abs_nonneg ⟪p, q⟫_ℝ]) (abs_le_one hp hq)
  have := Real.cos_sq (lang p q / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), h] at this
  have := Real.sin_sq_add_cos_sq (lang p q / 2)
  nlinarith

/-- **Two orthogonal components.** -/
theorem two_components {p q x y : H} {A B : ℝ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (xy : ⟪x, y⟫_ℝ = 0)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h1 : A ≤ |⟪p, x⟫_ℝ| - |⟪q, x⟫_ℝ|) (h2 : B ≤ |⟪q, y⟫_ℝ| - |⟪p, y⟫_ℝ|) :
    √(A ^ 2 + B ^ 2) ≤ 2 * sin (lang p q / 2) := by
  have s0 : 0 ≤ sin (lang p q / 2) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (Real.arccos_nonneg _) (by norm_num)) ?_
    have : lang p q ≤ pi := Real.arccos_le_pi _
    linarith [Real.pi_pos]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  rw [chord_sq hp hq]
  obtain ⟨s, hs, e⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ⟪p, q⟫_ℝ = |⟪p, q⟫_ℝ| := by
    rcases le_total 0 ⟪p, q⟫_ℝ with h | h
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have sa : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  let v := p - s • q
  have vv : ⟪v, v⟫_ℝ = 2 - 2 * |⟪p, q⟫_ℝ| := by
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hp, self_inner hq, real_inner_comm p q]
    rw [← e]; linear_combination s2
  have c1 : A ^ 2 ≤ ⟪v, x⟫_ℝ ^ 2 := by
    rw [← sq_abs ⟪v, x⟫_ℝ]
    refine pow_le_pow_left₀ A0 (h1.trans ?_) 2
    have := abs_sub_abs_le_abs_sub ⟪p, x⟫_ℝ (s * ⟪q, x⟫_ℝ)
    rw [abs_mul, sa, one_mul] at this
    simpa only [v, inner_sub_left, real_inner_smul_left] using this
  have c2 : B ^ 2 ≤ ⟪v, y⟫_ℝ ^ 2 := by
    rw [← sq_abs ⟪v, y⟫_ℝ]
    refine pow_le_pow_left₀ B0 (h2.trans ?_) 2
    have := abs_sub_abs_le_abs_sub (s * ⟪q, y⟫_ℝ) ⟪p, y⟫_ℝ
    rw [abs_mul, sa, one_mul, abs_sub_comm] at this
    simpa only [v, inner_sub_left, real_inner_smul_left] using this
  have b : ⟪v, x⟫_ℝ ^ 2 + ⟪v, y⟫_ℝ ^ 2 ≤ ⟪v, v⟫_ℝ := by
    have h : 0 ≤ ⟪v - ⟪v, x⟫_ℝ • x - ⟪v, y⟫_ℝ • y, v - ⟪v, x⟫_ℝ • x - ⟪v, y⟫_ℝ • y⟫_ℝ := real_inner_self_nonneg
    have yx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact xy
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, self_inner hx, self_inner hy, xy, yx,
      real_inner_comm v x, real_inner_comm v y] at h
    nlinarith [h]
  linarith

end Vec

/-! ### The functions of the text -/

lemma half_eq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma arccos_c : arccos (1 / √2) = pi / 4 := by
  rw [← Real.cos_pi_div_four.trans (show √2 / 2 = 1 / √2 by rw [div_eq_div_iff (by norm_num) (by positivity)]; norm_num),
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

/-- `tan² (θ/2) = (1 - cos θ) / (1 + cos θ)`. -/
lemma tan_half_sq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) : tan (θ / 2) ^ 2 = (1 - cos θ) / (1 + cos θ) := by
  have c : 0 < cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have e := Real.cos_sq (θ / 2)
  have e' := Real.sin_sq_add_cos_sq (θ / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_div_iff (by positivity) (by nlinarith)]
  rw [show sin (θ / 2) ^ 2 = 1 - cos (θ / 2) ^ 2 by linarith, e]; ring

lemma tan_half_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) : 0 ≤ tan (θ / 2) ^ 2 ∧ tan (θ / 2) ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have c : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  rw [tan_half_sq h0 h1, div_le_one (by linarith)]; linarith

/-- `cos (π/4 + a)² = (1 - sin 2a)/2`. -/
lemma cos_shift (a : ℝ) : cos (pi / 4 + a) ^ 2 = (1 - sin (2 * a)) / 2 := by
  rw [Real.cos_sq, show 2 * (pi / 4 + a) = 2 * a + pi / 2 by ring, Real.cos_add_pi_div_two]; ring

lemma apart_mem {θ : ℝ} : 0 ≤ apart θ ∧ apart θ ≤ pi / 4 := by
  unfold apart
  have := Real.arcsin_nonneg.2 (sq_nonneg (tan (θ / 2)))
  have := Real.arcsin_le_pi_div_two (tan (θ / 2) ^ 2)
  constructor <;> linarith

/-- The general bound for two radii of 45 degrees is `apart`. -/
lemma apart_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) :
    arccos √(1 - 2 * (1 / √2) ^ 2 / (1 + cos θ)) - arccos (1 / √2) = apart θ := by
  have c : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have e : 1 - 2 * (1 / √2) ^ 2 / (1 + cos θ) = cos (pi / 4 + apart θ) ^ 2 := by
    obtain ⟨t0, t1⟩ := tan_half_mem h0 h1
    rw [cos_shift, apart, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sin_arcsin (by linarith) t1, half_eq, tan_half_sq h0 h1]
    field_simp; ring
  have m := apart_mem (θ := θ)
  rw [e, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩), Real.arccos_cos (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]), arccos_c]; ring

/-- The bound on a turn, read backwards. -/
lemma le_maxTurn {θ δ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) (d1 : δ ≤ pi / 4) (h : apart θ ≤ δ) : θ ≤ maxTurn δ := by
  have a0 := (apart_mem (θ := θ)).1
  obtain ⟨t0, t1⟩ := tan_half_mem h0 h1
  have k : tan (θ / 2) ^ 2 ≤ sin (2 * δ) := by
    rw [← Real.sin_arcsin (by linarith) t1]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ (by linarith) (by unfold apart at h; linarith)
    linarith [Real.neg_pi_div_two_le_arcsin (tan (θ / 2) ^ 2)]
  have t : 0 ≤ tan (θ / 2) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have : θ / 2 ≤ arctan √(sin (2 * δ)) := by
    rw [← Real.arctan_tan (x := θ / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    exact Real.arctan_mono (Real.le_sqrt_of_sq_le k)
  unfold maxTurn; linarith

/-- `apart` is strictly increasing on `[0, π/2]`. -/
lemma apart_strict {θ φ : ℝ} (h0 : 0 ≤ θ) (h : θ < φ) (h1 : φ ≤ pi / 2) : apart θ < apart φ := by
  have t0 : 0 ≤ tan (θ / 2) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have t1 : tan (θ / 2) < tan (φ / 2) := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have := Real.strictMonoOn_arcsin ⟨by linarith [(tan_half_mem h0 (h.le.trans h1)).1], (tan_half_mem h0 (h.le.trans h1)).2⟩
    ⟨by linarith [(tan_half_mem (h0.trans h.le) h1).1], (tan_half_mem (h0.trans h.le) h1).2⟩ (pow_lt_pow_left₀ t1 t0 (by norm_num : (2:ℕ) ≠ 0))
  unfold apart; linarith

/-- `apart θ < d` in terms of the scalar product `m = cos θ`. -/
lemma ratio_lt {θ d : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) (d1 : d ≤ pi / 4) (h : apart θ < d) : ratio d < cos θ := by
  have a0 := (apart_mem (θ := θ)).1
  obtain ⟨t0, t1⟩ := tan_half_mem h0 h1
  have k : tan (θ / 2) ^ 2 < sin (2 * d) := by
    rw [← Real.sin_arcsin (by linarith) t1]
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ (by linarith) (by unfold apart at h; linarith)
    linarith [Real.neg_pi_div_two_le_arcsin (tan (θ / 2) ^ 2)]
  have c : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  rw [tan_half_sq h0 h1, div_lt_iff₀ (by linarith)] at k
  have s0 : 0 < 1 + sin (2 * d) := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * d) (by linarith) (by linarith [Real.pi_pos]); linarith
  rw [ratio, div_lt_iff₀ s0]; linarith

/-- `1 - drop θ` is `√2` times the largest possible product with `y`. -/
lemma drop_eq {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ pi / 2) :
    √(1 - 2 * (1 / √2) ^ 2 / (1 + cos θ)) = 1 / √2 * (1 - drop θ) := by
  have c : 0 ≤ cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have : 1 - 2 * (1 / √2) ^ 2 / (1 + cos θ) = (1 / √2) ^ 2 * (1 - tan (θ / 2) ^ 2) := by
    rw [half_eq, tan_half_sq h0 h1]; field_simp; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), drop]; ring

lemma drop_nonneg (θ : ℝ) : 0 ≤ drop θ := by
  have : √(1 - tan (θ / 2) ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith [sq_nonneg (tan (θ / 2))]
  unfold drop; linarith

end SeparatedIslands
