import FrameCover.Spin

/-! # Closed forms of `A(t)` and `B(t)` -/

open MeasureTheory

namespace FrameCover

/-! ### Bands `|cos 2θ| < k` -/

lemma per_ind (k : ℝ) : Function.Periodic ({θ : ℝ | |Real.cos (2 * θ)| < k}.indicator fun _ => (1:ℝ)) (Real.pi / 2) := fun θ => by
  have : |Real.cos (2 * (θ + Real.pi / 2))| = |Real.cos (2 * θ)| := by
    rw [show 2 * (θ + Real.pi / 2) = 2 * θ + Real.pi by ring, Real.cos_add_pi, abs_neg]
  simp only [Set.indicator, Set.mem_setOf_eq, this]

lemma band_measurable (k : ℝ) : MeasurableSet {θ : ℝ | |Real.cos (2 * θ)| < k} := measurableSet_lt (by fun_prop) measurable_const

/-- The share of the angles with `|cos 2θ| < k`. -/
lemma circ_lt {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) : circ.real {θ | |Real.cos (2 * θ)| < k} = 2 / Real.pi * Real.arcsin k := by
  have hπ := Real.pi_pos
  have a0 := Real.arcsin_nonneg.2 h0
  have a1 := Real.arcsin_le_pi_div_two k
  have m := band_measurable k
  rw [circ_real m]
  have int : ∀ a b, IntervalIntegrable ({θ : ℝ | |Real.cos (2 * θ)| < k}.indicator fun _ => (1:ℝ)) volume a b := fun a b =>
    ⟨(integrable_const (1:ℝ)).indicator m, (integrable_const (1:ℝ)).indicator m⟩
  have p := (per_ind k).intervalIntegral_add_zsmul_eq 4 0 int
  rw [show (0:ℝ) + (4:ℤ) • (Real.pi / 2) = 2 * Real.pi by simp; ring, zero_add] at p
  rw [p, intervalIntegral.integral_of_le (by linarith),
    show ∫ θ in Set.Ioc 0 (Real.pi / 2), {θ : ℝ | |Real.cos (2 * θ)| < k}.indicator (fun _ => (1:ℝ)) θ = _ from integral_indicator_one m,
    measureReal_restrict_apply m]
  have e : {θ : ℝ | |Real.cos (2 * θ)| < k} ∩ Set.Ioc 0 (Real.pi / 2) =
      Set.Ioo (Real.pi / 4 - Real.arcsin k / 2) (Real.pi / 4 + Real.arcsin k / 2) := by
    ext θ
    have c : Real.cos (2 * θ) = Real.sin (Real.pi / 2 - 2 * θ) := (Real.sin_pi_div_two_sub _).symm
    constructor
    · rintro ⟨h, h2, h3⟩
      have h : |Real.cos (2 * θ)| < k := h
      rw [c, abs_lt] at h
      have r : Real.pi / 2 - 2 * θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
      have q1 := (Real.lt_arcsin_iff_sin_lt r ⟨by linarith, h1⟩).2 h.2
      have q2 := (Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ r).2 h.1
      rw [Real.arcsin_neg] at q2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h2, h3⟩
      have r : Real.pi / 2 - 2 * θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
      refine ⟨?_, by linarith, by linarith⟩
      show |Real.cos (2 * θ)| < k
      rw [c, abs_lt]
      exact ⟨(Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩ r).1 (by rw [Real.arcsin_neg]; linarith),
        (Real.lt_arcsin_iff_sin_lt r ⟨by linarith, h1⟩).1 (by linarith)⟩
  rw [e, Real.volume_real_Ioo_of_le (by linarith)]
  simp only [zsmul_eq_mul]; push_cast; field_simp; ring

/-- The same for every set between the open and the closed band. -/
lemma circ_band {k : ℝ} (h0 : 0 ≤ k) (h1 : k ≤ 1) {S : Set ℝ} (hl : ∀ θ, |Real.cos (2 * θ)| < k → θ ∈ S)
    (hu : ∀ θ ∈ S, |Real.cos (2 * θ)| ≤ k) : circ.real S = 2 / Real.pi * Real.arcsin k := by
  rw [← circ_lt h0 h1]
  refine measureReal_congr ?_
  have c : {θ : ℝ | |Real.cos (2 * θ)| = k}.Countable := by
    refine ((level 0 ((1 + k) / 2)).union (level 0 ((1 - k) / 2))).mono fun θ h => ?_
    have h : |Real.cos (2 * θ)| = k := h
    have c2 := Real.cos_two_mul θ
    rcases abs_eq h0 |>.1 h with q | q
    · left; show Real.cos (θ - 0) ^ 2 = _; rw [sub_zero]; linarith
    · right; show Real.cos (θ - 0) ^ 2 = _; rw [sub_zero]; linarith
  have n : ∀ᵐ θ ∂circ, ¬|Real.cos (2 * θ)| = k := ae_iff.2 (circ_ac (by simpa using c.measure_zero volume))
  filter_upwards [n] with θ hθ
  exact propext ⟨fun h => lt_of_le_of_ne (hu θ h) hθ, hl θ⟩

/-! ### Coordinates in terms of `cos 2θ` -/

lemma cy_sq {t : ℝ} (ht : t ^ 2 ≤ 1) (θ : ℝ) : cy t θ 1 ^ 2 = (1 - t ^ 2) * (1 + Real.cos (2 * θ)) / 2 ∧
    cy t θ 2 ^ 2 = (1 - t ^ 2) * (1 - Real.cos (2 * θ)) / 2 := by
  have r := Real.sq_sqrt (sub_nonneg.2 ht)
  constructor
  · show (√(1 - t ^ 2) * |Real.cos θ|) ^ 2 = _
    rw [mul_pow, r, sq_abs, Real.cos_two_mul]; ring
  · show (√(1 - t ^ 2) * |Real.sin θ|) ^ 2 = _
    rw [mul_pow, r, sq_abs, Real.sin_sq, Real.cos_two_mul]; ring

lemma cy_nonneg {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) (i : Fin 3) : 0 ≤ cy t θ i := by
  fin_cases i
  · exact ht
  · exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  · exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

lemma cy_sum {t : ℝ} (ht : t ^ 2 ≤ 1) (θ : ℝ) : cy t θ 0 ^ 2 + cy t θ 1 ^ 2 + cy t θ 2 ^ 2 = 1 := by
  obtain ⟨a, b⟩ := cy_sq ht θ
  rw [a, b]; show t ^ 2 + _ + _ = 1; ring

/-- A gap, in terms of the phase. -/
lemma gp_iff {t : ℝ} (ht : t ^ 2 < 1 / 2) (θ : ℝ) : Gp (cy t θ) ↔ (1 - t ^ 2) * |Real.cos (2 * θ)| < t ^ 2 := by
  obtain ⟨a, b⟩ := cy_sq (t := t) (by linarith) θ
  have r : 0 < 1 - t ^ 2 := by linarith
  rw [show (1 - t ^ 2) * |Real.cos (2 * θ)| = |(1 - t ^ 2) * Real.cos (2 * θ)| by rw [abs_mul, abs_of_pos r], abs_lt]
  constructor
  · intro g
    have g1 := g 1; have g2 := g 2
    rw [a] at g1; rw [b] at g2
    constructor <;> linarith
  · rintro ⟨g1, g2⟩ i
    fin_cases i
    · exact ht
    · show cy t θ 1 ^ 2 < _; rw [a]; linarith
    · show cy t θ 2 ^ 2 < _; rw [b]; linarith

/-- **`A(t) = (2/π) arcsin (t²/(1-t²))`** for `t² < 1/2`. -/
theorem A_eq {t : ℝ} (ht : t ^ 2 < 1 / 2) : A t = 2 / Real.pi * Real.arcsin (t ^ 2 / (1 - t ^ 2)) := by
  have r : 0 < 1 - t ^ 2 := by linarith
  have k : ∀ θ, Gp (cy t θ) ↔ |Real.cos (2 * θ)| < t ^ 2 / (1 - t ^ 2) := fun θ => by
    rw [gp_iff ht, lt_div_iff₀ r, mul_comm]
  exact circ_band (by positivity) (by rw [div_le_one r]; linarith) (fun θ h => (k θ).2 h) fun θ h => ((k θ).1 h).le

/-! ### The failure of (1) at the first coordinate -/

lemma prod_eq {t : ℝ} (ht : t ^ 2 ≤ 1) (θ : ℝ) : (1 - 2 * cy t θ 1 ^ 2) * (1 - 2 * cy t θ 2 ^ 2) =
    t ^ 4 - (1 - t ^ 2) ^ 2 * |Real.cos (2 * θ)| ^ 2 := by
  obtain ⟨a, b⟩ := cy_sq ht θ
  rw [a, b, sq_abs]; ring

/-- The band `k(t) = √(1 - 2/(1+t)²)`. -/
noncomputable def kb (t : ℝ) : ℝ := √(1 - (√2 / (1 + t)) ^ 2)

lemma kb_sq {t : ℝ} (h : √2 - 1 ≤ t) : kb t ^ 2 * (1 + t) ^ 2 = (1 + t) ^ 2 - 2 := by
  have h2 := s2_gt
  have p : 0 < 1 + t := by linarith
  unfold kb
  rw [Real.sq_sqrt]
  · rw [div_pow, sq2]; field_simp
  · rw [sub_nonneg, sq_le_one_iff₀ (by positivity), div_le_one p]; linarith

lemma kb_mem {t : ℝ} : 0 ≤ kb t ∧ kb t ≤ 1 := ⟨Real.sqrt_nonneg _, by
  unfold kb; rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg (√2 / (1 + t))]⟩

lemma arcsin_kb {t : ℝ} (h : 0 ≤ t) : Real.arcsin (kb t) = Real.arccos (√2 / (1 + t)) :=
  (Real.arccos_eq_arcsin (by positivity)).symm

/-- Inequality (1) at the first coordinate, for `√2-1 ≤ t ≤ 1/2`. -/
lemma first_iff {t : ℝ} (h : √2 - 1 ≤ t) (h' : t ≤ 1 / 2) (θ : ℝ) :
    (|Real.cos (2 * θ)| < kb t → Gp (cy t θ) ∧ One (cy t θ) 0) ∧ (Gp (cy t θ) → OneW (cy t θ) 0 → |Real.cos (2 * θ)| ≤ kb t) := by
  have h2 := s2_gt
  have t0 : 0 < t := by linarith
  have t1 : t ^ 2 < 1 / 2 := by nlinarith
  have k := kb_sq h
  obtain ⟨k0, k1⟩ := kb_mem (t := t)
  have c0 := abs_nonneg (Real.cos (2 * θ))
  set C := |Real.cos (2 * θ)| with hC
  have e : (1 - t ^ 2) ^ 2 * kb t ^ 2 = t ^ 4 - (1 - 2 * t) ^ 2 := by
    have : (1 - t ^ 2) ^ 2 * kb t ^ 2 = (1 - t) ^ 2 * (kb t ^ 2 * (1 + t) ^ 2) := by ring
    rw [this, k]; ring
  have r : 0 < 1 - t ^ 2 := by linarith
  have r2 : 0 < (1 - t ^ 2) ^ 2 := by positivity
  rw [one_iff _ (i := 0) (j := 1) (k := 2) (by unfold D3; decide), oneW_iff _ (i := 0) (j := 1) (k := 2) (by unfold D3; decide),
    prod_eq (by linarith), ← hC, show cy t θ 0 = t from rfl, gp_iff t1, ← hC]
  constructor
  · intro q
    have q2 : C ^ 2 < kb t ^ 2 := by nlinarith
    have q3 : (1 - t ^ 2) ^ 2 * C ^ 2 < t ^ 4 - (1 - 2 * t) ^ 2 := by rw [← e]; exact mul_lt_mul_of_pos_left q2 r2
    constructor
    · have : ((1 - t ^ 2) * C) ^ 2 < (t ^ 2) ^ 2 := by nlinarith [sq_nonneg (1 - 2 * t)]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
    · have : 1 - 2 * t < √(t ^ 4 - (1 - t ^ 2) ^ 2 * C ^ 2) := by rw [Real.lt_sqrt (by linarith)]; linarith
      linarith
  · intro g q
    have q1 : 1 - 2 * t ≤ √(t ^ 4 - (1 - t ^ 2) ^ 2 * C ^ 2) := by linarith
    by_contra n
    push Not at n
    have q2 : kb t ^ 2 < C ^ 2 := by nlinarith
    have q3 : t ^ 4 - (1 - 2 * t) ^ 2 < (1 - t ^ 2) ^ 2 * C ^ 2 := by rw [← e]; exact mul_lt_mul_of_pos_left q2 r2
    rcases (show (0:ℝ) ≤ 1 - 2 * t by linarith).eq_or_lt with z | z
    · -- `t = 1/2`: here (1) says nothing, and the band is the whole gap
      have z' : t = 1 / 2 := by linarith
      subst z'
      nlinarith
    · rw [Real.le_sqrt' z] at q1; linarith

/-! ### `B(t)` -/

/-- At `t < 1/2` the two other inequalities follow from "gap". -/
lemma others {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) {θ : ℝ} (g : Gp (cy t θ)) : One (cy t θ) 1 ∧ One (cy t θ) 2 := by
  have s := cy_sum (t := t) (by nlinarith) θ
  have g1 := g 1; have g2 := g 2
  have z : cy t θ 0 ^ 2 ≤ 1 / 4 := by show t ^ 2 ≤ _; nlinarith
  exact ⟨one_of_half (cy_nonneg h0 θ 1) (by linarith), one_of_half (cy_nonneg h0 θ 2) (by linarith)⟩

lemma fin3 {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h i => by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]⟩

/-- **`B(t) = 0`** for `0 ≤ t ≤ √2-1`. -/
theorem B_zero {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ √2 - 1) : B t = 0 := by
  have h2 := s2_lt
  have t1 : t ^ 2 ≤ 1 := by nlinarith
  have sub : {θ | Gp (cy t θ) ∧ ∀ i, OneW (cy t θ) i} ⊆ {θ | Real.cos (θ - 0) ^ 2 = 1 / 2} := by
    rintro θ ⟨g, w⟩
    obtain ⟨a, b⟩ := oneW_low g (i := 0) (j := 1) (k := 2) (by unfold D3; decide) (cy_nonneg h0 θ 0) (cy_sum t1 θ) (w 0)
    have b := b (le_antisymm h a)
    obtain ⟨c1, c2⟩ := cy_sq t1 θ
    rw [c1, c2] at b
    have r : 0 < 1 - t ^ 2 := by nlinarith
    show Real.cos (θ - 0) ^ 2 = 1 / 2
    have c := Real.cos_two_mul θ
    have : (1 - t ^ 2) * Real.cos (2 * θ) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left r.ne'
    rw [sub_zero]; linarith
  have z := measure_mono_null sub (circ_ac ((level 0 (1 / 2)).measure_zero volume))
  unfold B Measure.real; rw [z]; rfl

/-- **`B(t) = (2/π) arccos (√2/(1+t))`** for `√2-1 ≤ t ≤ 1/2`. -/
theorem B_low {t : ℝ} (h : √2 - 1 ≤ t) (h' : t ≤ 1 / 2) : B t = 2 / Real.pi * Real.arccos (√2 / (1 + t)) := by
  have h2 := s2_gt
  have t0 : 0 ≤ t := by linarith
  rw [← arcsin_kb t0]
  refine circ_band kb_mem.1 kb_mem.2 (fun θ q => ?_) fun θ q => (first_iff h h' θ).2 q.1 (q.2 0)
  obtain ⟨g, o⟩ := (first_iff h h' θ).1 q
  obtain ⟨o1, o2⟩ := others t0 h' g
  exact ⟨g, fin3.2 ⟨o.weak, o1.weak, o2.weak⟩⟩

/-- The smaller root `u(t)`. -/
noncomputable def u (t : ℝ) : ℝ := (1 - √2 * t ^ 2 * √(1 - 2 * t ^ 2)) / (1 + 2 * t ^ 2)

/-- What is needed of `u(t)`: for `0 ≤ s`, and `s ≤ 1/2`, the polynomial of the text is at most 0 exactly from `u` on. -/
lemma u_facts {t : ℝ} (h : 1 / 2 < t) (h' : t ^ 2 < 1 / 2) :
    0 ≤ u t ∧ u t ≤ 1 / 2 ∧ 1 / 2 - t ^ 2 ≤ u t ^ 2 ∧
      ∀ s, s ≤ 1 / 2 → (2 * (1 + 2 * t ^ 2) * s ^ 2 - 4 * s + 1 + (1 - 2 * t ^ 2) ^ 2 ≤ 0 ↔ u t ≤ s) := by
  set a := 2 * t ^ 2 with ha
  have a1 : a < 1 := by linarith
  have a0 : 1 / 2 < a := by nlinarith
  set w := √2 * t ^ 2 * √(1 - a) with hw
  have w0 : 0 ≤ w := by positivity
  have w2 : w ^ 2 = a ^ 2 * (1 - a) / 2 := by
    rw [hw, mul_pow, mul_pow, sq2, Real.sq_sqrt (by linarith), ha]; ring
  have p : 0 < 1 + a := by linarith
  have ue : u t * (1 + a) = 1 - w := by unfold u; rw [← ha, ← hw]; field_simp
  have w1 : w ≤ 1 := by nlinarith
  have f : ∀ s, 2 * (1 + a) * s ^ 2 - 4 * s + 1 + (1 - a) ^ 2 = 2 * (s - u t) * ((1 + a) * s - (1 + w)) := by
    intro s
    have : 2 * (s - u t) * ((1 + a) * s - (1 + w)) = 2 * (1 + a) * s ^ 2 - 2 * s * (1 + w) - 2 * (u t * (1 + a)) * s + 2 * (u t) * (1 + w) := by
      ring
    rw [this, ue]
    have k : u t * (1 + w) = (1 - w ^ 2) / (1 + a) := by
      rw [eq_div_iff p.ne', mul_right_comm, ue]; ring
    have k2 : 2 * u t * (1 + w) = 1 + (1 - a) ^ 2 := by
      rw [mul_assoc, k, w2]; field_simp; ring
    rw [k2]; ring
  have neg : ∀ s, s ≤ 1 / 2 → (1 + a) * s - (1 + w) < 0 := fun s hs => by nlinarith
  have iff' : ∀ s, s ≤ 1 / 2 → (2 * (1 + a) * s ^ 2 - 4 * s + 1 + (1 - a) ^ 2 ≤ 0 ↔ u t ≤ s) := by
    intro s hs
    have n := neg s hs
    rw [f]
    constructor
    · intro q; by_contra c; push Not at c
      have := mul_pos_of_neg_of_neg (sub_neg.2 c) n
      linarith
    · intro q
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 q) n.le
      linarith
  have u0 : 0 ≤ u t := by unfold u; rw [← ha, ← hw]; exact div_nonneg (by linarith) p.le
  refine ⟨u0, (iff' _ le_rfl).1 (by nlinarith), ?_, iff'⟩
  -- the ordinary gap boundary
  set s0 := √(1 / 2 - t ^ 2) with hs
  have s2 : s0 ^ 2 = 1 / 2 - t ^ 2 := Real.sq_sqrt (by linarith)
  have s00 : 0 ≤ s0 := Real.sqrt_nonneg _
  have s1 : s0 < 1 / 2 := by nlinarith
  have v := f s0
  have e : 2 * (1 + a) * s0 ^ 2 - 4 * s0 + 1 + (1 - a) ^ 2 = (1 - 2 * s0) ^ 2 := by
    have : a = 1 - 2 * s0 ^ 2 := by rw [s2]; ring
    rw [this]; ring
  rw [e] at v
  have n := neg s0 s1.le
  have : s0 ≤ u t := by
    by_contra c; push Not at c
    have := mul_neg_of_pos_of_neg (sub_pos.2 c) n
    nlinarith [sq_nonneg (1 - 2 * s0)]
  rw [← s2]; exact pow_le_pow_left₀ s00 this 2

/-- **`B(t) = (2/π) arcsin (1 - 2u(t)²/(1-t²))`** for `1/2 < t < 1/√2`. -/
theorem B_high {t : ℝ} (h : 1 / 2 < t) (h' : t ^ 2 < 1 / 2) :
    B t = 2 / Real.pi * Real.arcsin (1 - 2 * u t ^ 2 / (1 - t ^ 2)) := by
  obtain ⟨u0, u1, u2, iff'⟩ := u_facts h h'
  have t0 : 0 ≤ t := by linarith
  have r : 0 < 1 - t ^ 2 := by linarith
  -- one of the two other coordinates
  have one' : ∀ s q : ℝ, 0 ≤ s → s ^ 2 + q ^ 2 = 1 - t ^ 2 → q ^ 2 ≤ 1 / 2 →
      (1 ≤ 2 * s + √((1 - 2 * t ^ 2) * (1 - 2 * q ^ 2)) ↔ u t ≤ s) := by
    intro s q s0 e hq
    by_cases hs : 1 / 2 ≤ s
    · have := Real.sqrt_nonneg ((1 - 2 * t ^ 2) * (1 - 2 * q ^ 2))
      exact ⟨fun _ => u1.trans hs, fun _ => by linarith⟩
    push Not at hs
    rw [← iff' s hs.le]
    have k : 1 ≤ 2 * s + √((1 - 2 * t ^ 2) * (1 - 2 * q ^ 2)) ↔ 1 - 2 * s ≤ √((1 - 2 * t ^ 2) * (1 - 2 * q ^ 2)) := by
      constructor <;> intro <;> linarith
    rw [k, Real.le_sqrt' (by linarith), show q ^ 2 = 1 - t ^ 2 - s ^ 2 by linarith]
    constructor <;> intro <;> nlinarith
  have w0 : ∀ θ, One (cy t θ) 0 := fun θ => one_of_half (cy_nonneg t0 θ 0) (by show 1 / 4 < t ^ 2; nlinarith)
  have key : ∀ θ, Gp (cy t θ) → ((∀ i, OneW (cy t θ) i) ↔ |Real.cos (2 * θ)| ≤ 1 - 2 * u t ^ 2 / (1 - t ^ 2)) := by
    intro θ g
    have s := cy_sum (t := t) (by linarith) θ
    have z : cy t θ 0 = t := rfl
    rw [z] at s
    obtain ⟨c1, c2⟩ := cy_sq (t := t) (by linarith) θ
    have n1 := cy_nonneg t0 θ 1; have n2 := cy_nonneg t0 θ 2
    rw [fin3, oneW_iff _ (i := 1) (j := 0) (k := 2) (by unfold D3; decide), oneW_iff _ (i := 2) (j := 0) (k := 1) (by unfold D3; decide), z,
      one' _ _ n1 (by linarith) (g 2).le, one' _ _ n2 (by linarith) (g 1).le,
      ← pow_le_pow_iff_left₀ u0 n1 two_ne_zero, ← pow_le_pow_iff_left₀ u0 n2 two_ne_zero, c1, c2, abs_le]
    have d : 2 * u t ^ 2 / (1 - t ^ 2) * (1 - t ^ 2) = 2 * u t ^ 2 := by field_simp
    set κ := 2 * u t ^ 2 / (1 - t ^ 2)
    constructor
    · rintro ⟨-, a, b⟩
      constructor <;> by_contra n <;> push Not at n <;> nlinarith
    · rintro ⟨a, b⟩
      refine ⟨(w0 θ).weak, ?_, ?_⟩ <;> nlinarith
  have d : 2 * u t ^ 2 / (1 - t ^ 2) * (1 - t ^ 2) = 2 * u t ^ 2 := by field_simp
  refine circ_band ?_ ?_ (fun θ q => ?_) fun θ q => (key θ q.1).1 q.2
  · rw [sub_nonneg, div_le_one r]; nlinarith
  · have : 0 ≤ 2 * u t ^ 2 / (1 - t ^ 2) := by positivity
    linarith
  · have g : Gp (cy t θ) := (gp_iff h' θ).2 (by nlinarith)
    exact ⟨g, (key θ g).2 q.le⟩

end FrameCover
