import RingsOfTransfers.Touch

/-! # The pentagon bound -/

set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers

/-- Exactly one number `ρ` in (0,1) satisfies `3ρ + ρ² - ρ³ = 1`; see also `more_than_25`. -/
theorem rho_unique : ∃! ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1 := by
  have c : ContinuousOn (fun ρ : ℝ => 3 * ρ + ρ ^ 2 - ρ ^ 3) (Set.Icc 0 1) := by fun_prop
  obtain ⟨ρ, h1, h2⟩ := intermediate_value_Icc (zero_le_one' ℝ) c (show (1:ℝ) ∈ Set.Icc _ _ by norm_num)
  have h2 : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1 := h2
  have p0 : 0 < ρ := lt_of_le_of_ne h1.1 (by rintro rfl; norm_num at h2)
  have p1 : ρ < 1 := lt_of_le_of_ne h1.2 (by rintro rfl; norm_num at h2)
  refine ⟨ρ, ⟨⟨p0, p1⟩, h2⟩, ?_⟩
  rintro σ ⟨⟨s0, s1⟩, s2⟩
  have : (σ - ρ) * (3 + (σ + ρ) - (σ ^ 2 + σ * ρ + ρ ^ 2)) = 0 := by linear_combination s2 - h2
  rcases mul_eq_zero.1 this with k | k
  · linarith
  · nlinarith [mul_pos s0 p0]

/-- The estimate for the smaller one `u` and the larger one `v` of two opposite cosines. -/
lemma pentagon_key {t0 u v a ρ : ℝ} (h0 : 0 < t0) (r0 : 0 < ρ) (r1 : ρ < 1) (r : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1) (u0 : 0 < u) (uv : u ≤ v) (v1 : v < 1)
    (av : 1 ≤ a + v) (ea : a ^ 2 * (u ^ 2 + v ^ 2 - u ^ 2 * v ^ 2) = (1 - v ^ 2) * u ^ 2)
    (et : t0 ^ 2 = (1 - v ^ 2) * (1 - u ^ 2)) : t0 ≤ 1 - ρ ^ 2 := by
  have v0 : 0 < v := by linarith
  have c1 : 0 < 1 - v := by linarith
  have u2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have den : 0 ≤ u ^ 2 + v ^ 2 - u ^ 2 * v ^ 2 := by
    have : 0 ≤ u ^ 2 + v ^ 2 * (1 - u ^ 2) := by positivity
    linarith
  have h1 : (1 - v) ^ 2 * (u ^ 2 + v ^ 2 - u ^ 2 * v ^ 2) ≤ (1 - v ^ 2) * u ^ 2 := by
    rw [← ea]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c1.le (by linarith) 2) den
  have h2 : v * (1 - v) ≤ u ^ 2 * ((1 + v) * (2 - v)) := by
    have e : (1 - v ^ 2) * u ^ 2 - (1 - v) ^ 2 * (u ^ 2 + v ^ 2 - u ^ 2 * v ^ 2) =
      (1 - v) * v * (u ^ 2 * ((1 + v) * (2 - v)) - v * (1 - v)) := by ring
    have := nonneg_of_mul_nonneg_right (e ▸ sub_nonneg.2 h1) (mul_pos c1 v0)
    linarith
  have h3 : 1 ≤ 3 * v + v ^ 2 - v ^ 3 := by
    have k : u ^ 2 * ((1 + v) * (2 - v)) ≤ v ^ 2 * ((1 + v) * (2 - v)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ u0.le uv 2) (mul_nonneg (by linarith) (by linarith))
    have e : v * (3 * v + v ^ 2 - v ^ 3 - 1) = v ^ 2 * ((1 + v) * (2 - v)) - v * (1 - v) := by ring
    have := nonneg_of_mul_nonneg_right (e ▸ (by linarith : 0 ≤ v ^ 2 * ((1 + v) * (2 - v)) - v * (1 - v))) v0
    linarith
  have h4 : ρ ≤ v := by
    by_contra c
    push Not at c
    have k1 : v * v < v := mul_lt_of_lt_one_left v0 v1
    have k2 : ρ * ρ < ρ := mul_lt_of_lt_one_left r0 r1
    have k3 : v * ρ < ρ := mul_lt_of_lt_one_left r0 v1
    have k : 0 < (ρ - v) * (3 + (v + ρ) - (v ^ 2 + v * ρ + ρ ^ 2)) := mul_pos (by linarith) (by rw [sq, sq]; linarith)
    have e : (ρ - v) * (3 + (v + ρ) - (v ^ 2 + v * ρ + ρ ^ 2)) = (3 * ρ + ρ ^ 2 - ρ ^ 3) - (3 * v + v ^ 2 - v ^ 3) := by ring
    rw [e, r] at k; linarith
  have h5 : t0 ^ 2 * (2 - v) ≤ 2 * (1 - v) := by
    have k := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - v ^ 2 by nlinarith)
    have e : (1 + v) * (2 * (1 - v) - t0 ^ 2 * (2 - v)) = (1 - v ^ 2) * (u ^ 2 * ((1 + v) * (2 - v))) - (1 - v ^ 2) * (v * (1 - v)) := by
      rw [et]; ring
    have := nonneg_of_mul_nonneg_right (e ▸ sub_nonneg.2 k) (by linarith : 0 < 1 + v)
    linarith
  have h6 : (1 - ρ ^ 2) ^ 2 * (2 - ρ) = 2 * (1 - ρ) := by linear_combination -(ρ * (1 - ρ)) * r
  have h7 : t0 ^ 2 ≤ (1 - ρ ^ 2) ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 2 - ρ by linarith)
    have a2 : (1 - ρ ^ 2) ^ 2 * ((2 - v) * (2 - ρ)) = 2 * (1 - ρ) * (2 - v) := by rw [← h6]; ring
    have a3 : 2 * (1 - v) * (2 - ρ) ≤ 2 * (1 - ρ) * (2 - v) := by linarith
    refine le_of_mul_le_mul_right (?_ : t0 ^ 2 * ((2 - v) * (2 - ρ)) ≤ (1 - ρ ^ 2) ^ 2 * ((2 - v) * (2 - ρ))) (mul_pos (by linarith) (by linarith))
    rw [a2, ← mul_assoc]; linarith
  exact (sq_le_sq₀ h0.le (by nlinarith)).1 h7

/-- The estimate for five numbers, `t i` the cosine of the turn at `i`. -/
lemma pentagon_real {t0 t1 t2 t3 t4 ρ : ℝ} (h0 : 0 < t0) (h2 : 0 < t2) (h3 : 0 < t3) (l2 : t2 < 1) (l3 : t3 < 1)
    (e0 : t0 ^ 2 = (1 - t3 ^ 2) * (1 - t2 ^ 2)) (e1 : t1 ^ 2 = (1 - t4 ^ 2) * (1 - t3 ^ 2)) (e4 : t4 ^ 2 = (1 - t2 ^ 2) * (1 - t1 ^ 2))
    (s13 : 1 ≤ t1 + t3) (s24 : 1 ≤ t2 + t4) (r0 : 0 < ρ) (r1 : ρ < 1) (r : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1) : t0 ≤ 1 - ρ ^ 2 := by
  rcases le_total t2 t3 with c | c
  · exact pentagon_key h0 r0 r1 r h2 c l3 s13 (by rw [e4] at e1; linear_combination e1) e0
  · exact pentagon_key h0 r0 r1 r h3 c l2 (a := t4) (by linarith) (by rw [e1] at e4; linear_combination e4) (by rw [e0]; ring)

/-- The bound is more than 25 degrees (it is 25.416... degrees). -/
theorem more_than_25 {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (r : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1) :
    0.3111 < ρ ∧ ρ < 0.3112 ∧ 25 * (Real.pi / 180) < Real.arccos (1 - ρ ^ 2) := by
  have m : ∀ σ : ℝ, 0 < σ → σ < 1 → (0 < (3 * ρ + ρ ^ 2 - ρ ^ 3) - (3 * σ + σ ^ 2 - σ ^ 3) ↔ σ < ρ) := by
    intro σ s0 s1
    have k1 : σ * σ < σ := mul_lt_of_lt_one_left s0 s1
    have k2 : ρ * ρ < ρ := mul_lt_of_lt_one_left r0 r1
    have k3 : σ * ρ < ρ := mul_lt_of_lt_one_left r0 s1
    have e : (3 * ρ + ρ ^ 2 - ρ ^ 3) - (3 * σ + σ ^ 2 - σ ^ 3) = (3 + (σ + ρ) - (σ ^ 2 + σ * ρ + ρ ^ 2)) * (ρ - σ) := by ring
    rw [e, mul_pos_iff_of_pos_left (by rw [sq, sq]; linarith), sub_pos]
  have a := (m 0.3111 (by norm_num) (by norm_num)).1 (by rw [r]; norm_num)
  have b : ρ < 0.3112 := by
    by_contra c
    rcases (not_lt.1 c).eq_or_lt with c | c
    · rw [← c] at r; norm_num at r
    · have := (m 0.3112 (by norm_num) (by norm_num)).2 c
      rw [r] at this; norm_num at this
  refine ⟨a, b, ?_⟩
  have p := Real.pi_lt_d2
  have p0 := Real.pi_pos
  set θ := 25 * (Real.pi / 180) with hθ
  have t1 : θ / 2 < 0.2188 := by rw [hθ]; linarith
  have t0 : 0 < θ / 2 := by positivity
  have cb := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
  have cq : 0.976 ≤ Real.cos (θ / 2) := by nlinarith
  have cd : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  have : 1 - ρ ^ 2 < Real.cos θ := by rw [cd]; nlinarith
  rw [← Real.arccos_cos (x := θ) (by positivity) (by rw [hθ]; linarith)]
  exact Real.arccos_lt_arccos (by nlinarith) this (Real.cos_le_one _)

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S : ZMod 5 → Set V} {F : ZMod 5 → Finset V} {r w : ZMod 5 → V} {e : ZMod 5 → E}

/-- **Every turn of a pentagon of touches is at least `arccos (1 - ρ²)`.** -/
theorem pentagon (hU : RaySystem x T) (W : IslandWalk x T 5 S F) (R : IsRingOf (orthGraph x) T 5 S F r w) (P : PositiveRing x 5 r e)
    (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ)
    (ht : ∀ k, Touch (openCaps x (S k)) (openCaps x (S (k + 1)))) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (hr : 3 * ρ + ρ ^ 2 - ρ ^ 3 = 1)
    (i : ZMod 5) : Real.arccos (1 - ρ ^ 2) ≤ turnAt e i := by
  refine Real.arccos_le_arccos ?_
  have c := fun j => turn_cos hU W R P j
  have five : (5 : ZMod 5) = 0 := by decide
  -- `t j = e (j-1) · e (j+1)`
  have sq : ∀ j, ⟪e (j - 1), e (j + 1)⟫_ℝ ^ 2 = (1 - ⟪e (j + 2 - 1), e (j + 2 + 1)⟫_ℝ ^ 2) * (1 - ⟪e (j + 3 - 1), e (j + 3 + 1)⟫_ℝ ^ 2) := by
    intro j
    have := three_apart hU W R P (j + 1)
    rw [show j + 1 + 3 = j - 1 by linear_combination five, real_inner_comm] at this
    rw [this, show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 1 + 2 by ring, show j + 3 - 1 = j + 1 + 1 by ring,
      show j + 3 + 1 = j - 1 by linear_combination five]
  have su : ∀ j, 1 ≤ ⟪e (j - 1), e (j + 1)⟫_ℝ + ⟪e (j + 2 - 1), e (j + 2 + 1)⟫_ℝ := by
    intro j
    have a2 := (all_touch hU W R P hfix ht (j + 3)).1
    rw [show j + 3 + 3 = j + 1 by linear_combination five, show j + 3 + 1 = j - 1 by linear_combination five, inner_add_right,
      real_inner_comm (e (j - 1)) (e (j + 1))] at a2
    rw [show j + 2 - 1 = j + 1 by ring, show j + 2 + 1 = j + 3 by ring]
    linarith
  have q0 := sq i
  have q1 := sq (i + 1)
  have q4 := sq (i + 4)
  have u1 := su (i + 1)
  have u2 := su (i + 2)
  rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 3 = i + 4 by ring] at q1
  rw [show i + 4 + 2 = i + 1 by linear_combination five, show i + 4 + 3 = i + 2 by linear_combination five] at q4
  rw [show i + 1 + 2 = i + 3 by ring] at u1
  rw [show i + 2 + 2 = i + 4 by ring] at u2
  exact pentagon_real (c i).1 (c (i + 2)).1 (c (i + 3)).1 (c (i + 2)).2 (c (i + 3)).2
    (by rw [q0]; ring) (by rw [q1]; ring) (by rw [q4]; ring) u1 u2 r0 r1 hr

end RingsOfTransfers
