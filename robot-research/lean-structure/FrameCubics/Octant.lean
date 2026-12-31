import FrameCubics.Basic

/-! # The octant rule (067g, section 2; the zonal case is included) -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {C : E → E → E → ℝ}

/-- Up to a common sign: first coordinate positive, the two others nonnegative. -/
def Oct (a b c : ℝ) : Prop := a ≠ 0 ∧ 0 ≤ a * b ∧ 0 ≤ a * c ∧ 0 ≤ b * c

theorem oct_scale {a b c r : ℝ} (hr : r ≠ 0) : Oct (r * a) (r * b) (r * c) ↔ Oct a b c := by
  have h2 : 0 < r * r := mul_self_pos.2 hr
  have e : ∀ s t : ℝ, r * s * (r * t) = r * r * (s * t) := fun s t => by ring
  simp only [Oct, e, mul_ne_zero_iff, mul_nonneg_iff_of_pos_left h2, hr, ne_eq, not_false_eq_true, true_and]

theorem oct_neg {a b c : ℝ} : Oct (-a) (-b) (-c) ↔ Oct a b c := by simp [Oct]

theorem oct_pos {a b c a' b' c' : ℝ} (h : Oct a b c) (h' : Oct a' b' c') :
    a * a' + b * b' + c * c' ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  have p : 0 < a * a' * (a * a') := mul_self_pos.2 (mul_ne_zero h1 k1)
  have q : 0 ≤ a * a' * (b * b') := by have := mul_nonneg h2 k2; nlinarith
  have r : 0 ≤ a * a' * (c * c') := by have := mul_nonneg h3 k3; nlinarith
  intro e
  have : a * a' * (a * a' + b * b' + c * c') = 0 := by rw [e, mul_zero]
  nlinarith

/-- The unselected rays: first coordinate 0, or one of three sign patterns. -/
def Pat (k : Fin 3) (a b c : ℝ) : Prop :=
  0 < a ∧ (match k with
    | 0 => b < 0 ∧ 0 ≤ c
    | 1 => 0 ≤ b ∧ c < 0
    | 2 => b < 0 ∧ c < 0)

theorem pat_of {a b c : ℝ} (ha : 0 < a) (h : ¬Oct a b c) : ∃ k, Pat k a b c := by
  rcases lt_or_ge b 0 with hb | hb <;> rcases lt_or_ge c 0 with hc | hc
  · exact ⟨2, ha, hb, hc⟩
  · exact ⟨0, ha, hb, hc⟩
  · exact ⟨1, ha, hb, hc⟩
  · exact absurd ⟨ha.ne', by positivity, by positivity, by positivity⟩ h

theorem pat_ne {k : Fin 3} {a b c a' b' c' : ℝ} (h : Pat k a b c) (h' : Pat k a' b' c') :
    a * a' + b * b' + c * c' ≠ 0 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨k1, k2⟩ := h'
  have := mul_pos h1 k1
  fin_cases k <;> simp only at h2 k2
  · nlinarith [mul_pos_of_neg_of_neg h2.1 k2.1, mul_nonneg h2.2 k2.2]
  · nlinarith [mul_nonneg h2.1 k2.1, mul_pos_of_neg_of_neg h2.2 k2.2]
  · nlinarith [mul_pos_of_neg_of_neg h2.1 k2.1, mul_pos_of_neg_of_neg h2.2 k2.2]

/-- Three different patterns: all products in the equation have the same sign. -/
theorem three_pat {c0 c1 c2 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h12 : 0 < c1 + c2)
    {x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ} (hx : Pat 0 x0 x1 x2) (hy : Pat 1 y0 y1 y2) (hz : Pat 2 z0 z1 z2)
    (xz : x0 * z0 + x1 * z1 + x2 * z2 = 0) (yz : y0 * z0 + y1 * z1 + y2 * z2 = 0)
    (e : c0 * (x0 * y0 * z0) + c1 * (x1 * y1 * z1) + c2 * (x2 * y2 * z2) = 0) : False := by
  obtain ⟨a, a1, a2⟩ := hx
  obtain ⟨b, b1, b2⟩ := hy
  obtain ⟨d, d1, d2⟩ := hz
  have x2p : 0 < x2 := by
    by_contra hn
    have : x2 = 0 := le_antisymm (not_lt.1 hn) a2
    rw [this] at xz
    nlinarith [mul_pos a d, mul_pos_of_neg_of_neg a1 d1]
  have y1p : 0 < y1 := by
    by_contra hn
    have : y1 = 0 := le_antisymm (not_lt.1 hn) b1
    rw [this] at yz
    nlinarith [mul_pos b d, mul_pos_of_neg_of_neg b2 d2]
  have p0 : 0 < x0 * y0 * z0 := by positivity
  have p1 : 0 < x1 * y1 * z1 := by nlinarith [mul_pos y1p (mul_pos_of_neg_of_neg a1 d1)]
  have p2 : 0 < x2 * y2 * z2 := by nlinarith [mul_pos x2p (mul_pos_of_neg_of_neg b2 d2)]
  have q0 := mul_nonneg h0 p0.le
  have q1 := mul_nonneg h1 p1.le
  have q2 := mul_nonneg h2 p2.le
  rcases h1.eq_or_lt with h | h
  · have := mul_pos (show 0 < c2 by linarith) p2; linarith
  · have := mul_pos h p1; linarith

/-- One of the rays lies in the coordinate plane orthogonal to the first axis. -/
theorem one_zero {c0 c1 c2 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h12 : 0 < c1 + c2)
    {p q y0 y1 y2 z0 z1 z2 : ℝ} (hx : p ≠ 0 ∨ q ≠ 0) (hy : y0 ≠ 0) (hz : z0 ≠ 0)
    (xy : p * y1 + q * y2 = 0) (xz : p * z1 + q * z2 = 0) (yz : y0 * z0 + y1 * z1 + y2 * z2 = 0)
    (e : c0 * (0 * y0 * z0) + c1 * (p * y1 * z1) + c2 * (q * y2 * z2) = 0) :
    Oct y0 y1 y2 ∨ Oct z0 z1 z2 := by
  have n : 0 < p ^ 2 + q ^ 2 := by rcases hx with h | h <;> positivity
  obtain ⟨s, hs⟩ : ∃ s, s = (p * y2 - q * y1) / (p ^ 2 + q ^ 2) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (p * z2 - q * z1) / (p ^ 2 + q ^ 2) := ⟨_, rfl⟩
  have ey1 : y1 = -(s * q) := by rw [hs]; field_simp; linear_combination p * xy
  have ey2 : y2 = s * p := by rw [hs]; field_simp; linear_combination q * xy
  have ez1 : z1 = -(t * q) := by rw [ht]; field_simp; linear_combination p * xz
  have ez2 : z2 = t * p := by rw [ht]; field_simp; linear_combination q * xz
  subst ey1 ey2 ez1 ez2
  have st : s * t ≠ 0 := by
    intro h
    exact mul_ne_zero hy hz (by linear_combination yz - (p ^ 2 + q ^ 2) * h)
  have e' : (p * q) * (c1 * q + c2 * p) = 0 := by
    have : (s * t) * ((p * q) * (c1 * q + c2 * p)) = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left st
  have pq : p * q ≤ 0 := by
    rcases mul_eq_zero.1 e' with h | h
    · exact h.le
    · by_contra hn
      have hn := not_le.1 hn
      have hq : q ≠ 0 := by rintro rfl; simp at hn
      have hp : p ≠ 0 := by rintro rfl; simp at hn
      have k : c1 * q ^ 2 + c2 * (p * q) = 0 := by linear_combination q * h
      have k1 := mul_nonneg h1 (sq_nonneg q)
      have k2 := mul_nonneg h2 hn.le
      have k3 : c1 = 0 := (mul_eq_zero.1 (show c1 * q ^ 2 = 0 by linarith)).resolve_right (pow_ne_zero 2 hq)
      have k4 : c2 = 0 := (mul_eq_zero.1 (show c2 * (p * q) = 0 by linarith)).resolve_right hn.ne'
      linarith
  -- the two rays have opposite signs relative to `(-q, p)`
  have sgn : (y0 * s) * (z0 * t) < 0 := by
    have : (y0 * s) * (z0 * t) = -((p ^ 2 + q ^ 2) * (s * t) ^ 2) := by linear_combination (s * t) * yz
    rw [this]
    have := pow_pos (abs_pos.2 st) 2
    rw [sq_abs] at this
    exact neg_neg_of_pos (mul_pos n this)
  have main : ∀ w r : ℝ, w ≠ 0 → 0 ≤ (w * r) * p → 0 ≤ -((w * r) * q) → Oct w (-(r * q)) (r * p) := by
    intro w r hw h1 h2
    refine ⟨hw, by linarith, by linarith, ?_⟩
    nlinarith [mul_nonneg (sq_nonneg r) (neg_nonneg.2 pq)]
  have dich : (0 ≤ p ∧ q ≤ 0) ∨ (p ≤ 0 ∧ 0 ≤ q) := by
    rcases le_total 0 p with h | h <;> rcases le_total 0 q with h' | h'
    · rcases h.eq_or_lt with k | k
      · exact Or.inr ⟨k.ge, h'⟩
      · exact Or.inl ⟨h, by by_contra hn; exact absurd (mul_pos k (not_le.1 hn)) (not_lt.2 pq)⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · rcases h.eq_or_lt with k | k
      · exact Or.inl ⟨k.ge, h'⟩
      · exact Or.inr ⟨h, by by_contra hn; exact absurd (mul_pos_of_neg_of_neg k (not_le.1 hn)) (not_lt.2 pq)⟩
  have two : (0 < y0 * s ∧ z0 * t < 0) ∨ (y0 * s < 0 ∧ 0 < z0 * t) := mul_neg_iff.1 sgn
  rcases dich with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> rcases two with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl (main _ _ hy (by nlinarith) (by nlinarith))
  · exact Or.inr (main _ _ hz (by nlinarith) (by nlinarith))
  · exact Or.inr (main _ _ hz (by nlinarith) (by nlinarith))
  · exact Or.inl (main _ _ hy (by nlinarith) (by nlinarith))

/-- Two rays in that plane: the third is the first axis. -/
theorem two_zero {p q r s z0 z1 z2 : ℝ} (hx : p ≠ 0 ∨ q ≠ 0) (hy : r ≠ 0 ∨ s ≠ 0)
    (hz : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0) (xy : p * r + q * s = 0) (xz : p * z1 + q * z2 = 0)
    (yz : r * z1 + s * z2 = 0) : Oct z0 z1 z2 := by
  have n : 0 < p ^ 2 + q ^ 2 := by rcases hx with h | h <;> positivity
  have m : 0 < r ^ 2 + s ^ 2 := by rcases hy with h | h <;> positivity
  have d : p * s - q * r ≠ 0 := by
    intro h
    have : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) = 0 := by linear_combination (p * r + q * s) * xy + (p * s - q * r) * h
    exact (mul_pos n m).ne' this
  have e1 : z1 = 0 := (mul_eq_zero.1 (show (p * s - q * r) * z1 = 0 by linear_combination s * xz - q * yz)).resolve_left d
  have e2 : z2 = 0 := (mul_eq_zero.1 (show (p * s - q * r) * z2 = 0 by linear_combination p * yz - r * xz)).resolve_left d
  subst e1 e2
  simpa [Oct] using hz

/-- **The octant rule in coordinates.** -/
theorem octant {c0 c1 c2 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h12 : 0 < c1 + c2)
    {x0 x1 x2 y0 y1 y2 z0 z1 z2 : ℝ} (hx : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) (hy : y0 ≠ 0 ∨ y1 ≠ 0 ∨ y2 ≠ 0)
    (hz : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0) (xy : x0 * y0 + x1 * y1 + x2 * y2 = 0)
    (xz : x0 * z0 + x1 * z1 + x2 * z2 = 0) (yz : y0 * z0 + y1 * z1 + y2 * z2 = 0)
    (e : c0 * (x0 * y0 * z0) + c1 * (x1 * y1 * z1) + c2 * (x2 * y2 * z2) = 0) :
    Oct x0 x1 x2 ∨ Oct y0 y1 y2 ∨ Oct z0 z1 z2 := by
  by_cases ax : x0 = 0
  · subst ax
    have hx := hx.resolve_left (by simp)
    by_cases ay : y0 = 0
    · subst ay
      exact Or.inr (Or.inr (two_zero hx (hy.resolve_left (by simp)) hz (by linarith) (by linarith) (by linarith)))
    · by_cases az : z0 = 0
      · subst az
        exact Or.inr (Or.inl (two_zero hx (hz.resolve_left (by simp)) hy (by linarith) (by linarith) (by linarith)))
      · exact Or.inr (one_zero h1 h2 h12 hx ay az (by linarith) (by linarith) yz e)
  by_cases ay : y0 = 0
  · subst ay
    have hy := hy.resolve_left (by simp)
    by_cases az : z0 = 0
    · subst az
      exact Or.inl (two_zero hy (hz.resolve_left (by simp)) hx (by linarith) (by linarith) (by linarith))
    · rcases one_zero (c0 := c0) h1 h2 h12 hy ax az (by linarith) (by linarith) xz (by linarith) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  by_cases az : z0 = 0
  · subst az
    have hz := hz.resolve_left (by simp)
    rcases one_zero (c0 := c0) h1 h2 h12 hz ax ay (by linarith) (by linarith) xy (by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  by_contra hn
  push Not at hn
  obtain ⟨nx, ny, nz⟩ := hn
  -- signs with positive first coordinate
  have norm : ∀ {a b c : ℝ}, a ≠ 0 → ¬Oct a b c → ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ ∃ k, Pat k (r * a) (r * b) (r * c) := by
    intro a b c ha hn
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-1, Or.inr rfl, pat_of (by linarith) (by rwa [oct_scale (by norm_num)])⟩
    · exact ⟨1, Or.inl rfl, pat_of (by linarith) (by rwa [oct_scale (by norm_num)])⟩
  obtain ⟨r, -, i, hi⟩ := norm ax nx
  obtain ⟨s, -, j, hj⟩ := norm ay ny
  obtain ⟨t, -, k, hk⟩ := norm az nz
  have xy' : r * x0 * (s * y0) + r * x1 * (s * y1) + r * x2 * (s * y2) = 0 := by linear_combination r * s * xy
  have xz' : r * x0 * (t * z0) + r * x1 * (t * z1) + r * x2 * (t * z2) = 0 := by linear_combination r * t * xz
  have yz' : s * y0 * (t * z0) + s * y1 * (t * z1) + s * y2 * (t * z2) = 0 := by linear_combination s * t * yz
  have ij : i ≠ j := by rintro rfl; exact pat_ne hi hj xy'
  have ik : i ≠ k := by rintro rfl; exact pat_ne hi hk xz'
  have jk : j ≠ k := by rintro rfl; exact pat_ne hj hk yz'
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | skip
  all_goals fin_cases k <;> first | exact absurd rfl ik | exact absurd rfl jk | skip
  · exact three_pat h0 h1 h2 h12 hi hj hk xz' yz' (by linear_combination r * s * t * e)
  · exact three_pat h0 h1 h2 h12 hi hk hj xy' (by linear_combination yz') (by linear_combination r * s * t * e)
  · exact three_pat h0 h1 h2 h12 hj hi hk yz' xz' (by linear_combination r * s * t * e)
  · exact three_pat h0 h1 h2 h12 hk hi hj (by linear_combination yz') xy' (by linear_combination r * s * t * e)
  · exact three_pat h0 h1 h2 h12 hj hk hi (by linear_combination xy') (by linear_combination xz') (by linear_combination r * s * t * e)
  · exact three_pat h0 h1 h2 h12 hk hj hi (by linear_combination xz') (by linear_combination xy') (by linear_combination r * s * t * e)

/-! ### The selection in space -/

/-- The rays with a representative of positive first and nonnegative other coordinates. -/
def octSet (u : OrthonormalBasis (Fin 3) ℝ E) : Set E := {x | Oct ⟪u 0, x⟫_ℝ ⟪u 1, x⟫_ℝ ⟪u 2, x⟫_ℝ}

theorem coord_ne (u : OrthonormalBasis (Fin 3) ℝ E) {x : E} (hx : x ≠ 0) :
    ⟪u 0, x⟫_ℝ ≠ 0 ∨ ⟪u 1, x⟫_ℝ ≠ 0 ∨ ⟪u 2, x⟫_ℝ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hx
  rw [exp3 u x, hn.1, hn.2.1, hn.2.2]
  simp

theorem octSet_coherent (u : OrthonormalBasis (Fin 3) ℝ E) : Coherent (octSet u) := by
  refine ⟨{x | 0 < ⟪u 0, x⟫_ℝ ∧ 0 ≤ ⟪u 1, x⟫_ℝ ∧ 0 ≤ ⟪u 2, x⟫_ℝ}, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [ip3 u]
    have := mul_pos hx.1 hy.1
    have := mul_nonneg hx.2.1 hy.2.1
    have := mul_nonneg hx.2.2 hy.2.2
    linarith
  · obtain ⟨h1, h2, h3, -⟩ := hx
    refine ⟨⟪u 0, x⟫_ℝ, h1, ?_⟩
    simp only [Set.mem_ofPred_eq, inner_smul_right]
    exact ⟨mul_self_pos.2 h1, h2, h3⟩

theorem octSet_selection (u : OrthonormalBasis (Fin 3) ℝ E) {c0 c1 c2 : ℝ} (h0 : 0 ≤ c0) (h1 : 0 ≤ c1)
    (h2 : 0 ≤ c2) (h12 : 0 < c1 + c2)
    (hC : ∀ x y z, IsFrame x y z → C x y z = 0 → c0 * (⟪u 0, x⟫_ℝ * ⟪u 0, y⟫_ℝ * ⟪u 0, z⟫_ℝ)
      + c1 * (⟪u 1, x⟫_ℝ * ⟪u 1, y⟫_ℝ * ⟪u 1, z⟫_ℝ) + c2 * (⟪u 2, x⟫_ℝ * ⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ) = 0) :
    IsSelection C (octSet u) where
  ray r x hr := by simp only [octSet, Set.mem_ofPred_eq, inner_smul_right]; exact oct_scale hr
  indep x hx y hy := by rw [ip3 u]; exact oct_pos hx hy
  hits x y z f e := by
    have xy := f.ab
    have xz := f.ac
    have yz := f.bc
    rw [ip3 u] at xy xz yz
    exact octant h0 h1 h2 h12 (coord_ne u f.ne_a) (coord_ne u f.ne_b) (coord_ne u f.ne_c) xy xz yz (hC x y z f e)

/-- Signs of the axes can be chosen freely. -/
theorem exists_signed (u : OrthonormalBasis (Fin 3) ℝ E) {r : Fin 3 → ℝ} (hr : ∀ i, r i = 1 ∨ r i = -1) :
    ∃ w : OrthonormalBasis (Fin 3) ℝ E, ∀ i, w i = r i • u i := by
  have n : ∀ i, r i ≠ 0 := fun i => by rcases hr i with h | h <;> rw [h] <;> norm_num
  have m : ∀ i, ‖r i • u i‖ = 1 := fun i => by
    rcases hr i with h | h <;> simp [h]
  have f := onb_frame u
  have g : IsFrame (r 0 • u 0) (r 1 • u 1) (r 2 • u 2) :=
    ⟨smul_ne_zero (n 0) f.ne_a, smul_ne_zero (n 1) f.ne_b, smul_ne_zero (n 2) f.ne_c,
      by rw [inner_smul_left, inner_smul_right, f.ab]; simp,
      by rw [inner_smul_left, inner_smul_right, f.ac]; simp,
      by rw [inner_smul_left, inner_smul_right, f.bc]; simp⟩
  obtain ⟨w, h0, h1, h2⟩ := g.onb
  rw [m, one_smul] at h0 h1 h2
  exact ⟨w, fun i => by fin_cases i; exacts [h0.symm, h1.symm, h2.symm]⟩

/-- A harmonic cubic with a special triangle on whose axes it vanishes is 0. -/
theorem zero_of_axes (hC : IsCubic C) (hh : IsHarmonic C) (u : OrthonormalBasis (Fin 3) ℝ E)
    (s0 : Special C (u 0)) (s1 : Special C (u 1)) (s2 : Special C (u 2)) (h : ∀ i, C (u i) (u i) (u i) = 0) :
    ∀ x y z, C x y z = 0 := by
  obtain ⟨r0, r1, r2⟩ := rot_apply u
  obtain ⟨a1, a2⟩ := (special_iff hC u).1 s0
  have b := (special_iff hC (rot u)).1 (by rwa [r0])
  rw [r0, r1, r2] at b
  have t0 := hh.trace hC u (u 0)
  have t1 := hh.trace hC u (u 1)
  have t2 := hh.trace hC u (u 2)
  have k : ∀ i j, C (u j) (u j) (u i) = C (u i) (u j) (u j) := fun i j => by rw [hC.swap', hC.swap]
  have p1 : ∀ i j, C (u j) (u i) (u j) = C (u i) (u j) (u j) := fun i j => hC.swap _ _ _
  obtain ⟨q0, q1, q2⟩ := rot_apply (rot u)
  have c := (special_iff hC (rot (rot u))).1 (by rwa [q0, r1])
  rw [q0, q1, q2, r1, r2, r0] at c
  rw [k 0 1, k 0 2, h 0] at t0
  rw [k 1 0, k 1 2, h 1] at t1
  rw [k 2 0, k 2 1, h 2] at t2
  have e1 : C (u 0) (u 1) (u 1) = 0 := by linarith
  have e2 : C (u 0) (u 2) (u 2) = 0 := by linarith
  have e3 : C (u 1) (u 0) (u 0) = 0 := by linarith [b.2]
  have e4 : C (u 1) (u 2) (u 2) = 0 := by linarith [b.2]
  have e5 : C (u 2) (u 0) (u 0) = 0 := by linarith [c.2]
  have e6 : C (u 2) (u 1) (u 1) = 0 := by linarith [c.2]
  intro x y z
  rw [exp3 u x, exp3 u y, exp3 u z]
  simp only [hC.add, hC.add2, hC.add3, hC.smul, hC.smul2, hC.smul3]
  rw [k 0 1, k 0 2, k 1 0, k 1 2, k 2 0, k 2 1, p1 0 1, p1 0 2, p1 1 0, p1 1 2, p1 2 0, p1 2 1,
    hC.swap' (u 0) (u 2) (u 1), hC.swap (u 1) (u 0) (u 2), hC.swap' (u 1) (u 2) (u 0),
    hC.swap (u 1) (u 0) (u 2), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
    hC.swap' (u 2) (u 1) (u 0), hC.swap (u 2) (u 0) (u 1), hC.swap' (u 0) (u 2) (u 1),
    a1, e1, e2, e3, e4, e5, e6, h 0, h 1, h 2]
  ring

/-- **067g, section 2, cases 1 and 2.**  A nonzero harmonic cubic with three pairwise perpendicular
special rays: one coherent selection hits all its zero frames. -/
theorem triangle_selection (hC : IsCubic C) (hh : IsHarmonic C) (h0 : ∃ a b c, C a b c ≠ 0)
    {a b c : E} (f : IsFrame a b c) (sa : Special C a) (sb : Special C b) (sc : Special C c) :
    ∃ S, IsSelection C S ∧ Coherent S := by
  obtain ⟨v, ea, eb, ec⟩ := f.onb
  have va : Special C (v 0) := Special.smul hC (norm_ne_zero_iff.2 f.ne_a) (ea ▸ sa)
  have vb : Special C (v 1) := Special.smul hC (norm_ne_zero_iff.2 f.ne_b) (eb ▸ sb)
  have vc : Special C (v 2) := Special.smul hC (norm_ne_zero_iff.2 f.ne_c) (ec ▸ sc)
  -- number the axes so that the coefficient at `1` is not 0
  obtain ⟨u, u0, u1, u2, hu⟩ : ∃ u : OrthonormalBasis (Fin 3) ℝ E, Special C (u 0) ∧ Special C (u 1) ∧
      Special C (u 2) ∧ C (u 1) (u 1) (u 1) ≠ 0 := by
    obtain ⟨r0, r1, r2⟩ := rot_apply v
    obtain ⟨q0, q1, q2⟩ := rot_apply (rot v)
    by_cases h1 : C (v 1) (v 1) (v 1) = 0
    · by_cases h2 : C (v 2) (v 2) (v 2) = 0
      · by_cases h3 : C (v 0) (v 0) (v 0) = 0
        · obtain ⟨x, y, z, h⟩ := h0
          exact absurd (zero_of_axes hC hh v va vb vc (fun i => by fin_cases i; exacts [h3, h1, h2]) x y z) h
        · exact ⟨rot (rot v), by rwa [q0, r1], by rwa [q1, r2], by rwa [q2, r0], by rwa [q1, r2]⟩
      · exact ⟨rot v, by rwa [r0], by rwa [r1], by rwa [r2], by rwa [r1]⟩
    · exact ⟨v, va, vb, vc, h1⟩
  -- signs
  have sg : ∀ i, ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ r * C (u i) (u i) (u i) = |C (u i) (u i) (u i)| := by
    intro i
    rcases le_total 0 (C (u i) (u i) (u i)) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩
  choose r hr hr' using sg
  obtain ⟨w, hw⟩ := exists_signed u hr
  have rr : ∀ i, r i * r i = 1 := fun i => by rcases hr i with h | h <;> rw [h] <;> norm_num
  refine ⟨octSet w, octSet_selection w (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (add_pos_of_pos_of_nonneg (abs_pos.2 hu) (abs_nonneg (C (u 2) (u 2) (u 2)))) (c0 := |C (u 0) (u 0) (u 0)|)
    fun x y z g e => ?_, octSet_coherent w⟩
  rw [diagonal hC hh u u0 u1 u2 g.ab g.ac g.bc] at e
  simp only [hw, inner_smul_left, ← hr', RCLike.conj_to_real]
  have k : ∀ i, r i * C (u i) (u i) (u i) * (r i * ⟪u i, x⟫_ℝ * (r i * ⟪u i, y⟫_ℝ) * (r i * ⟪u i, z⟫_ℝ))
      = C (u i) (u i) (u i) * (⟪u i, x⟫_ℝ * ⟪u i, y⟫_ℝ * ⟪u i, z⟫_ℝ) := fun i => by
    linear_combination (r i * r i + 1) * (C (u i) (u i) (u i) * (⟪u i, x⟫_ℝ * ⟪u i, y⟫_ℝ * ⟪u i, z⟫_ℝ)) * rr i
  rw [k 0, k 1, k 2]
  linarith

end FrameCubics
