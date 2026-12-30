import Interval.Cos

/-!
# Two and three forced 1s: the inequalities (`A/five28/TA/PROOF.md`, sections 1 to 3)

`Fit x y z`: `x² + y² + z² + 2xyz ≤ 1`, for the three inner products of three unit vectors.  It is the
condition that a base fits on the three rays, symmetric in the three.
-/

open scoped InnerProductSpace

namespace Interval

open TriangleRules

def Fit (x y z : ℝ) : Prop := x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z ≤ 1

/-- `c` is forced by `p` and `p'`: it is a unit vector and `(c·p)(c·p') = p·p'`. -/
def Thales (c p p' : E) : Prop := ‖c‖ = 1 ∧ ⟪c, p⟫_ℝ * ⟪c, p'⟫_ℝ = ⟪p, p'⟫_ℝ

/-- A forced ray satisfies `Thales` (that of round 27, section 4). -/
theorem thales_of_base {a b c p p' : E} (hf : IsFrame a b c) (ha : ⟪a, p⟫_ℝ = 0)
    (hb : ⟪b, p'⟫_ℝ = 0) : Thales c p p' := by
  refine ⟨hf.2.2.1, ?_⟩
  have := hf.inner p p'
  rw [real_inner_comm] at ha hb
  rw [ha, hb] at this
  rw [this, real_inner_comm c p, real_inner_comm c p']; ring

/-- **Lemma A**, the direction needed: if the forced ray is orthogonal to `g`, the three rays fit. -/
theorem fit_of_orth {c p p' g : E} (np : ‖p‖ = 1) (np' : ‖p'‖ = 1) (ng : ‖g‖ = 1)
    (h : Thales c p p') (hg : ⟪c, g⟫_ℝ = 0) : Fit ⟪p, p'⟫_ℝ ⟪p, g⟫_ℝ ⟪p', g⟫_ℝ := by
  obtain ⟨u, hf⟩ := frame_of h.1 ng hg
  have h1 := hf.inner p p'
  have h2 := hf.inner p p
  have h3 := hf.inner p' p'
  rw [inner_self_one np] at h2
  rw [inner_self_one np'] at h3
  have h4 := h.2
  rw [real_inner_comm p c, real_inner_comm p' c] at h4
  unfold Fit
  generalize ⟪p, c⟫_ℝ = a at *; generalize ⟪p', c⟫_ℝ = a' at *
  generalize ⟪p, g⟫_ℝ = b at *; generalize ⟪p', g⟫_ℝ = b' at *
  generalize ⟪p, u⟫_ℝ = d at *; generalize ⟪p', u⟫_ℝ = d' at *
  generalize ⟪p, p'⟫_ℝ = t at *
  have e : d * d' = -(b * b') := by linear_combination -h4 - h1
  have k1 : 1 - b * b = a * a + d * d := by linear_combination h2
  have k2 : 1 - b' * b' = a' * a' + d' * d' := by linear_combination h3
  have k3 : (1 - b * b) * (1 - b' * b') - (t + b * b') ^ 2 = (a * d' + d * a') ^ 2 := by
    rw [k1, k2, ← h4, show b * b' = -(d * d') by linear_combination e]; ring
  nlinarith [sq_nonneg (a * d' + d * a')]

theorem abs_le_one {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫_ℝ ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one]
  simpa [hu, hv] using abs_real_inner_le_norm u v

/-- **Two derived 1s** (Theorem 2 there): a ray and its two parents fit only if `cos² ≤ 1/9`. -/
theorem two {c p p' : E} (h : Thales c p p')
    (hF : Fit ⟪c, p⟫_ℝ ⟪c, p'⟫_ℝ ⟪p, p'⟫_ℝ) : ⟪p, p'⟫_ℝ ^ 2 ≤ 1 / 9 := by
  have h2 := h.2
  unfold Fit at hF
  generalize ⟪c, p⟫_ℝ = a at *; generalize ⟪c, p'⟫_ℝ = b at *; generalize ⟪p, p'⟫_ℝ = t at *
  have e : 2 * a * b * t = 2 * t ^ 2 := by linear_combination 2 * t * h2
  have k : 2 * |t| ≤ a ^ 2 + b ^ 2 := by
    rw [← h2, abs_mul]
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have s := sq_abs t
  have : |t| ≤ 1 / 3 := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith [abs_nonneg t]

/-! ### The tangent plane (Lemma C) -/

/-- The point of the line of `p` in the tangent plane at `g`, as a vector from `g`. -/
noncomputable def pt (g p : E) : E := (⟪p, g⟫_ℝ)⁻¹ • p - g

section
variable {g p p' : E} (ng : ‖g‖ = 1)
include ng

theorem pt_inner (hp : ⟪p, g⟫_ℝ ≠ 0) (hp' : ⟪p', g⟫_ℝ ≠ 0) :
    ⟪pt g p, pt g p'⟫_ℝ = ⟪p, p'⟫_ℝ / (⟪p, g⟫_ℝ * ⟪p', g⟫_ℝ) - 1 := by
  simp only [pt, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_self_one ng, real_inner_comm p' g]
  field_simp
  ring

/-- Lemma C (ii): rays whose points satisfy `|P||P'| - P·P' < 2` do not fit. -/
theorem not_fit (np : ‖p‖ = 1) (np' : ‖p'‖ = 1) (hp : ⟪p, g⟫_ℝ ≠ 0) (hp' : ⟪p', g⟫_ℝ ≠ 0)
    (h : ‖pt g p‖ * ‖pt g p'‖ - ⟪pt g p, pt g p'⟫_ℝ < 2) :
    ¬Fit ⟪p, p'⟫_ℝ ⟪p, g⟫_ℝ ⟪p', g⟫_ℝ := by
  have cs := abs_real_inner_le_norm (pt g p) (pt g p')
  have h1 := pt_inner ng hp hp'
  have h2 := pt_inner ng hp hp
  have h3 := pt_inner ng hp' hp'
  rw [real_inner_self_eq_norm_sq, inner_self_one np] at h2
  rw [real_inner_self_eq_norm_sq, inner_self_one np'] at h3
  unfold Fit
  generalize ⟪pt g p, pt g p'⟫_ℝ = D at *
  generalize ‖pt g p‖ = P at *; generalize ‖pt g p'‖ = P' at *
  generalize ⟪p, g⟫_ℝ = a at *; generalize ⟪p', g⟫_ℝ = b at *; generalize ⟪p, p'⟫_ℝ = t at *
  have e : (t ^ 2 + a ^ 2 + b ^ 2 + 2 * t * a * b - 1) =
      (a * b) ^ 2 * ((D + 2 - P * P') * (D + 2 + P * P')) := by
    have : (D + 2 - P * P') * (D + 2 + P * P') = (D + 2) ^ 2 - P ^ 2 * P' ^ 2 := by ring
    rw [this, h1, h2, h3]
    field_simp
    ring
  have hab : 0 < (a * b) ^ 2 := by positivity
  have k1 : 0 < D + 2 - P * P' := by linarith
  have k2 : 0 < D + 2 + P * P' := by have := (abs_le.1 cs).1; linarith
  have := mul_pos hab (mul_pos k1 k2)
  intro hF
  linarith

end

/-! ### Discs

`C` lies on the sphere with diameter `[0, Q]` if `C·C = C·Q`. -/

theorem disc_norm {C Q : E} (h : ⟪C, C⟫_ℝ = ⟪C, Q⟫_ℝ) : ‖C - (1 / 2 : ℝ) • Q‖ = ‖Q‖ / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, div_pow,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h,
    real_inner_comm C Q]
  ring

/-- Two points on the sphere with diameter `[0, Q]`. -/
theorem disc_two {C C' Q : E} (h : ⟪C, C⟫_ℝ = ⟪C, Q⟫_ℝ) (h' : ⟪C', C'⟫_ℝ = ⟪C', Q⟫_ℝ) :
    ‖C‖ * ‖C'‖ - ⟪C, C'⟫_ℝ ≤ ‖Q‖ ^ 2 / 2 := by
  have d := norm_sub_le (C - (1 / 2 : ℝ) • Q) (C' - (1 / 2 : ℝ) • Q)
  rw [disc_norm h, disc_norm h', sub_sub_sub_cancel_right] at d
  have e := norm_sub_sq_real C C'
  have : ‖C - C'‖ ^ 2 ≤ ‖Q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  nlinarith [sq_nonneg (‖C‖ - ‖C'‖)]

/-- `C` on the sphere with diameter `[0, Q]`, `D` on the one with diameter `[0, C]`. -/
theorem disc_chain {C D Q : E} (h : ⟪C, C⟫_ℝ = ⟪C, Q⟫_ℝ) (h' : ⟪D, D⟫_ℝ = ⟪D, C⟫_ℝ) :
    ‖Q‖ * ‖D‖ - ⟪Q, D⟫_ℝ ≤ ‖Q‖ ^ 2 / 2 := by
  have k := real_inner_le_norm D (C - (1 / 2 : ℝ) • Q)
  rw [disc_norm h, inner_sub_right, real_inner_smul_right, ← h', real_inner_self_eq_norm_sq,
    real_inner_comm Q D] at k
  have cs := (abs_le.1 (abs_real_inner_le_norm Q D))
  have nD := norm_nonneg D; have nQ := norm_nonneg Q
  generalize ⟪Q, D⟫_ℝ = y at *; generalize ‖Q‖ = q at *; generalize ‖D‖ = r at *
  -- 2 r² ≤ q r + y
  rcases nD.eq_or_lt with h0 | hr
  · subst h0
    have : y = 0 := le_antisymm (by simpa using cs.2) (by simpa using cs.1)
    subst this; nlinarith
  · have k1 : 2 * r ^ 2 * (q * r - y) ≤ (q * r + y) * (q * r - y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [cs.2])
    have k2 : 2 * r ^ 2 * (q * r - y) ≤ 2 * r ^ 2 * (q ^ 2 / 2) := by nlinarith [sq_nonneg y]
    exact le_of_mul_le_mul_left k2 (by positivity)

/-- `V ⊥ W`, `C` on the sphere with diameter `[0, V]`. -/
theorem disc_side {C V W : E} (h : ⟪C, C⟫_ℝ = ⟪C, V⟫_ℝ) (vw : ⟪W, V⟫_ℝ = 0) :
    ‖W‖ * ‖C‖ - ⟪W, C⟫_ℝ ≤ 3 / 2 * (‖V‖ * ‖W‖) := by
  have k := (abs_le.1 (abs_real_inner_le_norm W (C - (1 / 2 : ℝ) • V))).1
  rw [disc_norm h, inner_sub_right, real_inner_smul_right, vw] at k
  have l : ‖C‖ ≤ ‖V‖ := by
    have := norm_add_le (C - (1 / 2 : ℝ) • V) ((1 / 2 : ℝ) • V)
    rw [disc_norm h, sub_add_cancel, norm_smul] at this
    simp at this; linarith
  nlinarith [norm_nonneg W, mul_le_mul_of_nonneg_left l (norm_nonneg W)]

/-! ### Three derived 1s (Theorem 3) -/

theorem five_bound {g w : E} (ng : ‖g‖ = 1) (nw : ‖w‖ = 1) (h : 1 / 5 < ⟪g, w⟫_ℝ ^ 2) :
    ‖pt g w‖ ^ 2 < 4 := by
  have h0 : ⟪w, g⟫_ℝ ≠ 0 := by
    intro h0; rw [real_inner_comm, h0] at h; norm_num at h
  rw [← real_inner_self_eq_norm_sq, pt_inner ng h0 h0, inner_self_one nw, ← sq,
    real_inner_comm g w]
  have : 1 / ⟪g, w⟫_ℝ ^ 2 < 5 := by rw [div_lt_iff₀ (by linarith)]; linarith
  linarith

theorem thales_ne {c p p' : E} (h : Thales c p p') (h0 : ⟪p, p'⟫_ℝ ≠ 0) :
    ⟪c, p⟫_ℝ ≠ 0 ∧ ⟪c, p'⟫_ℝ ≠ 0 := by
  rw [← h.2] at h0
  exact ⟨left_ne_zero_of_mul h0, right_ne_zero_of_mul h0⟩

theorem Thales.symm {c p p' : E} (h : Thales c p p') : Thales c p' p :=
  ⟨h.1, by rw [mul_comm, h.2, real_inner_comm]⟩

/-- Lemma C (i): the point of a forced ray, seen from one parent, is on the sphere over the point of
the other parent. -/
theorem thales_disc {c g w : E} (ng : ‖g‖ = 1) (h : Thales c g w) (h0 : ⟪g, w⟫_ℝ ≠ 0) :
    ⟪pt g c, pt g c⟫_ℝ = ⟪pt g c, pt g w⟫_ℝ := by
  obtain ⟨h1, h2⟩ := thales_ne h h0
  have h3 : ⟪w, g⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact h0
  rw [pt_inner ng h1 h1, pt_inner ng h1 h3, inner_self_one h.1, real_inner_comm g w, ← h.2]
  field_simp

theorem ne0 {v w : E} (h5 : 1 / 5 < ⟪v, w⟫_ℝ ^ 2) : ⟪v, w⟫_ℝ ≠ 0 := by
  intro h0; rw [h0] at h5; norm_num at h5

section
variable {v w c d : E} (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (h5 : 1 / 5 < ⟪v, w⟫_ℝ ^ 2)
include nv nw h5

/-- Type I, `c` and `d` both from `v`, `w`; the triple `v, c, d`. -/
theorem type1 (hc : Thales c v w) (hd : Thales d v w) :
    ¬Fit ⟪d, c⟫_ℝ ⟪d, v⟫_ℝ ⟪c, v⟫_ℝ := by
  have h0 := ne0 h5
  apply not_fit nv hd.1 hc.1 (thales_ne hd h0).1 (thales_ne hc h0).1
  have := disc_two (thales_disc nv hd h0) (thales_disc nv hc h0)
  have := five_bound nv nw h5
  linarith

/-- Type II, `c` from `v`, `w` and `d` from `v`, `c`; the triple `v, w, d`. -/
theorem type2 (hc : Thales c v w) (hd : Thales d v c) :
    ¬Fit ⟪w, d⟫_ℝ ⟪w, v⟫_ℝ ⟪d, v⟫_ℝ := by
  have h0 := ne0 h5
  have h1 : ⟪v, c⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact (thales_ne hc h0).1
  apply not_fit nv nw hd.1 (by rw [real_inner_comm]; exact h0) (thales_ne hd h1).1
  have := disc_chain (thales_disc nv hc h0) (thales_disc nv hd h1)
  have := five_bound nv nw h5
  linarith

/-- Type II, the triple `w, c, d`. -/
theorem type2' (hc : Thales c v w) (hd : Thales d v c) :
    ¬Fit ⟪w, d⟫_ℝ ⟪w, c⟫_ℝ ⟪d, c⟫_ℝ := by
  have h0 := ne0 h5
  obtain ⟨cv, cw⟩ := thales_ne hc h0
  have vc : ⟪v, c⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact cv
  have wc : ⟪w, c⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact cw
  apply not_fit hc.1 nw hd.1 wc (thales_ne hd vc).2
  have hWV : ⟪pt c w, pt c v⟫_ℝ = 0 := by
    rw [pt_inner hc.1 wc vc, real_inner_comm v w, ← hc.2, real_inner_comm c v, real_inner_comm c w]
    field_simp; ring
  have hs := disc_side (thales_disc hc.1 hd.symm cv) hWV
  have b : ‖pt c v‖ * ‖pt c w‖ < 4 / 3 := by
    have e1 := pt_inner hc.1 vc vc
    have e2 := pt_inner hc.1 wc wc
    rw [real_inner_self_eq_norm_sq, inner_self_one nv] at e1
    rw [real_inner_self_eq_norm_sq, inner_self_one nw] at e2
    rw [← abs_of_nonneg (mul_nonneg (norm_nonneg (pt c v)) (norm_nonneg (pt c w)))]
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    rw [mul_pow, e1, e2]
    have h2 := hc.2
    rw [real_inner_comm v c, real_inner_comm w c] at h2
    generalize ⟪v, c⟫_ℝ = a at *; generalize ⟪w, c⟫_ℝ = b at *; generalize ⟪v, w⟫_ℝ = t at *
    have k : 2 * |t| ≤ a ^ 2 + b ^ 2 := by
      rw [← h2, abs_mul]
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have s := sq_abs t
    have t0 := abs_nonneg t
    have l : 11 / 25 < |t| := by
      by_contra hcon; push Not at hcon; nlinarith
    have t2 : 0 < t ^ 2 := by rw [← s]; positivity
    have e : (1 / (a * a) - 1) * (1 / (b * b) - 1) = (1 - a ^ 2 - b ^ 2 + t ^ 2) / t ^ 2 := by
      rw [← h2]; field_simp; ring
    rw [e, div_lt_iff₀ t2]
    nlinarith
  linarith

end

end Interval
