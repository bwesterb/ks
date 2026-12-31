import FourLoose.Statement
import FourLoose.Graphs

/-!
# The one-parameter family (section 2)

`ray u i` are the seventeen active rays in the order `01, 12, 23, 34, 45, 06, 36, 27, 57, 08, 48, 19, 59, a, b, c, d` of the text (`RAYS` in
`parameter.py`); the true vectors are `diag (t, 1, w)` times these, `t² = u² - 1`, `w² = 1 + u - u²`, so that their inner product is `form u`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace FourLoose

/-- Stretching the axes. -/
noncomputable def stretch (t w : ℝ) (ht : t ≠ 0) (hw : w ≠ 0) : V3 ≃ₗ[ℝ] V3 where
  toFun p := (p.1 / t, p.2.1, p.2.2 / w)
  invFun p := (t * p.1, p.2.1, w * p.2.2)
  map_add' p q := by simp [add_div]
  map_smul' r p := by simp [mul_div_assoc]
  left_inv p := by ext <;> simp <;> field_simp
  right_inv p := by ext <;> simp <;> field_simp

lemma par_stretch {t w : ℝ} (ht : t ≠ 0) (hw : w ≠ 0) {z : V3} {a b c : ℝ} (h : Par z (t * a, b, w * c)) : Par (stretch t w ht hw z) (a, b, c) := by
  obtain ⟨r, r0, rfl⟩ := h
  refine ⟨r, r0, ?_⟩
  rw [map_smul]
  congr 1
  simp [stretch, ht, hw]

theorem one_parameter : OneParameter := by
  intro x x0 ne hb
  obtain ⟨L, hL, h1, h7, h2⟩ := frame (x0 1) (x0 7) (x0 2) (hb (1, 2, 7) (by decide)).2.1 (hb (1, 2, 7) (by decide)).1
    (by rw [real_inner_comm]; exact (hb (1, 2, 7) (by decide)).2.2)
  have o := hb
  simp only [hL] at o
  simp only [tenBases, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at o
  obtain ⟨⟨o0506, o0508, o0608⟩, ⟨o0112, o0119, o1219⟩, ⟨o1223, o1227, o2327⟩, ⟨o2334, o2336, o3436⟩, ⟨o3445, o3448, o4548⟩, ⟨o4557, o4559, o5759⟩,
    ⟨o0636, o06a, o36a⟩, ⟨o2757, o27b, o57b⟩, ⟨o0848, o08c, o48c⟩, o1959, o19d, o59d⟩ := o
  have z0 : ∀ i, L (x i) ≠ 0 := fun i => by simpa using x0 i
  have nL : ∀ i j, i ≠ j → ∀ r : ℝ, L (x j) ≠ r • L (x i) := fun i j ij r h => ne i j ij r (L.injective (by rw [h, map_smul]))
  have sw : ∀ {p q : V3}, dot3 p q = 0 → dot3 q p = 0 := fun h => by rw [dot3_comm]; exact h
  obtain ⟨t, t0, h3⟩ := off_z (z0 3) h1 h7 h2 (sw o2334) (nL 1 3 (by decide)) (nL 7 3 (by decide))
  obtain ⟨h, hh, h0⟩ := off_x (z0 0) h1 h7 h2 o0112 (nL 7 0 (by decide)) (nL 2 0 (by decide))
  have h6 : Par (L (x 6)) (-t, 1, 0) := by
    simpa [cross3] using par_cross (z0 6) (z0 2) (nL 2 3 (by decide)) h2 h3 (sw o2336) (sw o3436)
  have h11 : Par (L (x 11)) (0, -h, 1) := by
    simpa [cross3] using par_cross (z0 11) (z0 1) (nL 1 0 (by decide)) h1 h0 (sw o1219) (sw o0119)
  -- the ray 45
  obtain ⟨k, h4⟩ : ∃ k, Par (L (x 4)) (-t, 1, k) := by
    have hp := (h3.dot (⟨1, one_ne_zero, (one_smul ℝ _).symm⟩ : Par (L (x 4)) (L (x 4)))).1 o3445
    have n := nL 2 4 (by decide)
    obtain ⟨c, c0, e2⟩ := h2
    rcases e : L (x 4) with ⟨p, q, s⟩
    rw [e] at hp n
    simp only [dot3] at hp
    have q0 : q ≠ 0 := fun q0 => n (s / c) (by rw [e2]; simp [q0, c0]; rw [q0] at hp; linarith)
    exact ⟨s / q, q, q0, by simp; exact ⟨by linarith, by field_simp⟩⟩
  have h10 : Par (L (x 10)) (t * k, -k, 1 + t ^ 2) := by
    have := par_cross (z0 10) (z0 3) (nL 3 4 (by decide)) h3 h4 (sw o3448) (sw o4548)
    simp only [cross3] at this
    convert this using 2 <;> [ring; (congr 1 <;> ring)]
  have h8 : Par (L (x 8)) (-k, 0, -t) := by
    simpa [cross3] using par_cross (z0 8) (z0 4) (nL 4 7 (by decide)) h4 h7 (sw o4557) (sw o2757)
  have h12 : Par (L (x 12)) (-t, -k ^ 2 - t ^ 2, k) := by
    have := par_cross (z0 12) (z0 4) (nL 4 8 (by decide)) h4 h8 (sw o4559) (sw o5759)
    simp only [cross3] at this
    convert this using 2 <;> [ring; (congr 1 <;> ring)]
  have h5 : Par (L (x 5)) (-h, -h * t, t) := by
    have := par_cross (z0 5) (z0 0) (nL 0 6 (by decide)) h0 h6 (sw o0506) o0636
    simp only [cross3] at this
    convert this using 2 <;> [ring; (congr 1 <;> ring)]
  have h9 : Par (L (x 9)) (t * (1 + h ^ 2), -h ^ 2, h) := by
    have := par_cross (z0 9) (z0 0) (nL 0 5 (by decide)) h0 h5 (sw o0508) (sw o0608)
    simp only [cross3] at this
    convert this using 2 <;> [ring; (congr 1 <;> ring)]
  -- the two equations
  have E1 : k * (t ^ 2 + h ^ 2 * (1 + t ^ 2)) + h * (1 + t ^ 2) = 0 := by
    have := (h9.dot h10).1 o0848; simp only [dot3] at this; linarith
  have E2 : h * (k ^ 2 + t ^ 2) + k = 0 := by
    have := (h11.dot h12).1 o1959; simp only [dot3] at this; linarith
  have tp : 0 < t ^ 2 := by positivity
  have hp : 0 < h ^ 2 := by positivity
  obtain ⟨D, hD⟩ : ∃ D, D = t ^ 2 + h ^ 2 * (1 + t ^ 2) := ⟨_, rfl⟩
  have Dp : 0 < D := by rw [hD]; positivity
  rw [← hD] at E1
  have DD : D ^ 2 = 1 + t ^ 2 := by
    have e : h * t ^ 2 * (D ^ 2 - (1 + t ^ 2)) = 0 := by
      linear_combination D ^ 2 * E2 - (h * (k * D - h * (1 + t ^ 2)) + D) * E1 + h * (1 + t ^ 2) * hD
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e (mul_ne_zero hh tp.ne')
    · linarith
  have kD : k = -(h * D) := by
    have : D * (k + h * D) = 0 := by linear_combination E1 + h * DD
    have := (mul_eq_zero.1 this).resolve_left Dp.ne'
    linarith
  have T : t ^ 2 = D ^ 2 - 1 := by linarith
  have W : (h * D) ^ 2 = 1 + D - D ^ 2 := by rw [T] at hD; linear_combination -hD
  have w0 : h * D ≠ 0 := mul_ne_zero hh Dp.ne'
  have Wp : 0 < 1 + D - D ^ 2 := by rw [← W]; positivity
  subst kD
  refine ⟨D, by nlinarith, by linarith, L.trans (stretch t (h * D) t0 w0), fun p q => ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hL]
    simp only [stretch, form, dot3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← T, ← W]
    field_simp
  -- the seventeen rays, first the thirteen centres
  have p0 : Par (L (x 0)) (t * 0, D, h * D * 1) := h0.change D⁻¹ (by positivity) (by simp [Dp.ne']; field_simp)
  have p1 : Par (L (x 1)) (t * 1, 0, h * D * 0) := h1.change t⁻¹ (by positivity) (by simp [t0])
  have p2 : Par (L (x 2)) (t * 0, 0, h * D * 1) := h2.change (h * D)⁻¹ (inv_ne_zero w0) (by simp; field_simp)
  have p3 : Par (L (x 3)) (t * 1, D ^ 2 - 1, h * D * 0) := h3.change t⁻¹ (by positivity) (by simp [← T]; field_simp; simp)
  have p4 : Par (L (x 4)) (t * -1, 1, h * D * -1) := by simpa using h4
  have p6 : Par (L (x 6)) (t * -1, 1, h * D * 0) := by simpa using h6
  have p7 : Par (L (x 7)) (t * 0, 1, h * D * 0) := by simpa using h7
  have p11 : Par (L (x 11)) (t * 0, -(1 + D - D ^ 2), h * D * D) := h11.change (h * D ^ 2)⁻¹ (by positivity) (by
    rw [← W]; simp; constructor <;> field_simp)
  have p12 : Par (L (x 12)) (t * -1, -D, h * D * -1) := h12.change 1 one_ne_zero (by
    simp only [one_smul, Prod.mk.injEq]; exact ⟨by ring, by linear_combination -W - T, by ring⟩)
  have p8 : Par (L (x 8)) (t * (1 + D - D ^ 2), 0, h * D * -(D ^ 2 - 1)) := h8.change (t * (h * D))⁻¹ (inv_ne_zero (mul_ne_zero t0 w0)) (by
    rw [← W, ← T]; simp; constructor <;> field_simp)
  have p10 : Par (L (x 10)) (t * -(1 + D - D ^ 2), 1 + D - D ^ 2, h * D * D ^ 2) := h10.change (h * D)⁻¹ (inv_ne_zero w0) (by
    rw [← W, ← DD]; simp; refine ⟨?_, ?_, ?_⟩ <;> field_simp)
  have p5 : Par (L (x 5)) (t * -(1 + D - D ^ 2), -((D ^ 2 - 1) * (1 + D - D ^ 2)), h * D * (D * (D ^ 2 - 1))) :=
    h5.change (t * h * D ^ 2)⁻¹ (by positivity) (by
      rw [← W, ← T]; simp; refine ⟨?_, ?_, ?_⟩ <;> field_simp)
  have hu : h ^ 2 * D ^ 2 = 1 + D - D ^ 2 := by linear_combination W
  have p9 : Par (L (x 9)) (t * (1 + D), -(1 + D - D ^ 2), h * D * D) := h9.change (D ^ 2)⁻¹ (by positivity) (by
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · linear_combination hu
    · first | linear_combination hu | linear_combination -hu)
  have D1 : D - 1 ≠ 0 := fun h => by
    have : D = 1 := by linarith
    rw [this] at T; linarith
  -- the four private rays
  have p13 : Par (L (x 13)) (t * 1, D ^ 2 - 1, h * D * D) := by
    refine (par_cross (z0 13) (z0 5) (nL 5 6 (by decide)) p5 p6 (sw o06a) (sw o36a)).change (-(h * D * D * t)) (by simp [hh, Dp.ne', t0]) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [← W, ← T] <;> first | ring1 | linear_combination (t * h ^ 2 * D ^ 2) * DD
  have p14 : Par (L (x 14)) (t * 1, 0, h * D * 1) := by
    refine (par_cross (z0 14) (z0 7) (nL 7 8 (by decide)) p7 p8 (sw o27b) (sw o57b)).change (-(h * D * t)) (by simp [hh, Dp.ne', t0]) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [← W, ← T] <;> first | ring1 | linear_combination (t * h ^ 2 * D ^ 2) * DD
  have p15 : Par (L (x 15)) (t * (1 + D - D ^ 2), 2 * D ^ 2 - D - 1, h * D * (D - D ^ 2)) := by
    refine (par_cross (z0 15) (z0 9) (nL 9 10 (by decide)) p9 p10 (sw o08c) (sw o48c)).change (-(t * D * (h * D) / (D - 1))) (by simp [hh, Dp.ne', t0, D1]) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;>
      first | ring1 | linear_combination T | linear_combination -(D ^ 3 - D ^ 2) * hu | (ring_nf; linear_combination T) |
        (ring_nf; linear_combination -(D ^ 3 - D ^ 2) * hu)
  have p16 : Par (L (x 16)) (t * -1, D ^ 2 - D, h * D * (D - 1)) := by
    refine (par_cross (z0 16) (z0 11) (nL 11 12 (by decide)) p11 p12 (sw o19d) (sw o59d)).change (-(t * (h * D) / (D - 1))) (by simp [hh, Dp.ne', t0, D1]) ?_
    simp only [cross3, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> first | ring1 | linear_combination -T | linear_combination hu
  have st : ∀ {i a b c}, Par (L (x i)) (t * a, b, h * D * c) → Par ((L.trans (stretch t (h * D) t0 w0)) (x i)) (a, b, c) := fun h => par_stretch t0 w0 h
  intro i
  fin_cases i
  · exact st p0
  · exact st p1
  · exact st p2
  · exact st p3
  · exact st p4
  · exact st p5
  · exact st p6
  · exact st p7
  · exact st p8
  · exact st p9
  · exact st p10
  · exact st p11
  · exact st p12
  · exact st p13
  · exact st p14
  · exact st p15
  · exact st p16

end FourLoose
