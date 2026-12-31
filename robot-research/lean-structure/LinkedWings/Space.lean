import LinkedWings.Statement
import OneOffPlanes.Main

/-! # The cross product, and three planes with moving rays (072h, section 1) -/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace LinkedWings

/-! ### Cross product in the standard coordinates -/

/-- The cross product. -/
noncomputable def cr (p q : E) : E := !₂[p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]

theorem dot (p q : E) : ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem cr0 (p q : E) : cr p q 0 = p 1 * q 2 - p 2 * q 1 := by simp [cr]
theorem cr1 (p q : E) : cr p q 1 = p 2 * q 0 - p 0 * q 2 := by simp [cr]
theorem cr2 (p q : E) : cr p q 2 = p 0 * q 1 - p 1 * q 0 := by simp [cr]

theorem ext3 {p q : E} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i <;> assumption

theorem cr_left (p q : E) : ⟪cr p q, p⟫_ℝ = 0 := by rw [dot, cr0, cr1, cr2]; ring
theorem cr_right (p q : E) : ⟪cr p q, q⟫_ℝ = 0 := by rw [dot, cr0, cr1, cr2]; ring

theorem cr_cr (p q : E) : cr p (cr p q) = ⟪p, q⟫_ℝ • p - ⟪p, p⟫_ℝ • q := by
  apply ext3 <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cr0, cr1, cr2, dot] <;> ring

theorem cr_smul (p q : E) (c : ℝ) : cr p (c • q) = c • cr p q := by
  apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul, cr0, cr1, cr2] <;> ring

theorem binet (a c p q : E) : ⟪cr a c, cr p q⟫_ℝ = ⟪a, p⟫_ℝ * ⟪c, q⟫_ℝ - ⟪a, q⟫_ℝ * ⟪c, p⟫_ℝ := by
  simp only [dot, cr0, cr1, cr2]; ring

theorem cr_ne {p q : E} (p0 : p ≠ 0) (h : Differ p q) : cr p q ≠ 0 := by
  intro e
  have h1 := cr_cr p q
  have h2 : cr p (0 : E) = 0 := by apply ext3 <;> simp [cr0, cr1, cr2]
  rw [e, h2] at h1
  have pp : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 p0
  refine h (⟪p, q⟫_ℝ / ⟪p, p⟫_ℝ) ?_
  have h3 : ⟪p, p⟫_ℝ • q = ⟪p, q⟫_ℝ • p := (sub_eq_zero.1 h1.symm).symm
  rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ pp, one_smul]

theorem Differ.symm {p q : E} (p0 : p ≠ 0) (h : Differ p q) : Differ q p := fun r e => by
  have r0 : r ≠ 0 := by rintro rfl; exact p0 (by rw [e, zero_smul])
  exact h r⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul])

theorem differ_of_orth {p q : E} (q0 : q ≠ 0) (h : ⟪p, q⟫_ℝ = 0) : Differ p q := fun r e =>
  q0 (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [e]; rw [real_inner_smul_left, h, mul_zero]))

theorem sw {p q : E} (h : ⟪p, q⟫_ℝ = 0) : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

/-- **No four-cycle**: `a` and `c` both at right angles to two different rays `p`, `q` are the same ray. -/
theorem no_square {p q a c : E} (p0 : p ≠ 0) (c0 : a ≠ 0) (pq : Differ p q) (ac : Differ a c) (h1 : ⟪a, p⟫_ℝ = 0) (h2 : ⟪a, q⟫_ℝ = 0)
    (h3 : ⟪c, p⟫_ℝ = 0) (h4 : ⟪c, q⟫_ℝ = 0) : False := by
  obtain ⟨r, hr⟩ := parallel p0 pq c0 h3 h4 h1 h2
  exact ac r hr

theorem eq_cr {n w a : E} (n0 : n ≠ 0) (h : Differ n w) (h1 : ⟪n, a⟫_ℝ = 0) (h2 : ⟪w, a⟫_ℝ = 0) : ∃ c : ℝ, a = c • cr n w :=
  parallel n0 h (cr_ne n0 h) (sw h1) (sw h2) (cr_left _ _) (cr_right _ _)

/-! ### Three planes -/

/-- Follow the right angles from `w` through the planes of `q` and `r`, with a change of slot in each. -/
theorem chain {p q r w B B' C C' : E} (pq : ⟪p, q⟫_ℝ ≠ 0) (qr : ⟪q, r⟫_ℝ ≠ 0) (B0 : B ≠ 0) (B0' : B' ≠ 0) (C0 : C ≠ 0)
    (C0' : C' ≠ 0) (pw : ⟪p, w⟫_ℝ = 0) (w0 : w ≠ 0) (qB : ⟪q, B⟫_ℝ = 0) (qB' : ⟪q, B'⟫_ℝ = 0) (rC : ⟪r, C⟫_ℝ = 0) (rC' : ⟪r, C'⟫_ℝ = 0)
    (h1 : ⟪w, B⟫_ℝ = 0) (h2 : ⟪B, B'⟫_ℝ = 0) (h3 : ⟪B', C⟫_ℝ = 0) (h4 : ⟪C, C'⟫_ℝ = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ C' = c • cr r (cr r (cr q (cr q w))) := by
  have q0 : q ≠ 0 := by rintro rfl; simp at pq
  have r0 : r ≠ 0 := by rintro rfl; simp at qr
  have qw : Differ q w := (show Differ w q from fun k e => pq (by rw [e, real_inner_smul_right, pw, mul_zero])).symm w0
  obtain ⟨c1, e1⟩ := eq_cr q0 qw qB h1
  obtain ⟨c2, e2⟩ := eq_cr q0 (differ_of_orth B0 qB) qB' h2
  have rB : Differ r B' := (show Differ B' r from fun k e => qr (by rw [e, real_inner_smul_right, qB', mul_zero])).symm B0'
  obtain ⟨c3, e3⟩ := eq_cr r0 rB rC h3
  obtain ⟨c4, e4⟩ := eq_cr r0 (differ_of_orth C0 rC) rC' h4
  have e : C' = (c4 * c3 * c2 * c1) • cr r (cr r (cr q (cr q w))) := by
    rw [e4, e3, e2, e1]; simp only [cr_smul, smul_smul, mul_assoc]
  exact ⟨_, fun h => C0' (by rw [e, h, zero_smul]), e⟩

/-- A linear form in the plane of `p` takes every value in it. -/
theorem onto {f : ℝ → ℝ → E} (h : LinForm f) {p : E} (p0 : p ≠ 0) (hp : ∀ s t, ⟪p, f s t⟫_ℝ = 0) {w : E} (hw : ⟪p, w⟫_ℝ = 0)
    (w0 : w ≠ 0) : ∃ s t, (s ≠ 0 ∨ t ≠ 0) ∧ f s t = w := by
  obtain ⟨a, d, hi, hf⟩ := h
  have ha := hp 1 0; have hd := hp 0 1
  simp only [hf, one_smul, zero_smul, add_zero, zero_add] at ha hd
  obtain ⟨s, t, e⟩ := span_plane p0 ha hd hi hw
  refine ⟨s, t, ?_, by rw [hf, e]⟩
  by_contra hc; push Not at hc
  exact w0 (by rw [e, hc.1, hc.2]; simp)

variable {p q r : E} {P P' Q Q' R R' : ℝ → ℝ → E}

/-- **One repetition** (at `p`): the five right angles cannot all hold for every parameter. -/
theorem no_pentagon (pq : ⟪p, q⟫_ℝ ≠ 0) (qr : ⟪q, r⟫_ℝ ≠ 0) (rp : ⟪r, p⟫_ℝ ≠ 0) (dpq : Differ p q)
    (hP : LinForm P) (hQ : LinForm Q) (hQ' : LinForm Q') (hR : LinForm R) (hR' : LinForm R')
    (pP : ∀ s t, ⟪p, P s t⟫_ℝ = 0) (qQ : ∀ s t, ⟪q, Q s t⟫_ℝ = 0) (qQ' : ∀ s t, ⟪q, Q' s t⟫_ℝ = 0)
    (rR : ∀ s t, ⟪r, R s t⟫_ℝ = 0) (rR' : ∀ s t, ⟪r, R' s t⟫_ℝ = 0)
    (h1 : ∀ s t, ⟪P s t, Q s t⟫_ℝ = 0) (h2 : ∀ s t, ⟪Q s t, Q' s t⟫_ℝ = 0) (h3 : ∀ s t, ⟪Q' s t, R s t⟫_ℝ = 0)
    (h4 : ∀ s t, ⟪R s t, R' s t⟫_ℝ = 0) (h5 : ∀ s t, ⟪R' s t, P s t⟫_ℝ = 0) : False := by
  have p0 : p ≠ 0 := by rintro rfl; simp at pq
  have q0 : q ≠ 0 := by rintro rfl; simp at pq
  have r0 : r ≠ 0 := by rintro rfl; simp at qr
  have x0 := cr_ne p0 dpq
  obtain ⟨s, t, hst, e⟩ := onto hP p0 pP (sw (cr_left p q)) x0
  obtain ⟨c, c0, hc⟩ := chain pq qr (hQ.ne hst) (hQ'.ne hst) (hR.ne hst) (hR'.ne hst) (pP s t) (hP.ne hst) (qQ s t) (qQ' s t) (rR s t) (rR' s t)
    (h1 s t) (h2 s t) (h3 s t) (h4 s t)
  have h := h5 s t
  rw [hc, e, real_inner_smul_left, mul_eq_zero, or_iff_right c0] at h
  -- `r` would be parallel to the common ray of the planes of `p` and `q`
  have key : ⟪q, q⟫_ℝ * ⟪cr r (cr p q), cr r (cr p q)⟫_ℝ = 0 := by
    rw [cr_cr q, sw (cr_right p q)] at h
    rw [← h]; simp only [dot, cr0, cr1, cr2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [mul_eq_zero, or_iff_right (inner_self_ne_zero.2 q0)] at key
  refine cr_ne r0 (fun k e => ?_) (inner_self_eq_zero (𝕜 := ℝ).1 key)
  have h7 := cr_left p q
  rw [e, real_inner_smul_left, mul_eq_zero, or_iff_left rp] at h7
  exact x0 (by rw [e, h7, zero_smul])

/-- The identity for three changes, at every `w` in the plane of `p`. -/
theorem hexagon_at (pq : ⟪p, q⟫_ℝ ≠ 0) (qr : ⟪q, r⟫_ℝ ≠ 0)
    (hP : LinForm P) (hQ : LinForm Q) (hQ' : LinForm Q') (hR : LinForm R) (hR' : LinForm R') (hP' : LinForm P')
    (pP : ∀ s t, ⟪p, P s t⟫_ℝ = 0) (pP' : ∀ s t, ⟪p, P' s t⟫_ℝ = 0) (qQ : ∀ s t, ⟪q, Q s t⟫_ℝ = 0) (qQ' : ∀ s t, ⟪q, Q' s t⟫_ℝ = 0)
    (rR : ∀ s t, ⟪r, R s t⟫_ℝ = 0) (rR' : ∀ s t, ⟪r, R' s t⟫_ℝ = 0)
    (h1 : ∀ s t, ⟪P s t, Q s t⟫_ℝ = 0) (h2 : ∀ s t, ⟪Q s t, Q' s t⟫_ℝ = 0) (h3 : ∀ s t, ⟪Q' s t, R s t⟫_ℝ = 0)
    (h4 : ∀ s t, ⟪R s t, R' s t⟫_ℝ = 0) (h5 : ∀ s t, ⟪R' s t, P' s t⟫_ℝ = 0) (h6 : ∀ s t, ⟪P' s t, P s t⟫_ℝ = 0) {w : E}
    (pw : ⟪p, w⟫_ℝ = 0) (w0 : w ≠ 0) :
    (⟪q, w⟫_ℝ * ⟪q, r⟫_ℝ - ⟪q, q⟫_ℝ * ⟪r, w⟫_ℝ) * ⟪r, cr p w⟫_ℝ - ⟪r, r⟫_ℝ * ⟪q, w⟫_ℝ * ⟪q, cr p w⟫_ℝ = 0 := by
  have p0 : p ≠ 0 := by rintro rfl; simp at pq
  obtain ⟨s, t, hst, e⟩ := onto hP p0 pP pw w0
  obtain ⟨c, c0, hc⟩ := chain pq qr (hQ.ne hst) (hQ'.ne hst) (hR.ne hst) (hR'.ne hst) (pP s t) (hP.ne hst) (qQ s t) (qQ' s t) (rR s t) (rR' s t)
    (h1 s t) (h2 s t) (h3 s t) (h4 s t)
  obtain ⟨c', hc'⟩ := eq_cr p0 (differ_of_orth w0 pw) (pP' s t) (by have := sw (h6 s t); rwa [e] at this)
  have c0' : c' ≠ 0 := by rintro rfl; exact hP'.ne hst (by rw [hc', zero_smul])
  have h := h5 s t
  rw [hc, hc', e, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right c0, or_iff_right c0', cr_cr, cr_cr] at h
  have h7 := cr_right p w
  rw [← h]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm q r, sw h7]; ring

/-- **Three changes**: the six right angles cannot all hold for every parameter. -/
theorem no_hexagon (pq : ⟪p, q⟫_ℝ ≠ 0) (qr : ⟪q, r⟫_ℝ ≠ 0) (rp : ⟪r, p⟫_ℝ ≠ 0) (dpq : Differ p q)
    (hP : LinForm P) (hQ : LinForm Q) (hQ' : LinForm Q') (hR : LinForm R) (hR' : LinForm R') (hP' : LinForm P')
    (pP : ∀ s t, ⟪p, P s t⟫_ℝ = 0) (pP' : ∀ s t, ⟪p, P' s t⟫_ℝ = 0) (qQ : ∀ s t, ⟪q, Q s t⟫_ℝ = 0) (qQ' : ∀ s t, ⟪q, Q' s t⟫_ℝ = 0)
    (rR : ∀ s t, ⟪r, R s t⟫_ℝ = 0) (rR' : ∀ s t, ⟪r, R' s t⟫_ℝ = 0)
    (h1 : ∀ s t, ⟪P s t, Q s t⟫_ℝ = 0) (h2 : ∀ s t, ⟪Q s t, Q' s t⟫_ℝ = 0) (h3 : ∀ s t, ⟪Q' s t, R s t⟫_ℝ = 0)
    (h4 : ∀ s t, ⟪R s t, R' s t⟫_ℝ = 0) (h5 : ∀ s t, ⟪R' s t, P' s t⟫_ℝ = 0) (h6 : ∀ s t, ⟪P' s t, P s t⟫_ℝ = 0) : False := by
  have p0 : p ≠ 0 := by rintro rfl; simp at pq
  have q0 : q ≠ 0 := by rintro rfl; simp at pq
  have r0 : r ≠ 0 := by rintro rfl; simp at qr
  have x0 := cr_ne p0 dpq
  have a0 : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 p0
  have b0 : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.2 q0
  have c0 : 0 < ⟪r, r⟫_ℝ := real_inner_self_pos.2 r0
  have X : 0 < ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2 := by
    have := real_inner_self_pos.2 x0; rw [binet, real_inner_comm p q] at this; linarith [this]
  have HP := fun {w : E} => hexagon_at pq qr hP hQ hQ' hR hR' hP' pP pP' qQ qQ' rR rR' h1 h2 h3 h4 h5 h6 (w := w)
  have HQ := fun {w : E} => hexagon_at qr rp hQ' hR hR' hP' hP hQ qQ' qQ rR rR' pP' pP h3 h4 h5 h6 h1 h2 (w := w)
  by_cases D : ⟪r, cr p q⟫_ℝ = 0
  · -- the three normals in one plane
    have k0 : cr p q + cr p (cr p q) ≠ 0 := fun h => by
      have := congrArg (fun z => ⟪cr p q, z⟫_ℝ) h
      simp only [inner_add_right, sw (cr_right p (cr p q)), inner_zero_right, add_zero] at this
      exact x0 (inner_self_eq_zero (𝕜 := ℝ).1 this)
    have H := HP (w := cr p q + cr p (cr p q)) (by rw [inner_add_right, sw (cr_left _ _), sw (cr_left _ _), add_zero]) k0
    have gram : ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ * ⟪r, r⟫_ℝ + 2 * ⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ * ⟪r, p⟫_ℝ - ⟪p, p⟫_ℝ * ⟪q, r⟫_ℝ ^ 2 - ⟪q, q⟫_ℝ * ⟪r, p⟫_ℝ ^ 2 -
        ⟪r, r⟫_ℝ * ⟪p, q⟫_ℝ ^ 2 = 0 := by
      rw [show (0 : ℝ) = ⟪r, cr p q⟫_ℝ ^ 2 by rw [D]; ring]; simp only [dot, cr0, cr1, cr2]; ring
    have e1 : ⟪q, cr p q + cr p (cr p q)⟫_ℝ = ⟪p, q⟫_ℝ ^ 2 - ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ := by simp only [dot, PiLp.add_apply, cr0, cr1, cr2]; ring
    have e2 : ⟪r, cr p q + cr p (cr p q)⟫_ℝ = ⟪p, q⟫_ℝ * ⟪r, p⟫_ℝ - ⟪p, p⟫_ℝ * ⟪q, r⟫_ℝ := by
      rw [inner_add_right, D]; simp only [dot, cr0, cr1, cr2]; ring
    have e3 : ⟪r, cr p (cr p q + cr p (cr p q))⟫_ℝ = ⟪p, q⟫_ℝ * ⟪r, p⟫_ℝ - ⟪p, p⟫_ℝ * ⟪q, r⟫_ℝ := by
      rw [show ⟪r, cr p (cr p q + cr p (cr p q))⟫_ℝ = ⟪p, q⟫_ℝ * ⟪r, p⟫_ℝ - ⟪p, p⟫_ℝ * ⟪q, r⟫_ℝ - ⟪p, p⟫_ℝ * ⟪r, cr p q⟫_ℝ by
        simp only [dot, PiLp.add_apply, cr0, cr1, cr2]; ring, D]; ring
    have e4 : ⟪q, cr p (cr p q + cr p (cr p q))⟫_ℝ = ⟪p, q⟫_ℝ ^ 2 - ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ := by
      simp only [dot, PiLp.add_apply, cr0, cr1, cr2]; ring
    rw [e1, e2, e3, e4] at H
    have cs1 : ⟪q, r⟫_ℝ ^ 2 ≤ ⟪q, q⟫_ℝ * ⟪r, r⟫_ℝ := by have := real_inner_mul_inner_self_le q r; nlinarith [this]
    have cs2 : ⟪r, p⟫_ℝ ^ 2 ≤ ⟪r, r⟫_ℝ * ⟪p, p⟫_ℝ := by have := real_inner_mul_inner_self_le r p; nlinarith [this]
    generalize ⟪p, p⟫_ℝ = a at *
    generalize ⟪q, q⟫_ℝ = b at *
    generalize ⟪r, r⟫_ℝ = c at *
    generalize ⟪p, q⟫_ℝ = f at *
    generalize ⟪q, r⟫_ℝ = g at *
    generalize ⟪r, p⟫_ℝ = h at *
    have E : (a * b - f ^ 2) * (a * b * c - f * g * h) = 0 := by linear_combination (-1) * H + (b * a - (a * b - f ^ 2)) * gram
    rw [mul_eq_zero, or_iff_right X.ne'] at E
    have E' : (a * b) * (b * c) * (c * a) = f ^ 2 * g ^ 2 * h ^ 2 := by
      have : a * b * c = f * g * h := by linarith
      calc _ = (a * b * c) ^ 2 := by ring
        _ = _ := by rw [this]; ring
    have g0 : 0 < g ^ 2 := by positivity
    have h0 : 0 < h ^ 2 := by positivity
    have : f ^ 2 * g ^ 2 * h ^ 2 < (a * b) * (b * c) * (c * a) := by
      calc f ^ 2 * g ^ 2 * h ^ 2 = f ^ 2 * (g ^ 2 * h ^ 2) := by ring
        _ < (a * b) * (g ^ 2 * h ^ 2) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ ≤ (a * b) * ((b * c) * (c * a)) := by gcongr
        _ = _ := by ring
    linarith
  · have Hp := HP (w := cr p q) (sw (cr_left _ _)) x0
    have y0 : cr q r ≠ 0 := fun h => D (by
      rw [show ⟪r, cr p q⟫_ℝ = ⟪p, cr q r⟫_ℝ by simp only [dot, cr0, cr1, cr2]; ring, h, inner_zero_right])
    have Hq := HQ (w := cr q r) (sw (cr_left _ _)) y0
    have D' : ⟪p, cr q r⟫_ℝ ≠ 0 := by
      rwa [show ⟪p, cr q r⟫_ℝ = ⟪r, cr p q⟫_ℝ by simp only [dot, cr0, cr1, cr2]; ring]
    rw [sw (cr_right p q)] at Hp
    rw [sw (cr_right q r)] at Hq
    have e1 : ⟪r, cr p (cr p q)⟫_ℝ = 0 := by
      have : ⟪q, q⟫_ℝ * ⟪r, cr p q⟫_ℝ * ⟪r, cr p (cr p q)⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero b0.ne' D)
    have e2 : ⟪p, cr q (cr q r)⟫_ℝ = 0 := by
      have : ⟪r, r⟫_ℝ * ⟪p, cr q r⟫_ℝ * ⟪p, cr q (cr q r)⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero c0.ne' D')
    rw [cr_cr, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at e1 e2
    rw [real_inner_comm q r] at e1
    rw [real_inner_comm r p] at e2
    have : (⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2) * ⟪r, p⟫_ℝ = 0 := by linear_combination (-⟪p, p⟫_ℝ) * e2 - ⟪p, q⟫_ℝ * e1
    exact (mul_ne_zero X.ne' rp) this

end LinkedWings
