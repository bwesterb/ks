import TwelveUnknown.Wing

/-! # The local degree bounds (072g sections 1 and 5)

* `marked_base`: a base of three marks: at most 2;
* `two_wings`: an axis with two wings: at most 4;
* `next_axis`: one more axis at a right angle to a known one: at most 2;
* `ten`: two axes at a right angle, two wings at each: at most 8;
* `nine`: a base with a wing at each axis: at most 16. -/

open scoped InnerProductSpace
open Polynomial TriangleRules LinearRelations OneOffPlanes RaySign

namespace TwelveUnknown

variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E} {t : ℝ} {n m : ℕ}
  {p q r w x y z u v a c d e f g u₁ v₁ u₂ v₂ u₃ v₃ : E}

/-- A **wing** at `x`: a base `x, u, v` of rays outside `K`, with contacts `a` of `u` and `c` of `v` over `K`. -/
structure Wing (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x u v a c : E) : Prop where
  x0 : x ≠ 0
  u0 : u ≠ 0
  v0 : v ≠ 0
  xu : ⟪x, u⟫_ℝ = 0
  xv : ⟪x, v⟫_ℝ = 0
  uv : ⟪u, v⟫_ℝ = 0
  ka : IsKRay K b a
  kc : IsKRay K b c
  au : ⟪a, u⟫_ℝ = 0
  cv : ⟪c, v⟫_ℝ = 0
  xK : ¬IsKRay K b x
  uK : ¬IsKRay K b u
  vK : ¬IsKRay K b v

theorem Wing.symm (h : Wing K b x u v a c) : Wing K b x v u c a :=
  ⟨h.x0, h.v0, h.u0, h.xv, h.xu, sw h.uv, h.kc, h.ka, h.cv, h.au, h.xK, h.vK, h.uK⟩

theorem differ_kray (q0 : q ≠ 0) (hp : IsKRay K b p) (hq : ¬IsKRay K b q) : Differ p q := fun r h => by
  obtain ⟨p', kp, -, c, -, e⟩ := hp.vec
  exact hq (isKRay_iff.2 ⟨q0, p', kp, r * c, by rw [h, e, smul_smul]⟩)

theorem differ_orth (q0 : q ≠ 0) (h : ⟪p, q⟫_ℝ = 0) : Differ p q := fun r e =>
  q0 (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [e]; rw [real_inner_smul_left, h, mul_zero]))

theorem kray_mono {L : Subfield ℝ} (h : K ≤ L) (hp : IsKRay K b p) : IsKRay L b p := by
  obtain ⟨h0, r, hr, h'⟩ := hp; exact ⟨h0, r, hr, fun i => h (h' i)⟩

theorem gram_mono {L : Subfield ℝ} (h : K ≤ L) (hG : GramIn K b) : GramIn L b := fun i j => h (hG i j)

/-- The leaves are known with the axis. -/
theorem Wing.leaves {L : Subfield ℝ} (hG : GramIn K b) (h : Wing K b x u v a c) (hL : K ≤ L) (hx : IsKRay L b x) : IsKRay L b u ∧ IsKRay L b v :=
  ⟨kray_of_two (gram_mono hL hG) h.u0 (kray_mono hL h.ka) hx (differ_kray h.x0 h.ka h.xK) (sw h.au) (sw h.xu),
    kray_of_two (gram_mono hL hG) h.v0 (kray_mono hL h.kc) hx (differ_kray h.x0 h.kc h.xK) (sw h.cv) (sw h.xv)⟩

theorem Wing.dot_ne (h : Wing K b x u v a c) : ⟪a, c⟫_ℝ ≠ 0 := fun h0 => by
  have := conic h.x0 h.u0 h.v0 h.xu h.xv h.uv h.au h.cv
  rw [h0, zero_mul, mul_eq_zero] at this
  rcases this with h1 | h1
  · -- `a` is on the line of `v`
    obtain ⟨r, hr⟩ := parallel h.x0 (differ_orth h.u0 h.xu) h.v0 h1 h.au (sw h.xv) (sw h.uv)
    exact differ_kray h.v0 h.ka h.vK r⁻¹ (by
      have : r ≠ 0 := by rintro rfl; exact h.ka.1 (by rw [hr, zero_smul])
      rw [hr, smul_smul, inv_mul_cancel₀ this, one_smul])
  · obtain ⟨r, hr⟩ := parallel h.x0 (differ_orth h.v0 h.xv) h.u0 h1 h.cv (sw h.xu) h.uv
    exact differ_kray h.u0 h.kc h.uK r⁻¹ (by
      have : r ≠ 0 := by rintro rfl; exact h.kc.1 (by rw [hr, zero_smul])
      rw [hr, smul_smul, inv_mul_cancel₀ this, one_smul])

/-- Vectors over `K` in place of `K`-rays. -/
theorem Wing.vec (h : Wing K b x u v a c) : ∃ a' c' : E, KVec K b a' ∧ KVec K b c' ∧ (∃ r : ℝ, r ≠ 0 ∧ a = r • a') ∧ (∃ r : ℝ, r ≠ 0 ∧ c = r • c') ∧
    Wing K b x u v a' c' := by
  obtain ⟨a', ka, a0, r, hr, ea⟩ := h.ka.vec
  obtain ⟨c', kc, c0, s, hs, ec⟩ := h.kc.vec
  refine ⟨a', c', ka, kc, ⟨r, hr, ea⟩, ⟨s, hs, ec⟩, { h with ka := isKRay_iff.2 ⟨a0, a', ka, 1, (one_smul _ _).symm⟩, kc := isKRay_iff.2 ⟨c0, c', kc, 1, (one_smul _ _).symm⟩, au := ?_, cv := ?_ }⟩
  · have := h.au; rw [ea, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left hr
  · have := h.cv; rw [ec, real_inner_smul_left] at this; exact (mul_eq_zero.1 this).resolve_left hs

theorem differ_scale {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {p' q' : E} (hp : p = r • p') (hq : q = s • q') (h : Differ p q) : Differ p' q' := fun k e =>
  h (s * k / r) (by rw [hq, hp, e, smul_smul, smul_smul, div_mul_cancel₀ _ hr])

/-! ### The base of three marks -/

theorem orth_all {f g : ℝ → ℝ → E} (hG : GramIn K b) (hn : ¬RootOfDegree K 2 t) (p0 : p ≠ 0) (q0 : q ≠ 0) (hf : Lin K b f) (hg : Lin K b g) {k k' : ℝ}
    (hp : p = k • f 1 t) (hq : q = k' • g 1 t) (o : ⟪p, q⟫_ℝ = 0) (s s' : ℝ) : ⟪f s s', g s s'⟫_ℝ = 0 := by
  refine lin_lin hG hn le_rfl hf hg ?_ s s'
  have k0 : k ≠ 0 := by rintro rfl; exact p0 (by rw [hp, zero_smul])
  have k0' : k' ≠ 0 := by rintro rfl; exact q0 (by rw [hq, zero_smul])
  rw [hp, hq, real_inner_smul_left, real_inner_smul_right] at o
  exact (mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left k0)).resolve_left k0'

/-- **A base of three marks**: degree at most two together. -/
theorem marked_base (hG : GramIn K b) (hp : LinkedWings.Mark K b p) (hq : LinkedWings.Mark K b q) (hr : LinkedWings.Mark K b r)
    (pq : ⟪p, q⟫_ℝ = 0) (pr : ⟪p, r⟫_ℝ = 0) (qr : ⟪q, r⟫_ℝ = 0) : Within K b 2 {p, q, r} := by
  obtain ⟨t, -, a, d, h⟩ := exists_par hG hp.1.1 hp.1.2 hp.2
  have lp : LinAt K b t p := ⟨a, d, h⟩
  have lq := LinkedWings.mark_step hG lp hp.1 hq pq
  have lr := LinkedWings.mark_step hG lp hp.1 hr pr
  refine within_of_root (t := t) ?_ ?_
  · by_contra hn
    obtain ⟨f, f1, f2, k, -, ef⟩ := lp.form hp.1.1 hp.1.2
    obtain ⟨g, g1, g2, k', -, eg⟩ := lq.form hq.1.1 hq.1.2
    obtain ⟨h, h1, h2, k'', -, eh⟩ := lr.form hr.1.1 hr.1.2
    exact no_linear_base f2 g2 h2 (orth_all hG hn hp.1.1 hq.1.1 f1 g1 ef eg pq) (orth_all hG hn hp.1.1 hr.1.1 f1 h1 ef eh pr)
      (orth_all hG hn hq.1.1 hr.1.1 g1 h1 eg eh qr)
  · rintro _ (rfl | rfl | rfl)
    exacts [(has_lin lp).kray hp.1.1, (has_lin lq).kray hq.1.1, (has_lin lr).kray hr.1.1]

/-! ### Two wings at one axis -/

theorem pair_condition {cu cv du dv U V α β γ δ : ℝ} (hV : V ≠ 0) (h1 : α ≠ 0 ∨ β ≠ 0) (h2 : γ ≠ 0 ∨ δ ≠ 0) (e1 : α * cu + β * cv = 0)
    (e2 : γ * du + δ * dv = 0) (e3 : α * γ * U + β * δ * V = 0) : cv * dv * U + cu * du * V = 0 := by
  by_cases hα : α = 0
  · subst hα
    have hβ := h1.resolve_left (not_not.2 rfl)
    have : cv = 0 := by simpa [hβ] using e1
    have hδ : δ = 0 := by simpa [hβ, hV] using e3
    subst hδ
    have hγ := h2.resolve_right (not_not.2 rfl)
    have : du = 0 := by simpa [hγ] using e2
    simp [*]
  · by_cases hγ : γ = 0
    · subst hγ
      have hδ := h2.resolve_left (not_not.2 rfl)
      have h3 : dv = 0 := by simpa [hδ] using e2
      have hβ : β = 0 := by simpa [hδ, hV] using e3
      subst hβ
      have : cu = 0 := by simpa [hα] using e1
      simp [*]
    · apply mul_left_cancel₀ (mul_ne_zero hα hγ)
      linear_combination cv * dv * e3 + V * γ * du * e1 - β * cv * V * e2

/-- The plane at right angles to `x` in the basis of the leaves. -/
theorem in_leaves (x0 : x ≠ 0) (u0 : u ≠ 0) (v0 : v ≠ 0) (xu : ⟪x, u⟫_ℝ = 0) (xv : ⟪x, v⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) (w0 : w ≠ 0) (xw : ⟪x, w⟫_ℝ = 0) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ w = α • u + β • v := by
  have hi : Indep u v := fun s t h => by
    have h1 := congrArg (fun z => ⟪u, z⟫_ℝ) h
    have h2 := congrArg (fun z => ⟪v, z⟫_ℝ) h
    simp only [inner_add_right, real_inner_smul_right, uv, sw uv, inner_zero_right, mul_zero, add_zero, zero_add, mul_eq_zero,
      or_iff_left (inner_self_ne_zero.2 u0 : ⟪u, u⟫_ℝ ≠ 0), or_iff_left (inner_self_ne_zero.2 v0 : ⟪v, v⟫_ℝ ≠ 0)] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨α, β, h⟩ := span_plane x0 xu xv hi xw
  refine ⟨α, β, ?_, h⟩
  by_contra hc; push Not at hc
  exact w0 (by rw [h, hc.1, hc.2]; simp)

/-- Both leaves in the field of the slope. -/
theorem Leaves.kray {hG : GramIn K b} {U V : Fin 3 → K[X]} (h : Leaves hG t u v a c U V) (u0 : u ≠ 0) (v0 : v ≠ 0) :
    IsKRay (slopeField K t) b u ∧ IsKRay (slopeField K t) b v :=
  ⟨Has.kray ⟨U, h.degU, h.hu⟩ u0, Has.kray ⟨V, h.degV, h.hv⟩ v0⟩

/-- The leaves with the lengths of the polynomial vectors. -/
theorem Leaves.scaled {hG : GramIn K b} {U V : Fin 3 → K[X]} (h : Leaves hG t u v a c U V) (u0 : u ≠ 0) (v0 : v ≠ 0) (xu : ⟪x, u⟫_ℝ = 0) (xv : ⟪x, v⟫_ℝ = 0)
    (uv : ⟪u, v⟫_ℝ = 0) : pt b t U ≠ 0 ∧ pt b t V ≠ 0 ∧ ⟪x, pt b t U⟫_ℝ = 0 ∧ ⟪x, pt b t V⟫_ℝ = 0 ∧ ⟪pt b t U, pt b t V⟫_ℝ = 0 := by
  obtain ⟨k, hk, eu⟩ := h.hu
  obtain ⟨k', hk', ev⟩ := h.hv
  rw [eu, real_inner_smul_right] at xu
  rw [ev, real_inner_smul_right] at xv
  rw [eu, ev, real_inner_smul_left, real_inner_smul_right] at uv
  exact ⟨fun h => u0 (by rw [eu, h, smul_zero]), fun h => v0 (by rw [ev, h, smul_zero]), (mul_eq_zero.1 xu).resolve_left hk,
    (mul_eq_zero.1 xv).resolve_left hk', (mul_eq_zero.1 ((mul_eq_zero.1 uv).resolve_left hk)).resolve_left hk'⟩

/-- **Two wings at one axis**: degree at most four for the five rays. -/
theorem two_wings (hG : GramIn K b) (h : Wing K b x u v a c) (h' : Wing K b x u₁ v₁ d e) (ac : Differ a c) (ad : Differ a d) (ae : Differ a e) :
    Within K b 4 {x, u, v, u₁, v₁} := by
  obtain ⟨a', c', ka, kc, ⟨ra, ra0, ea⟩, ⟨rc, rc0, ec⟩, H⟩ := h.vec
  obtain ⟨d', e', kd, ke, ⟨rd, rd0, ed⟩, ⟨re, re0, ee⟩, H'⟩ := h'.vec
  replace ac := differ_scale ra0 rc0 ea ec ac
  replace ad := differ_scale ra0 rd0 ea ed ad
  replace ae := differ_scale ra0 re0 ea ee ae
  obtain ⟨t, U, V, L⟩ := exists_leaves hG ka kc H.ka.1 H.kc.1 ac H.u0 H.v0 H.uK H.uv H.au H.cv
  obtain ⟨U0, V0, xU, xV, UV⟩ := L.scaled H.u0 H.v0 H.xu H.xv H.uv
  obtain ⟨α, β, h1, e1⟩ := in_leaves H.x0 U0 V0 xU xV UV H'.u0 H'.xu
  obtain ⟨γ, δ, h2, e2⟩ := in_leaves H.x0 U0 V0 xU xV UV H'.v0 H'.xv
  have dg : ∀ {g} (kg : KVec K b g) {P : Fin 3 → K[X]}, (∀ i, (P i).natDegree ≤ 1) → (dotP hG (cst kg) P).natDegree ≤ 1 := fun kg P hP =>
    (dotP_deg hG (m := 0) (n := 1) (fun i => (natDegree_C _).le) hP)
  have R : RootOfDegree K 4 t := by
    refine ⟨dotP hG (cst kd) V * dotP hG (cst ke) V * dotP hG U U + dotP hG (cst kd) U * dotP hG (cst ke) U * dotP hG V V, fun h0 => ?_, ?_, ?_⟩
    · have hd : dotP hG U U ∣ dotP hG (cst kd) U * dotP hG (cst ke) U * dotP hG V V := ⟨-(dotP hG (cst kd) V * dotP hG (cst ke) V), by linear_combination h0⟩
      rcases L.prime.dvd_or_dvd hd with hd | hd
      · rcases L.prime.dvd_or_dvd hd with hd | hd
        exacts [L.other kd ad (L.small _ (dg kd L.degU) hd), L.other ke ae (L.small _ (dg ke L.degU) hd)]
      · exact L.square hd
    · have m4 : ∀ {A B C : K[X]}, A.natDegree ≤ 1 → B.natDegree ≤ 1 → C.natDegree ≤ 2 → (A * B * C).natDegree ≤ 4 := fun hA hB hC =>
        natDegree_mul_le.trans ((add_le_add (natDegree_mul_le.trans (add_le_add hA hB)) hC).trans (by norm_num))
      exact natDegree_add_le_of_degree_le (m4 (dg kd L.degV) (dg ke L.degV) (dotP_deg hG L.degU L.degU)) (m4 (dg kd L.degU) (dg ke L.degU) (dotP_deg hG L.degV L.degV))
    · simp only [map_add, map_mul, dotP_at, cst_at]
      have k1 := H'.au; have k2 := H'.cv; have k3 := H'.uv
      rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right] at k1
      rw [e2, inner_add_right, real_inner_smul_right, real_inner_smul_right] at k2
      rw [e1, e2] at k3
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, UV, sw UV] at k3
      exact pair_condition (inner_self_ne_zero.2 V0) h1 h2 k1 k2 (by linarith)
  have ku := L.kray H.u0 H.v0
  have kx := kray_of_two (gram_mono (K_le_slope K t) hG) H.x0 ku.1 ku.2 (differ_orth H.v0 H.uv) H.xu H.xv
  have kl := h'.leaves hG (K_le_slope K t) kx
  refine within_of_root R ?_
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  exacts [kx, ku.1, ku.2, kl.1, kl.2]

/-! ### The next axis -/

/-- The value of the conic form on a line of directions. -/
theorem form_line (c d p q : E) (s : ℝ) : ⟪c, p + s • q⟫_ℝ * ⟪d, p + s • q⟫_ℝ - ⟪c, d⟫_ℝ * ⟪p + s • q, p + s • q⟫_ℝ =
    (⟪c, p⟫_ℝ * ⟪d, p⟫_ℝ - ⟪c, d⟫_ℝ * ⟪p, p⟫_ℝ) + (⟪c, p⟫_ℝ * ⟪d, q⟫_ℝ + ⟪c, q⟫_ℝ * ⟪d, p⟫_ℝ - 2 * ⟪c, d⟫_ℝ * ⟪p, q⟫_ℝ) * s +
      (⟪c, q⟫_ℝ * ⟪d, q⟫_ℝ - ⟪c, d⟫_ℝ * ⟪q, q⟫_ℝ) * s ^ 2 := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p q]; ring

/-- **One more axis** with a wing, at a right angle to a known ray: degree at most two. -/
theorem next_axis {K₀ : Subfield ℝ} (hG : GramIn K₀ b) (hK : K₀ ≤ K) (h : Wing K₀ b y u v c d) (kx : IsKRay K b x) (cx : Differ c x) (xy : ⟪x, y⟫_ℝ = 0) :
    Within K b 2 {y, u, v} := by
  have hG' := gram_mono hK hG
  by_cases ky : IsKRay K b y
  · refine (within_self (K := K) (b := b) (C := {y, u, v}) ?_).mono (by norm_num) le_rfl
    rintro _ (rfl | rfl | rfl)
    exacts [ky, (h.leaves hG hK ky).1, (h.leaves hG hK ky).2]
  obtain ⟨c', d', kc, kd, ⟨rc, rc0, ec⟩, ⟨rd, rd0, ed⟩, H⟩ := h.vec
  replace kc : KVec K b c' := fun i => hK (kc i)
  replace kd : KVec K b d' := fun i => hK (kd i)
  obtain ⟨x', kx', x0, rx, rx0, ex⟩ := kx.vec
  have xy' : ⟪x', y⟫_ℝ = 0 := by rw [ex, real_inner_smul_left] at xy; exact (mul_eq_zero.1 xy).resolve_left rx0
  have cx' := differ_scale rc0 rx0 ec ex cx
  obtain ⟨p, q, kp, kq, xp, xq, hi, t, k, k0, ey⟩ := slope hG' kx' x0 h.x0 ky xy'
  have key := conic H.x0 H.u0 H.v0 H.xu H.xv H.uv H.au H.cv
  have A := form_line c' d' p q
  have R : RootOfDegree K 2 t := by
    set F : K[X] := dotP hG' (cst kc) (lin kp kq) * dotP hG' (cst kd) (lin kp kq) - C ⟨⟪c', d'⟫_ℝ, kc.inner hG' kd⟩ * dotP hG' (lin kp kq) (lin kp kq) with hF
    have ev : ∀ s : ℝ, aeval s F = ⟪c', p + s • q⟫_ℝ * ⟪d', p + s • q⟫_ℝ - ⟪c', d'⟫_ℝ * ⟪p + s • q, p + s • q⟫_ℝ := fun s => by
      rw [hF]; simp only [map_sub, map_mul, dotP_at, cst_at, lin_at, aeval_C]; rfl
    refine ⟨F, fun h0 => ?_, ?_, ?_⟩
    · -- the form would vanish on the whole plane, also at the ray of the plane at a right angle to `c`
      have z : ∀ s : ℝ, _ := fun s => (A s).symm.trans ((ev s).symm.trans (by rw [h0, map_zero]))
      have z0 := z 0; have z1 := z 1; have z2 := z (-1)
      have z3 : ⟪c', p⟫_ℝ * ⟪d', p⟫_ℝ - ⟪c', d'⟫_ℝ * ⟪p, p⟫_ℝ = 0 := by linarith
      have z4 : ⟪c', q⟫_ℝ * ⟪d', q⟫_ℝ - ⟪c', d'⟫_ℝ * ⟪q, q⟫_ℝ = 0 := by linarith
      have z5 : ⟪c', p⟫_ℝ * ⟪d', q⟫_ℝ + ⟪c', q⟫_ℝ * ⟪d', p⟫_ℝ - 2 * ⟪c', d'⟫_ℝ * ⟪p, q⟫_ℝ = 0 := by linarith
      set w := ⟪c', q⟫_ℝ • p - ⟪c', p⟫_ℝ • q with hw
      have cw : ⟪c', w⟫_ℝ = 0 := by rw [hw, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
      have ww : ⟪c', d'⟫_ℝ * ⟪w, w⟫_ℝ = 0 := by
        have : ⟪c', w⟫_ℝ * ⟪d', w⟫_ℝ - ⟪c', d'⟫_ℝ * ⟪w, w⟫_ℝ = 0 := by
          rw [hw]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p q]
          linear_combination ⟪c', q⟫_ℝ ^ 2 * z3 + ⟪c', p⟫_ℝ ^ 2 * z4 - ⟪c', q⟫_ℝ * ⟪c', p⟫_ℝ * z5
        rw [cw] at this; linarith
      have w0 : w = 0 := inner_self_eq_zero.1 ((mul_eq_zero.1 ww).resolve_left H.dot_ne)
      obtain ⟨h1, h2⟩ := hi ⟪c', q⟫_ℝ (-⟪c', p⟫_ℝ) (by rw [← w0, hw]; module)
      have p0 : p ≠ 0 := by rintro rfl; exact one_ne_zero (hi 1 0 (by simp)).1
      obtain ⟨r, hr⟩ := parallel (u := x') (w := c') p0 (fun r h => one_ne_zero (hi (-r) 1 (by rw [h]; module)).2) H.ka.1 xp xq (by linarith) h1
      exact cx' r hr
    · refine natDegree_sub_le_of_le ?_ ?_ |>.trans (max_self 2).le
      · exact natDegree_mul_le.trans (add_le_add (dotP_deg hG' (m := 0) (n := 1) (fun i => (natDegree_C _).le) (lin_deg kp kq))
          (dotP_deg hG' (m := 0) (n := 1) (fun i => (natDegree_C _).le) (lin_deg kp kq)))
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]; exact dotP_deg hG' (lin_deg kp kq) (lin_deg kp kq)
    · rw [ev]
      rw [ey] at key
      simp only [real_inner_smul_left, real_inner_smul_right] at key
      have : k ^ 2 * (⟪c', p + t • q⟫_ℝ * ⟪d', p + t • q⟫_ℝ - ⟪c', d'⟫_ℝ * ⟪p + t • q, p + t • q⟫_ℝ) = 0 := by linear_combination key
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 k0)
  have kL : IsKRay (slopeField K t) b y := Has.kray ⟨lin kp kq, lin_deg kp kq, k, k0, by rw [lin_at]; exact ey⟩ h.x0
  have kl := h.leaves hG (hK.trans (K_le_slope K t)) kL
  refine within_of_root R ?_
  rintro _ (rfl | rfl | rfl)
  exacts [kL, kl.1, kl.2]

/-- Adjoin first `C`, then `D`. -/
theorem within_union {C D : Set E} (hC : Within K b m C) (hD : ∀ L : Subfield ℝ, K ≤ L → (∀ p ∈ C, IsKRay L b p) → Within L b n D) : Within K b (m * n) (C ∪ D) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := hC
  obtain ⟨M, k1, k2, k3, k4⟩ := hD L h1 h4
  exact within_trans h1 h2 h3 ⟨M, k1, k2, k3, fun p hp => hp.elim (fun hp => kray_mono k1 (h4 p hp)) (k4 p)⟩

/-- **Ten rays**: two axes at a right angle, with two wings each: at most eight. -/
theorem ten {a' c' : E} (hG : GramIn K b) (h : Wing K b x u v a c) (h' : Wing K b x u₁ v₁ d e) (ac : Differ a c) (ad : Differ a d) (ae : Differ a e)
    (k : Wing K b y u₂ v₂ f g) (k' : Wing K b y u₃ v₃ a' c') (xy : ⟪x, y⟫_ℝ = 0) : Within K b 8 ({x, u, v, u₁, v₁} ∪ {y, u₂, v₂, u₃, v₃}) := by
  refine within_union (m := 4) (n := 2) (two_wings hG h h' ac ad ae) fun L hL kC => ?_
  obtain ⟨M, m1, m2, m3, m4⟩ := next_axis hG hL k (kC x (by simp)) (differ_kray h.x0 k.ka h.xK) xy
  have kl := k'.leaves hG (hL.trans m1) (m4 y (by simp))
  refine ⟨M, m1, m2, m3, ?_⟩
  rintro _ (rfl | rfl | rfl | rfl | rfl)
  exacts [m4 _ (by simp), m4 _ (by simp), m4 _ (by simp), kl.1, kl.2]

end TwelveUnknown
