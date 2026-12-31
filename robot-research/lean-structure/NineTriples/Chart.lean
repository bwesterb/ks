import NineTriples.Placements

/-! # The symmetric chart (056ao2, section 1)

`std h r` lists the 26 rays, up to factors, in coordinates in which `X = (0,0,1)`, `E = (1,h,r)`, `F = (1,-h,r)`. -/

open scoped InnerProductSpace
open TriangleRules

namespace NineTriples

/-- The coordinates; used with `v = h²`, `T = r²`. -/
noncomputable def tab (v T h r : ℝ) : Fin 26 → E :=
  ![!₂[-2*v*(v + 1), ((v + 1)*(-T + v - 1)) * h, (-2*v) * r],
    !₂[T*(v + 1)*(-T + v - 1), (2*T*v) * h, (-(v + 1)*(-T + v - 1)) * r],
    !₂[-T^2*v^2 - 2*T^2*v - T^2 + 2*T*v^3 + 6*T*v^2 - 2*T*v - 2*T - v^4 + 2*v^2 - 1, (-2*(v + 1)*(-T + v - 1)*(T + v + 1)) * h, (-(v + 1)*(T^2*v + T^2 - 2*T*v^2 + 2*T + v^3 + 3*v^2 - v + 1)) * r],
    !₂[2*T*v, (T*v - T - v^2 - 2*v - 1) * h, (-2*v) * r],
    !₂[-2*T*v, (T*v - T - v^2 - 2*v - 1) * h, (2*v) * r],
    !₂[1, (0) * h, (1) * r],
    !₂[2*v*(v + 1), ((v + 1)*(-T + v - 1)) * h, (2*v) * r],
    !₂[T*(v + 1)*(-T + v - 1), (-2*T*v) * h, (-(v + 1)*(-T + v - 1)) * r],
    !₂[-T^2*v^2 - 2*T^2*v - T^2 + 2*T*v^3 + 6*T*v^2 - 2*T*v - 2*T - v^4 + 2*v^2 - 1, (2*(v + 1)*(-T + v - 1)*(T + v + 1)) * h, (-(v + 1)*(T^2*v + T^2 - 2*T*v^2 + 2*T + v^3 + 3*v^2 - v + 1)) * r],
    !₂[v*(-T + v + 1), (T + v + 1) * h, (2*v) * r],
    !₂[-v - 1, (0) * h, (-1) * r],
    !₂[v*(-T + v + 1), (-T - v - 1) * h, (2*v) * r],
    !₂[T, (0) * h, (-1) * r],
    !₂[1, (1) * h, (1) * r],
    !₂[1, (-1) * h, (1) * r],
    !₂[-2*T*v*(-T + v + 1), (-2*T*(T + v + 1)) * h, ((v + 1)*(T^2 - 2*T*v + 2*T + v^2 + 2*v + 1)) * r],
    !₂[-T, (0) * h, (v + 1) * r],
    !₂[-2*T*v*(-T + v + 1), (2*T*(T + v + 1)) * h, ((v + 1)*(T^2 - 2*T*v + 2*T + v^2 + 2*v + 1)) * r],
    !₂[-T, (-T) * h, (v + 1) * r],
    !₂[-T, (T) * h, (v + 1) * r],
    !₂[-T - v - 1, (-T + v + 1) * h, (0) * r],
    !₂[0, (-1) * h, (0) * r],
    !₂[T + v + 1, (-T + v + 1) * h, (0) * r],
    !₂[-v, (1) * h, (0) * r],
    !₂[v, (1) * h, (0) * r],
    !₂[0, (0) * h, (1) * r]]

noncomputable def std (h r : ℝ) : Fin 26 → E := tab (h ^ 2) (r ^ 2) h r

/-- The cross product. -/
noncomputable def cr (u v : E) : E := !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma ext3 {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

lemma ip_zero_comm {u v : E} (h : ⟪u, v⟫_ℝ = 0) : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

lemma Par.symm {u v : E} (h : Par u v) : Par v u := by
  obtain ⟨r, r0, rfl⟩ := h
  exact ⟨r⁻¹, inv_ne_zero r0, by rw [smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
lemma Par.trans {u v w : E} (h : Par u v) (h' : Par v w) : Par u w := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := h'
  exact ⟨r * s, mul_ne_zero r0 s0, by rw [smul_smul]⟩
lemma Par.map (g : E ≃ₗᵢ[ℝ] E) {u v : E} (h : Par u v) : Par (g u) (g v) := by
  obtain ⟨r, r0, rfl⟩ := h; exact ⟨r, r0, by rw [map_smul]⟩
lemma Par.orth {u v u' v' : E} (h : Par u u') (h' : Par v v') : ⟪u, v⟫_ℝ = 0 ↔ ⟪u', v'⟫_ℝ = 0 := by
  obtain ⟨r, r0, rfl⟩ := h
  obtain ⟨s, s0, rfl⟩ := h'
  simp [inner_smul_left, inner_smul_right, r0, s0]

/-- A vector orthogonal to `s` and `t` is parallel to their cross product, if that is not 0. -/
lemma par_cr {s t z : E} (h1 : ⟪s, z⟫_ℝ = 0) (h2 : ⟪t, z⟫_ℝ = 0) (z0 : z ≠ 0) (c0 : cr s t ≠ 0) : Par z (cr s t) := by
  rw [ip_coord] at h1 h2
  have e0 : (cr s t) 1 * z 2 = (cr s t) 2 * z 1 := by simp [cr]; linear_combination t 0 * h1 - s 0 * h2
  have e1 : (cr s t) 2 * z 0 = (cr s t) 0 * z 2 := by simp [cr]; linear_combination t 1 * h1 - s 1 * h2
  have e2 : (cr s t) 0 * z 1 = (cr s t) 1 * z 0 := by simp [cr]; linear_combination t 2 * h1 - s 2 * h2
  generalize cr s t = w at *
  have par : ∀ i, w i ≠ 0 → Par z w := fun i hi => by
    have e : z = (z i / w i) • w := by
      apply ext3 <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
        field_simp <;> linarith
    exact ⟨_, fun h => z0 (by rw [e, h, zero_smul]), e⟩
  by_contra hn
  exact c0 (ext3 (by by_contra h; exact hn (par 0 h)) (by by_contra h; exact hn (par 1 h)) (by by_contra h; exact hn (par 2 h)))

/-- One step of the construction: `s × t = c u`. -/
lemma step {a b z s t u : E} {c : ℝ} (c0 : c ≠ 0) (ha : Par a s) (hb : Par b t) (h1 : ⟪a, z⟫_ℝ = 0) (h2 : ⟪b, z⟫_ℝ = 0) (z0 : z ≠ 0) (u0 : u ≠ 0)
    (e0 : s 1 * t 2 - s 2 * t 1 = c * u 0) (e1 : s 2 * t 0 - s 0 * t 2 = c * u 1) (e2 : s 0 * t 1 - s 1 * t 0 = c * u 2) : Par z u := by
  have e : cr s t = c • u := ext3 (by simpa [cr] using e0) (by simpa [cr] using e1) (by simpa [cr] using e2)
  have rz : Par z z := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have := par_cr ((ha.orth rz).1 h1) ((hb.orth rz).1 h2) z0 (by rw [e]; exact smul_ne_zero c0 u0)
  exact this.trans ⟨c, c0, e⟩

/-- What the chart uses: everything except the middle triple (positions 3, 4), and five pairs of different lines. -/
structure Outer (p : Fin 26 → E) : Prop where
  ne_zero : ∀ i, p i ≠ 0
  orth : ∀ a b, G26.Adj a b → (a ≠ 3 ∧ a ≠ 4) → (b ≠ 3 ∧ b ≠ 4) → ⟪p a, p b⟫_ℝ = 0
  dX : ¬Par (p 5) (p 25)
  DX : ¬Par (p 12) (p 25)
  EH : ¬Par (p 13) (p 21)
  FH : ¬Par (p 14) (p 21)
  EF : ¬Par (p 13) (p 14)

lemma std_ne {h r : ℝ} (h0 : h ≠ 0) (r0 : r ≠ 0) : ∀ i, std h r i ≠ 0 := by
  have v0 : 0 < h ^ 2 := by positivity
  have T0 : 0 < r ^ 2 := by positivity
  generalize hv : h ^ 2 = v at v0
  generalize hT : r ^ 2 = T at T0
  have k : ∀ {u : E} (i : Fin 3), u i ≠ 0 → u ≠ 0 := fun i hi e => hi (by rw [e]; rfl)
  have p1 : 0 < T ^ 2 * v + T ^ 2 - 2 * T * v ^ 2 + 2 * T + v ^ 3 + 3 * v ^ 2 - v + 1 := by
    have : 0 ≤ (1 + v) * (T + (1 - v)) ^ 2 := by positivity
    nlinarith [sq_nonneg v]
  have p2 : 0 < T ^ 2 - 2 * T * v + 2 * T + v ^ 2 + 2 * v + 1 := by nlinarith [sq_nonneg (T - v)]
  intro i
  unfold std
  rw [hv, hT]
  fin_cases i <;> simp only [tab, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact k 0 (by simp; exact ⟨v0.ne', fun e => by linarith⟩)
  · exact k 1 (by simp; exact ⟨⟨T0.ne', v0.ne'⟩, h0⟩)
  · exact k 2 (by simp; exact ⟨⟨fun e => by linarith, p1.ne'⟩, r0⟩)
  · exact k 0 (by simp; exact ⟨T0.ne', v0.ne'⟩)
  · exact k 0 (by simp; exact ⟨T0.ne', v0.ne'⟩)
  · exact k 0 (by simp)
  · exact k 0 (by simp; exact ⟨v0.ne', fun e => by linarith⟩)
  · exact k 1 (by simp; exact ⟨⟨T0.ne', v0.ne'⟩, h0⟩)
  · exact k 2 (by simp; exact ⟨⟨fun e => by linarith, p1.ne'⟩, r0⟩)
  · exact k 2 (by simp; exact ⟨v0.ne', r0⟩)
  · exact k 2 (by simp; exact r0)
  · exact k 2 (by simp; exact ⟨v0.ne', r0⟩)
  · exact k 0 (by simp; exact T0.ne')
  · exact k 0 (by simp)
  · exact k 0 (by simp)
  · exact k 2 (by simp; exact ⟨⟨by positivity, p2.ne'⟩, r0⟩)
  · exact k 0 (by simp; exact T0.ne')
  · exact k 2 (by simp; exact ⟨⟨by positivity, p2.ne'⟩, r0⟩)
  · exact k 0 (by simp; exact T0.ne')
  · exact k 0 (by simp; exact T0.ne')
  · exact k 0 (by simp; intro e; linarith)
  · exact k 1 (by simp; exact h0)
  · exact k 0 (by simp; positivity)
  · exact k 0 (by simp; exact v0.ne')
  · exact k 0 (by simp; exact v0.ne')
  · exact k 2 (by simp; exact r0)

/-- Comparing coordinates of a cross product. -/
macro "cross" : tactic => `(tactic| (simp [std, tab]; try (field_simp; try ring)))

set_option maxHeartbeats 1000000 in
/-- **The chart**, when `X` is vertical and `H_B = H_D` is the second axis. -/
theorem Outer.chart {p : Fin 26 → E} (H : Outer p) (x0 : p 25 0 = 0) (x1 : p 25 1 = 0) (y0 : p 21 0 = 0) (y2 : p 21 2 = 0) :
    ∃ h r : ℝ, h ≠ 0 ∧ r ≠ 0 ∧ ∀ i, i ≠ 3 → i ≠ 4 → Par (p i) (std h r i) := by
  have o : ∀ a b, G26.Adj a b → (a ≠ 3 ∧ a ≠ 4) → (b ≠ 3 ∧ b ≠ 4) → p a 0 * p b 0 + p a 1 * p b 1 + p a 2 * p b 2 = 0 :=
    fun a b h h1 h2 => by rw [← ip_coord]; exact H.orth a b h h1 h2
  have nz : ∀ i, p i 0 = 0 → p i 1 = 0 → p i 2 = 0 → False := fun i a b c => H.ne_zero i (ext3 a b c)
  have x2 : p 25 2 ≠ 0 := fun h => nz 25 x0 x1 h
  have y1 : p 21 1 ≠ 0 := fun h => nz 21 y0 h y2
  -- rays perpendicular to the second axis
  have flat : ∀ i, G26.Adj 21 i → (i ≠ 3 ∧ i ≠ 4) → p i 1 = 0 := fun i h h' => by
    have := o 21 i h (by decide) h'
    rw [y0, y2] at this
    simpa [y1] using this
  have B1 := flat 10 (by decide) (by decide)
  have D1 := flat 12 (by decide) (by decide)
  have d1 := flat 5 (by decide) (by decide)
  have parX : ∀ i, p i 0 = 0 → p i 1 = 0 → Par (p i) (p 25) := fun i a b => by
    have c : p i 2 ≠ 0 := fun h => nz i a b h
    exact ⟨p i 2 / p 25 2, div_ne_zero c x2, ext3 (by simp [a, x0]) (by simp [b, x1]) (by simp; field_simp)⟩
  have parY : ∀ i, p i 0 = 0 → p i 2 = 0 → Par (p i) (p 21) := fun i a b => by
    have c : p i 1 ≠ 0 := fun h => nz i a h b
    exact ⟨p i 1 / p 21 1, div_ne_zero c y1, ext3 (by simp [a, y0]) (by simp; field_simp) (by simp [b, y2])⟩
  have d0 : p 5 0 ≠ 0 := fun h => H.dX (parX 5 h d1)
  have D0 : p 12 0 ≠ 0 := fun h => H.DX (parX 12 h D1)
  have dD := o 5 12 (by decide) (by decide) (by decide)
  rw [d1, zero_mul, add_zero] at dD
  have d2 : p 5 2 ≠ 0 := fun h => by rw [h, zero_mul, add_zero] at dD; exact mul_ne_zero d0 D0 dD
  obtain ⟨r, hr⟩ : ∃ r, r = p 5 2 / p 5 0 := ⟨_, rfl⟩
  have r0 : r ≠ 0 := by rw [hr]; exact div_ne_zero d2 d0
  have dr : p 5 2 = r * p 5 0 := by rw [hr]; field_simp
  have D2 : p 12 2 ≠ 0 := fun h => by rw [h, mul_zero, add_zero] at dD; exact mul_ne_zero d0 D0 dD
  -- `E` and `F`
  have EF : ∀ i, G26.Adj 12 i → (i ≠ 3 ∧ i ≠ 4) → ¬Par (p i) (p 21) → p i 0 ≠ 0 ∧ p i 2 = r * p i 0 := by
    intro i h h' hn
    have e := o 12 i h (by decide) h'
    rw [D1, zero_mul, add_zero] at e
    rw [dr] at dD
    have e' : p i 2 = r * p i 0 := by
      have : p 12 2 * p 5 0 * (p i 2 - r * p i 0) = 0 := by linear_combination p 5 0 * e - p i 0 * dD
      have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero D2 d0)
      linarith
    exact ⟨fun h0 => hn (parY i h0 (by rw [e', h0, mul_zero])), e'⟩
  obtain ⟨E0, E2⟩ := EF 13 (by decide) (by decide) H.EH
  obtain ⟨F0, F2⟩ := EF 14 (by decide) (by decide) H.FH
  obtain ⟨h, hh⟩ : ∃ h, h = p 13 1 / p 13 0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = p 14 1 / p 14 0 := ⟨_, rfl⟩
  have E1 : p 13 1 = h * p 13 0 := by rw [hh]; field_simp
  have F1 : p 14 1 = k * p 14 0 := by rw [hk]; field_simp
  -- the mates, before `k = -h` is known
  have bar : ∀ (e he be : Fin 26) (h : ℝ), p e 0 ≠ 0 → p e 1 = h * p e 0 → p e 2 = r * p e 0 → ⟪p 25, p he⟫_ℝ = 0 → ⟪p e, p he⟫_ℝ = 0 →
      ⟪p e, p be⟫_ℝ = 0 → ⟪p he, p be⟫_ℝ = 0 → ∃ c : ℝ, c ≠ 0 ∧ p be 0 = -r * c ∧ p be 2 = (1 + h ^ 2) * c := by
    intro e he be h h0 h1 h2 a1 a2 a3 a4
    have qe : Par (p e) !₂[1, h, r] := ⟨p e 0, h0, ext3 (by simp) (by simp [h1]; ring) (by simp [h2]; ring)⟩
    have qX : Par (p 25) !₂[0, 0, 1] := ⟨p 25 2, x2, ext3 (by simp [x0]) (by simp [x1]) (by simp)⟩
    have qh : Par (p he) !₂[-h, 1, 0] := step (c := 1) one_ne_zero qX qe a1 a2 (H.ne_zero he)
      (fun e => by have := congrFun (congrArg WithLp.ofLp e) 1; simp at this) (by simp) (by simp) (by simp)
    obtain ⟨c, c0, hc⟩ : Par (p be) !₂[-r, -(h * r), 1 + h ^ 2] := step (c := 1) one_ne_zero qe qh a3 a4 (H.ne_zero be)
      (fun e => r0 (by have := congrFun (congrArg WithLp.ofLp e) 0; simpa using this)) (by simp) (by simp; ring) (by simp; ring)
    exact ⟨c, c0, by rw [hc]; simp; ring, by rw [hc]; simp; ring⟩
  obtain ⟨c, c0, e0, e2⟩ := bar 13 23 18 h E0 E1 E2 (H.orth _ _ (by decide) (by decide) (by decide)) (H.orth _ _ (by decide) (by decide) (by decide))
    (H.orth _ _ (by decide) (by decide) (by decide)) (H.orth _ _ (by decide) (by decide) (by decide))
  obtain ⟨c', c0', f0, f2⟩ := bar 14 24 19 k F0 F1 F2 (H.orth _ _ (by decide) (by decide) (by decide)) (H.orth _ _ (by decide) (by decide) (by decide))
    (H.orth _ _ (by decide) (by decide) (by decide)) (H.orth _ _ (by decide) (by decide) (by decide))
  have be := o 10 18 (by decide) (by decide) (by decide)
  have bf := o 10 19 (by decide) (by decide) (by decide)
  rw [B1, zero_mul, add_zero, e0, e2] at be
  rw [B1, zero_mul, add_zero, f0, f2] at bf
  have be' : p 10 0 * r = p 10 2 * (1 + h ^ 2) := mul_right_cancel₀ c0 (by linear_combination -be)
  have bf' : p 10 0 * r = p 10 2 * (1 + k ^ 2) := mul_right_cancel₀ c0' (by linear_combination -bf)
  have B2 : p 10 2 ≠ 0 := fun h => by
    rw [h, zero_mul] at be'
    exact nz 10 ((mul_eq_zero.1 be').resolve_right r0) B1 h
  have sq : (k - h) * (k + h) = 0 := by
    have : p 10 2 * ((k - h) * (k + h)) = 0 := by linear_combination be' - bf'
    exact (mul_eq_zero.1 this).resolve_left B2
  have kh : k ≠ h := fun e => H.EF ⟨p 13 0 / p 14 0, div_ne_zero E0 F0, ext3 (by simp; field_simp) (by simp [E1, F1, e]; field_simp)
    (by simp [E2, F2]; field_simp)⟩
  have kh' : k = -h := by
    have := (mul_eq_zero.1 sq).resolve_left (sub_ne_zero.2 kh); linarith
  have h0 : h ≠ 0 := fun e => kh (by rw [kh', e, neg_zero])
  refine ⟨h, r, h0, r0, ?_⟩
  have n := std_ne h0 r0
  have q25 : Par (p 25) (std h r 25) := ⟨p 25 2 / r, div_ne_zero x2 r0, ext3 (by simp [std, tab, x0]) (by simp [std, tab, x1]) (by simp [std, tab]; field_simp)⟩
  have q21 : Par (p 21) (std h r 21) := ⟨-p 21 1 / h, div_ne_zero (neg_ne_zero.2 y1) h0, ext3 (by simp [std, tab, y0]) (by simp [std, tab]; field_simp) (by simp [std, tab, y2])⟩
  have q5 : Par (p 5) (std h r 5) := ⟨p 5 0, d0, ext3 (by simp [std, tab]) (by simp [std, tab, d1]) (by simp [std, tab, dr]; ring)⟩
  have q13 : Par (p 13) (std h r 13) := ⟨p 13 0, E0, ext3 (by simp [std, tab]) (by simp [std, tab, E1]; ring) (by simp [std, tab, E2]; ring)⟩
  have q14 : Par (p 14) (std h r 14) := ⟨p 14 0, F0, ext3 (by simp [std, tab]) (by simp [std, tab, F1, kh']; ring) (by simp [std, tab, F2]; ring)⟩
  have q23 : Par (p 23) (std h r 23) := step (c := h * r * (1/h^2)) (by positivity) q25 q13 (H.orth 25 23 (by decide) (by decide) (by decide)) (H.orth 13 23 (by decide) (by decide) (by decide)) (H.ne_zero 23) (n 23) (by cross) (by cross) (by cross)
  have q24 : Par (p 24) (std h r 24) := step (c := h * r * (1/h^2)) (by positivity) q25 q14 (H.orth 25 24 (by decide) (by decide) (by decide)) (H.orth 14 24 (by decide) (by decide) (by decide)) (H.ne_zero 24) (n 24) (by cross) (by cross) (by cross)
  have q18 : Par (p 18) (std h r 18) := step (c := h * r * (1/r^2)) (by positivity) q13 q23 (H.orth 13 18 (by decide) (by decide) (by decide)) (H.orth 23 18 (by decide) (by decide) (by decide)) (H.ne_zero 18) (n 18) (by cross) (by cross) (by cross)
  have q19 : Par (p 19) (std h r 19) := step (c := h * r * (1/r^2)) (by positivity) q14 q24 (H.orth 14 19 (by decide) (by decide) (by decide)) (H.orth 24 19 (by decide) (by decide) (by decide)) (H.ne_zero 19) (n 19) (by cross) (by cross) (by cross)
  have q12 : Par (p 12) (std h r 12) := step (c := h * r * (2/r^2)) (by positivity) q13 q14 (H.orth 13 12 (by decide) (by decide) (by decide)) (H.orth 14 12 (by decide) (by decide) (by decide)) (H.ne_zero 12) (n 12) (by cross) (by cross) (by cross)
  have q9 : Par (p 9) (std h r 9) := step (c := h * r * (1/h^2)) (by positivity) q18 q14 (H.orth 18 9 (by decide) (by decide) (by decide)) (H.orth 14 9 (by decide) (by decide) (by decide)) (H.ne_zero 9) (n 9) (by cross) (by cross) (by cross)
  have q10 : Par (p 10) (std h r 10) := step (c := h * r * (2*r^2)) (by positivity) q18 q19 (H.orth 18 10 (by decide) (by decide) (by decide)) (H.orth 19 10 (by decide) (by decide) (by decide)) (H.ne_zero 10) (n 10) (by cross) (by cross) (by cross)
  have q11 : Par (p 11) (std h r 11) := step (c := h * r * (1/h^2)) (by positivity) q13 q19 (H.orth 13 11 (by decide) (by decide) (by decide)) (H.orth 19 11 (by decide) (by decide) (by decide)) (H.ne_zero 11) (n 11) (by cross) (by cross) (by cross)
  have q20 : Par (p 20) (std h r 20) := step (c := h * r * (1)) (by positivity) q25 q9 (H.orth 25 20 (by decide) (by decide) (by decide)) (H.orth 9 20 (by decide) (by decide) (by decide)) (H.ne_zero 20) (n 20) (by cross) (by cross) (by cross)
  have q22 : Par (p 22) (std h r 22) := step (c := h * r * (1)) (by positivity) q25 q11 (H.orth 25 22 (by decide) (by decide) (by decide)) (H.orth 11 22 (by decide) (by decide) (by decide)) (H.ne_zero 22) (n 22) (by cross) (by cross) (by cross)
  have q15 : Par (p 15) (std h r 15) := step (c := h * r * (1/r^2)) (by positivity) q9 q20 (H.orth 9 15 (by decide) (by decide) (by decide)) (H.orth 20 15 (by decide) (by decide) (by decide)) (H.ne_zero 15) (n 15) (by cross) (by cross) (by cross)
  have q16 : Par (p 16) (std h r 16) := step (c := h * r * (1/r^2)) (by positivity) q10 q21 (H.orth 10 16 (by decide) (by decide) (by decide)) (H.orth 21 16 (by decide) (by decide) (by decide)) (H.ne_zero 16) (n 16) (by cross) (by cross) (by cross)
  have q17 : Par (p 17) (std h r 17) := step (c := h * r * (1/r^2)) (by positivity) q11 q22 (H.orth 11 17 (by decide) (by decide) (by decide)) (H.orth 22 17 (by decide) (by decide) (by decide)) (H.ne_zero 17) (n 17) (by cross) (by cross) (by cross)
  have q0 : Par (p 0) (std h r 0) := step (c := h * r * (r^2*(r^2 + h^2 + 1)/h^2)) (by positivity) q15 q16 (H.orth 15 0 (by decide) (by decide) (by decide)) (H.orth 16 0 (by decide) (by decide) (by decide)) (H.ne_zero 0) (n 0) (by cross) (by cross) (by cross)
  have q6 : Par (p 6) (std h r 6) := step (c := h * r * (r^2*(r^2 + h^2 + 1)/h^2)) (by positivity) q17 q16 (H.orth 17 6 (by decide) (by decide) (by decide)) (H.orth 16 6 (by decide) (by decide) (by decide)) (H.ne_zero 6) (n 6) (by cross) (by cross) (by cross)
  have q1 : Par (p 1) (std h r 1) := step (c := h * r * (1/r^2)) (by positivity) q0 q5 (H.orth 0 1 (by decide) (by decide) (by decide)) (H.orth 5 1 (by decide) (by decide) (by decide)) (H.ne_zero 1) (n 1) (by cross) (by cross) (by cross)
  have q7 : Par (p 7) (std h r 7) := step (c := h * r * (1/r^2)) (by positivity) q6 q5 (H.orth 6 7 (by decide) (by decide) (by decide)) (H.orth 5 7 (by decide) (by decide) (by decide)) (H.ne_zero 7) (n 7) (by cross) (by cross) (by cross)
  have q2 : Par (p 2) (std h r 2) := step (c := h * r * (1)) (by positivity) q0 q1 (H.orth 0 2 (by decide) (by decide) (by decide)) (H.orth 1 2 (by decide) (by decide) (by decide)) (H.ne_zero 2) (n 2) (by cross) (by cross) (by cross)
  have q8 : Par (p 8) (std h r 8) := step (c := h * r * (1)) (by positivity) q6 q7 (H.orth 6 8 (by decide) (by decide) (by decide)) (H.orth 7 8 (by decide) (by decide) (by decide)) (H.ne_zero 8) (n 8) (by cross) (by cross) (by cross)
  intro i h3 h4
  fin_cases i
  exacts [q0, q1, q2, absurd rfl h3, absurd rfl h4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25]

end NineTriples
