import FirstTypes.OneEnd

/-! # Type 0, two-star tests (064ze, sections 1, 2, 4): `R(A,B,C)`, `R(B,A,D)`, `R(C,A,D)` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools

namespace FirstTypes

/-- The coordinates of 064ze, section 1. -/
def Zero (b c e f : ℝ) : Prop := ∃ (V : Type) (y : V → E) (F : Finset (Finset V)) (t₀ : Finset V) (z : Fin 5 → V) (ax : Fin 3 → V), Five y F t₀ single z ax ∧
  y (z 0) = !₂[1, 0, 0] ∧ y (z 1) = !₂[1, b, 0] ∧ y (z 2) = !₂[1, 0, c] ∧ y (z 3) = !₂[1, b, c] ∧ y (z 4) = !₂[1, e, f]

theorem Zero.swap {b c e f : ℝ} (h : Zero b c e f) : Zero c b f e := by
  obtain ⟨V, y, F, t₀, z, ax, k, h0, h1, h2, h3, h4⟩ := h
  let y' : V → E := fun v => !₂[y v 0, y v 2, y v 1]
  have s : Same y y' (fun _ => 1) := ⟨fun _ => one_ne_zero, fun v w => by rw [inner_eq, inner_eq]; simp [y']; ring⟩
  have k' := (k.same s).perm (pat' := single) (σ := ![0, 2, 1, 3, 4]) (τ := ![0, 2, 1]) (by decide) (by decide) (by decide) (by decide)
  refine ⟨V, y', F, t₀, _, _, k', ?_, ?_, ?_, ?_, ?_⟩
  · change y' (z 0) = _; simp [y', h0]
  · change y' (z 2) = _; simp [y', h2]
  · change y' (z 1) = _; simp [y', h1]
  · change y' (z 3) = _; simp [y', h3]
  · change y' (z 4) = _; simp [y', h4]

/-- `e = b` and `f = c` are type 1. -/
theorem Zero.ne {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) : e ≠ b ∧ f ≠ c ∧ 2 ≤ b * c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨V, y, F, t₀, z, ax, k, h0, h1, h2, h3, h4⟩ := h
    have k' := k.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
    exact One.false (b := e) (c := c) (d := f) (e := e) ⟨V, y, F, t₀, _, _, k', h0, h1, h2, h4, h3⟩ hb hc
  · rintro rfl
    obtain ⟨V, y, F, t₀, z, ax, k, h0, h1, h2, h3, h4⟩ := h
    exact One.false ⟨V, y, F, t₀, z, ax, k, h0, h1, h2, h3, h4⟩ hb hc
  · obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, -⟩ := h
    obtain ⟨t, t0, tt, -⟩ := axes k hb hc y0 y1 y2
    refine le_of_mul_le_mul_right ?_ t0; have := sq_nonneg (t - 1); linarith

/-- **Test A, B.** -/
theorem Zero.ab {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (f0 : f ≠ 0) (P L : ℝ) (P0 : 0 ≤ P) (L0 : 0 ≤ L) (PL : P * L < 1) (h1 : b ≤ (1 + b ^ 2) * L * c) (h2 : b ≤ P * c)
    (h3 : -L * f ^ 2 ≤ e * f) (h4 : e * f ≤ P * f ^ 2) (h5 : -((1 + b ^ 2) * L) * f ^ 2 ≤ (e - b) * f) (h6 : (e - b) * f ≤ P * f ^ 2) : False := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  have H0 : 0 < 1 + b ^ 2 := by positivity
  refine drop_bounds k (m := 0) (n := 1) (by decide) (G := ∅) Set.subsingleton_empty (fun j h => h.elim) (Or.inr ⟨by decide, by decide⟩) (N := !₂[0, 0, 1]) (w₁ := !₂[0, 1, 0]) (w₂ := !₂[-b, 1, 0])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [y0, ip3]; ring) (by rw [y1, ip3]; ring) (by rw [ip3]; norm_num) P L P ((1 + b ^ 2) * L) P0 P0 ?_
    (by rw [ip3, ip3]; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_left PL H0; linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_pos H0 (sub_pos.2 PL); have := mul_nonneg (mul_nonneg P0 L0) (sq_nonneg b); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_left PL H0; linarith)
  rintro a (⟨p, p0, p1, rfl⟩ | ⟨j, h, -⟩)
  · have c2 : 0 < c ^ 2 := by positivity
    have a1 := mul_nonneg L0 c2.le; have a2 := mul_nonneg P0 c2.le; have a3 := mul_pos hb hc
    have a4 := mul_le_mul_of_nonneg_right h1 hc.le; have a5 := mul_le_mul_of_nonneg_right h2 hc.le; have a6 := mul_nonneg (mul_nonneg H0.le L0) c2.le
    fin_cases p
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (z 2)); rw [y2]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (y (z 3)); rw [y3]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (y (z 4)); rw [y4]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using f0, ?_, ?_, ?_, ?_⟩ <;> linarith
  · exact h.elim

/-- **Test C, D** with the axis of `C`; the first column not positive, one lower bound. -/
theorem Zero.cd {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (fc : f ≠ c) (l n : ℝ) (l0 : 0 ≤ l)
    (a : b ≤ l * c) (n1 : (1 + c ^ 2) * b ≤ n * c) (e1 : -n * (f - c) ^ 2 ≤ (1 + c ^ 2) * e * (f - c)) (e2 : (1 + c ^ 2) * e * (f - c) ≤ 0)
    (e3 : -n * (f - c) ^ 2 ≤ ((1 + c ^ 2) * e - b * (1 + c * f)) * (f - c)) (e4 : ((1 + c ^ 2) * e - b * (1 + c * f)) * (f - c) ≤ l * (f - c) ^ 2)
    (nl : n * l < 1 + c ^ 2 + b ^ 2) : False := by
  obtain ⟨V, y, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, -, -, κ, κ0, y7⟩ := axes k hb hc y0 y1 y2
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have N0 : 0 < 1 + c ^ 2 + b ^ 2 := by positivity
  have n0 : 0 < n := (mul_pos_iff_of_pos_right hc).1 (lt_of_lt_of_le (mul_pos J0 hb) n1)
  have bn : b * c ≤ n := le_of_mul_le_mul_right (by linarith : b * c * c ≤ n * c) hc
  refine drop_bounds k (m := 2) (n := 3) (by decide) (G := {2}) Set.subsingleton_singleton (by rintro j rfl; decide) (Or.inl ⟨2, rfl⟩) (N := !₂[-c, 0, 1]) (w₁ := !₂[0, 1 + c ^ 2, 0]) (w₂ := !₂[-b, 1 + c ^ 2, -b * c])
    (fun h => by have := congrArg (fun v : E => v 2) h; simp at this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this; exact J0.ne' this) (fun h => by have := congrArg (fun v : E => v 1) h; simp at this; exact J0.ne' this)
    (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [y2, ip3]; ring) (by rw [y3, ip3]; ring) (by rw [ip3]; have := mul_pos J0 J0; linarith) 0 n l n le_rfl l0 ?_
    (by rw [ip3, ip3]; have := mul_pos J0 J0; linarith) (by rw [ip3, ip3]; have := mul_lt_mul_of_pos_left nl J0; linarith)
    (by rw [ip3, ip3, ip3, ip3]; have := mul_lt_mul_of_pos_left nl (mul_pos (mul_pos J0 J0) J0); linarith) (by rw [ip3, ip3, ip3, ip3]; have := mul_pos (mul_pos (mul_pos J0 J0) J0) N0; linarith)
  have c2 : 0 < c ^ 2 := by positivity
  have nc := mul_pos n0 c2
  have g1 := mul_le_mul_of_nonneg_right n1 hc.le
  have g2 := mul_le_mul_of_nonneg_right a hc.le
  have g3 := mul_le_mul_of_nonneg_right bn c2.le
  have g4 := mul_pos hb hc
  have g5 := mul_pos g4 c2
  have g6 := mul_nonneg l0 c2.le
  rintro a (⟨p, p0, p1, rfl⟩ | ⟨j, hj, rfl⟩)
  · fin_cases p
    · change Bd _ _ _ _ _ _ _ (y (z 0)); rw [y0]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · change Bd _ _ _ _ _ _ _ (y (z 1)); rw [y1]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨by simpa using hc.ne', ?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (p0 rfl).elim
    · exact (p1 rfl).elim
    · change Bd _ _ _ _ _ _ _ (y (z 4)); rw [y4]; unfold Bd; rw [ip3, ip3, ip3]
      refine ⟨fun h => fc (by linarith), ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [Set.mem_singleton_iff.1 hj, y7]; unfold Bd
    simp only [real_inner_smul_left, ip3]
    have κ2 : 0 < κ ^ 2 := by positivity
    have h0 : c * t * -c + 1 * 0 + -t * 1 = -((1 + c ^ 2) * t) := by ring
    have Jt : 0 < (1 + c ^ 2) * t := by positivity
    have g1 : 1 ≤ b * c * t := by rw [tt]; have := sq_nonneg t; linarith
    have g2 := mul_le_mul_of_nonneg_right bn t0.le
    have W : 0 < κ ^ 2 * ((1 + c ^ 2) ^ 2 * t) := by positivity
    have g3 := mul_le_mul_of_nonneg_left (g1.trans g2) W.le
    have g4 := mul_nonneg l0 (sq_nonneg (κ * ((1 + c ^ 2) * t)))
    refine ⟨mul_ne_zero κ0 (by rw [h0]; exact neg_ne_zero.2 Jt.ne'), ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Facts for `b ≤ c`. -/
theorem base_facts {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (two : 2 ≤ b * c) (bc : b ≤ c) : 2 ≤ c ^ 2 ∧ b ^ 2 ≤ c ^ 2 ∧ 4 ≤ b ^ 2 * c ^ 2 :=
  ⟨by have := mul_le_mul_of_nonneg_right bc hc.le; linarith, pow_le_pow_left₀ hb.le bc 2, by have := mul_le_mul two two (by norm_num) (mul_pos hb hc).le; linarith⟩

/-- **064ze, section 2**: `0 ≤ e < b`. -/
theorem Zero.between {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (e0 : 0 ≤ e) (eb : e < b) : False := by
  obtain ⟨-, fc, two⟩ := h.ne hb hc
  obtain ⟨cc, bb, b4⟩ := base_facts hb hc two bc
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have ec := mul_nonneg e0 hc.le
  have be := mul_pos hb (sub_pos.2 eb)
  have w : b / c * c = b := div_mul_cancel₀ _ hc.ne'
  have Jw : (1 + c ^ 2) * b / c * c = (1 + c ^ 2) * b := div_mul_cancel₀ _ hc.ne'
  rcases le_or_gt f 0 with f0 | f0
  · have g : 0 < c - f := by linarith
    have nf := mul_nonneg hb.le (neg_nonneg.2 f0)
    have sq : ∀ r : ℝ, r / c * (f - c) ^ 2 = r * (c - f) / c * (c - f) := fun r => by field_simp; ring
    have mu : ∀ r s : ℝ, r ≤ s → r * (c - f) ≤ s * (c - f) := fun r s h => mul_le_mul_of_nonneg_right h g.le
    refine h.cd hb hc fc (b / c) ((1 + c ^ 2) * b / c) (by positivity) w.ge Jw.ge ?_ ?_ ?_ ?_ ?_
    · have := mu ((1 + c ^ 2) * e) ((1 + c ^ 2) * b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_nonneg J0.le nf; have := mul_pos J0 (mul_pos hc (sub_pos.2 eb)); linarith)
      rw [neg_mul, sq]; linarith
    · have := mul_nonneg (mul_nonneg J0.le e0) g.le; linarith
    · have := mu ((1 + c ^ 2) * e - b * (1 + c * f)) ((1 + c ^ 2) * b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_pos J0 (mul_pos hc (sub_pos.2 eb)); have := mul_pos hb hc; linarith)
      rw [neg_mul, sq]; linarith
    · have := mu (-((1 + c ^ 2) * e - b * (1 + c * f))) (b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_nonneg J0.le nf; have := mul_nonneg J0.le ec; linarith)
      rw [sq]; linarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; have := mul_pos c2 c2; linarith
  -- `f > 0`: failure of the test A, B
  have fail : (1 + b ^ 2) * f * c ≤ b * e ∨ (1 + b ^ 2) * f * c ≤ b * (b - e) ∨ (1 + b ^ 2) * f ^ 2 ≤ e * (b - e) := by
    by_contra n; push Not at n
    obtain ⟨n1, n2, n3⟩ := n
    have eb' : 0 < b - e := by linarith
    have q1 : e / f * f ^ 2 = e * f := by field_simp
    have q2 : (1 + b ^ 2) * (b / ((1 + b ^ 2) * c)) * c = b := by field_simp
    have q3 : (1 + b ^ 2) * ((b - e) / ((1 + b ^ 2) * f)) * f ^ 2 = (b - e) * f := by field_simp
    have L0 : 0 ≤ max (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f)) := le_max_of_le_left (by positivity)
    have f2 : 0 < f ^ 2 := by positivity
    have ef := mul_nonneg e0 f0.le
    refine h.ab hb hc f0.ne' (max (b / c) (e / f)) (max (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))) (le_max_of_le_left (by positivity)) L0 ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rcases max_choice (b / c) (e / f) with q | q <;> rcases max_choice (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f)) with q' | q' <;> rw [q, q', div_mul_div_comm, div_lt_one (by positivity)]
      · have := mul_pos b2 c2; linarith
      · linarith
      · linarith
      · linarith
    · have := mul_le_mul_of_nonneg_left (le_max_left (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))) (mul_pos H0 hc).le; linarith
    · have := mul_le_mul_of_nonneg_right (le_max_left (b / c) (e / f)) hc.le; linarith
    · have := mul_nonneg L0 f2.le; linarith
    · have := mul_le_mul_of_nonneg_right (le_max_right (b / c) (e / f)) f2.le; linarith
    · have := mul_le_mul_of_nonneg_left (le_max_right (b / ((1 + b ^ 2) * c)) ((b - e) / ((1 + b ^ 2) * f))) (mul_pos H0 f2).le; linarith
    · have := mul_le_mul_of_nonneg_right (le_max_right (b / c) (e / f)) f2.le; have := mul_pos eb' f0; linarith
  have b2H : 2 * b ≤ 1 + b ^ 2 := by have := sq_nonneg (b - 1); linarith
  have half : 2 * f ≤ 1 := by
    have key : ∀ r : ℝ, r ≤ b → (1 + b ^ 2) * f * c ≤ b * r → 2 * f ≤ 1 := fun r hr h => by
      have a1 := mul_le_mul_of_nonneg_left (hr.trans bc) hb.le
      have a2 : (1 + b ^ 2) * f ≤ b := le_of_mul_le_mul_right (by linarith) hc
      refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2) * (2 * f) ≤ (1 + b ^ 2) * 1) H0; linarith
    rcases fail with h | h | h
    · exact key e eb.le h
    · exact key (b - e) (by linarith) h
    · have a1 : 4 * (e * (b - e)) ≤ b ^ 2 := by have := sq_nonneg (b - 2 * e); linarith
      have a2 : (2 * f) ^ 2 ≤ 1 := by refine le_of_mul_le_mul_left (?_ : (1 + b ^ 2) * (2 * f) ^ 2 ≤ (1 + b ^ 2) * 1) H0; linarith
      by_contra n; have := pow_lt_pow_left₀ (not_le.1 n) zero_le_one two_ne_zero; linarith
  have c14 : 5 / 4 < c := by by_contra n; have := pow_le_pow_left₀ hc.le (not_lt.1 n) 2; linarith
  have g : 0 < c - f := by linarith
  rcases le_or_gt (f * b) (e * c) with xy | xy
  · have q : (1 + c ^ 2) * b / (c - f) * (f - c) ^ 2 = (1 + c ^ 2) * b * (c - f) := by field_simp; ring
    refine h.cd hb hc fc (b / c) ((1 + c ^ 2) * b / (c - f)) (by positivity) w.ge ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ g]; have := mul_pos (mul_pos J0 hb) f0; linarith
    · rw [neg_mul, q]; have := mul_pos (mul_pos J0 (sub_pos.2 eb)) g; linarith
    · have := mul_nonneg (mul_nonneg J0.le e0) g.le; linarith
    · rw [neg_mul, q]; have := mul_pos (mul_pos J0 (sub_pos.2 eb)) g; have := mul_pos (mul_pos hb (by positivity : 0 < 1 + c * f)) g; linarith
    · rw [show b / c * (f - c) ^ 2 = b * (c - f) / c * (c - f) by field_simp; ring]
      have := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hc]; have := mul_le_mul_of_nonneg_left xy J0.le; linarith : -((1 + c ^ 2) * e - b * (1 + c * f)) ≤ b * (c - f) / c) g.le
      linarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have a1 : 3 / 5 * c < c - f := by linarith
      have a2 := mul_lt_mul_of_pos_left a1 (mul_pos (by positivity : 0 < 1 + c ^ 2 + b ^ 2) hc)
      have a3 := mul_le_mul_of_nonneg_right bb c2.le
      have a4 := mul_le_mul_of_nonneg_right cc c2.le
      linarith
  have f2 : (1 + b ^ 2) * f * c ≤ b * (b - e) := by
    rcases fail with h | h | h
    · have : 0 ≤ b ^ 2 * (f * c) := by positivity
      have := mul_lt_mul_of_pos_left xy hb
      have : b * (e * c) < b * (f * b) := this
      -- `H f c ≤ b e < b f b / c`
      have a1 := mul_le_mul_of_nonneg_right h hc.le
      have a2 : 0 < f * c ^ 2 := by positivity
      have a3 := mul_le_mul_of_nonneg_right bb f0.le
      have : 0 ≤ b ^ 2 * f * c ^ 2 := by positivity
      linarith
    · exact h
    · have a1 := mul_le_mul_of_nonneg_right xy.le (sub_pos.2 eb).le
      refine le_of_mul_le_mul_right (?_ : _ * f ≤ _ * f) f0
      have := mul_le_mul_of_nonneg_right h hc.le; linarith
  have x1 : f * b + e * c ≤ b * c := by
    have a1 : f * c ≤ b * (b - e) := by have : 0 ≤ b ^ 2 * (f * c) := by positivity
                                        linarith
    have a2 : f * b * c ≤ (b * c - e * c) * c := by
      have := mul_le_mul_of_nonneg_right bb (sub_pos.2 eb).le
      have := mul_le_mul_of_nonneg_left a1 hb.le; linarith
    have := le_of_mul_le_mul_right a2 hc; linarith
  rcases lt_or_ge (c ^ 2) (b ^ 2 * (1 + b ^ 2)) with s | s
  · have g' : 0 < b - e := by linarith
    have q : ∀ r : ℝ, r / b * (e - b) ^ 2 = r * (b - e) / b * (b - e) := fun r => by field_simp; ring
    have mu : ∀ r s : ℝ, r ≤ s → r * (b - e) ≤ s * (b - e) := fun r s h => mul_le_mul_of_nonneg_right h g'.le
    refine h.swap.cd hc hb eb.ne (c / b) ((1 + b ^ 2) * c / b) (by positivity) (div_mul_cancel₀ _ hb.ne').ge (div_mul_cancel₀ _ hb.ne').ge ?_ ?_ ?_ ?_ ?_
    · have := mu ((1 + b ^ 2) * f) ((1 + b ^ 2) * c * (b - e) / b) (by rw [le_div_iff₀ hb]; have := mul_le_mul_of_nonneg_left x1 H0.le; linarith)
      rw [neg_mul, q]; linarith
    · have := mul_nonneg (mul_nonneg H0.le f0.le) g'.le; linarith
    · have := mu ((1 + b ^ 2) * f - c * (1 + b * e)) ((1 + b ^ 2) * c * (b - e) / b) (by rw [le_div_iff₀ hb]; have := mul_le_mul_of_nonneg_left x1 H0.le; have := mul_pos hb hc; have := mul_nonneg b2.le ec; linarith)
      rw [neg_mul, q]; linarith
    · have := mu (-((1 + b ^ 2) * f - c * (1 + b * e))) (c * (b - e) / b) (by rw [le_div_iff₀ hb]; have := mul_lt_mul_of_pos_left xy H0; linarith)
      rw [q]; linarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
  · have q : ∀ r : ℝ, r / c * (f - c) ^ 2 = r * (c - f) / c * (c - f) := fun r => by field_simp; ring
    have q' : b * (1 + c * f) / (c - f) * (f - c) ^ 2 = b * (1 + c * f) * (c - f) := by field_simp; ring
    have mu : ∀ r s : ℝ, r ≤ s → r * (c - f) ≤ s * (c - f) := fun r s h => mul_le_mul_of_nonneg_right h g.le
    have cf := mul_pos hc f0
    refine h.cd hb hc fc (b * (1 + c * f) / (c - f)) ((1 + c ^ 2) * b / c) (by positivity) ?_ Jw.ge ?_ ?_ ?_ ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ g]; have := mul_pos hb f0; have := mul_pos (mul_pos hb hc) cf; linarith
    · have := mu ((1 + c ^ 2) * e) ((1 + c ^ 2) * b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_le_mul_of_nonneg_left x1 J0.le; linarith)
      rw [neg_mul, q]; linarith
    · have := mul_nonneg (mul_nonneg J0.le e0) g.le; linarith
    · have := mu ((1 + c ^ 2) * e - b * (1 + c * f)) ((1 + c ^ 2) * b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_le_mul_of_nonneg_left x1 J0.le; have := mul_pos (mul_pos hb (by positivity : 0 < 1 + c * f)) hc; linarith)
      rw [neg_mul, q]; linarith
    · rw [q']; have := mul_nonneg (mul_nonneg J0.le e0) g.le; linarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have a0 : (1 + b ^ 2) * (c * f) ≤ b ^ 2 := by have := mul_nonneg hb.le e0; linarith
      -- polynomial in `r = b²`, `s = c²`
      refine lt_of_mul_lt_mul_left (?_ : (1 + b ^ 2) * _ < (1 + b ^ 2) * _) H0.le
      have a1 := mul_le_mul_of_nonneg_left a0 (by positivity : 0 ≤ (1 + c ^ 2) * b ^ 2 + (1 + c ^ 2 + b ^ 2))
      have poly : (1 + c ^ 2) * b ^ 2 * (1 + 2 * b ^ 2) < (1 + c ^ 2 + b ^ 2) * (c ^ 2 * (1 + b ^ 2) - b ^ 2) := by
        rename' s => hs
        generalize b ^ 2 = r at *; generalize c ^ 2 = s at *
        have p1 := mul_le_mul_of_nonneg_left hs (mul_pos b2 c2).le
        rcases le_or_gt r 1 with r1 | r1
        · have s4 : 4 ≤ s := by have := mul_le_mul_of_nonneg_right r1 c2.le; linarith
          have := mul_le_mul_of_nonneg_right s4 c2.le
          have := mul_le_mul_of_nonneg_left r1 b2.le
          have : 0 ≤ r * s * (r * r) := by positivity
          linarith
        · have p2 := mul_le_mul hs hs (by positivity) c2.le
          have p3 := mul_le_mul_of_nonneg_left b4 (mul_pos b2 b2).le
          have p4 := mul_lt_mul_of_pos_left r1 b2
          have : 0 < r * r * r := by positivity
          have : 0 < r * r * r * r := by positivity
          linarith
      linarith

/-- **064ze, section 4, `e > b`**: what the two-star tests leave. -/
theorem Zero.right {b c e f : ℝ} (h : Zero b c e f) (hb : 0 < b) (hc : 0 < c) (bc : b ≤ c) (eb : b < e) :
    (1 + c ^ 2) * b ^ 2 ≤ c ^ 2 ∧ ((0 ≤ f ∧ (1 + b ^ 2) * f * c ≤ e * b ∧ 2 * b < e) ∨ (f < 0 ∧ -(c * f) < b * e ∧ c ^ 2 ≤ b * e)) := by
  obtain ⟨-, fc, two⟩ := h.ne hb hc
  obtain ⟨cc, bb, b4⟩ := base_facts hb hc two bc
  have b2 : 0 < b ^ 2 := by positivity
  have c2 : 0 < c ^ 2 := by positivity
  have H0 : 0 < 1 + b ^ 2 := by positivity
  have J0 : 0 < 1 + c ^ 2 := by positivity
  have e0 : 0 < e := by linarith
  have be0 := mul_pos hb e0
  have bbe : b ^ 2 < b * e := by have := mul_lt_mul_of_pos_left eb hb; linarith
  have w : b / c * c = b := div_mul_cancel₀ _ hc.ne'
  have w' : c / b * b = c := div_mul_cancel₀ _ hb.ne'
  -- the test A, C
  have AC : c ^ 2 < (1 + c ^ 2) * b ^ 2 → -(c * f) < b * e → f * b ≤ c * e → c * (c - f) < (1 + c ^ 2) * (b * e) → False := fun q1 q2 q3 q4 => by
    have L0 : 0 ≤ max (-f / e) (max (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))) := le_max_of_le_right (le_max_of_le_left (by positivity))
    have e2 : 0 < e ^ 2 := by positivity
    have m1 := le_max_left (-f / e) (max (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e)))
    have m2 := (le_max_left (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))).trans (le_max_right (-f / e) _)
    have m3 := (le_max_right (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))).trans (le_max_right (-f / e) _)
    have PL : c / b * max (-f / e) (max (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))) < 1 := by
      have : ∀ r, c / b * r < 1 ↔ c * r < b := fun r => by rw [div_mul_eq_mul_div, div_lt_one hb]
      rw [this]
      rcases max_choice (-f / e) (max (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))) with q | q <;> rw [q]
      · rw [← mul_div_assoc, div_lt_iff₀ e0]; linarith
      rcases max_choice (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e)) with q | q <;> rw [q]
      · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
      · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith
    generalize max (-f / e) (max (c / ((1 + c ^ 2) * b)) ((c - f) / ((1 + c ^ 2) * e))) = L at *
    have n1 := (div_le_iff₀ e0).1 m1; have n2 := (div_le_iff₀ (by positivity)).1 m2; have n3 := (div_le_iff₀ (by positivity)).1 m3
    have q5 : f * e ≤ c / b * e ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hb]; have := mul_le_mul_of_nonneg_right q3 e0.le; linarith
    refine h.swap.ab hc hb e0.ne' (c / b) L (by positivity) L0 PL (by linarith) w'.ge (by have := mul_le_mul_of_nonneg_right n1 e0.le; linarith) q5 (by have := mul_le_mul_of_nonneg_right n3 e0.le; linarith) (by have := mul_pos hc e0; linarith)
  have small : (1 + c ^ 2) * b ^ 2 ≤ c ^ 2 → b < 1 ∧ 2 < c := fun q => by
    have b1 : b < 1 := by
      by_contra n; have := pow_le_pow_left₀ zero_le_one (not_lt.1 n) 2
      have := mul_le_mul_of_nonneg_right this J0.le; linarith
    exact ⟨b1, by have := mul_lt_mul_of_pos_right b1 hc; linarith⟩
  rcases le_or_gt 0 f with f0 | f0
  · have f1 : (1 + b ^ 2) * f * c ≤ e * b := by
      rcases f0.eq_or_lt with z | f0
      · rw [← z]; linarith
      by_contra n; have n := not_le.1 n
      have fe := mul_pos f0 e0
      have f2 : 0 < f ^ 2 := by positivity
      refine h.ab hb hc f0.ne' (max (b / c) (e / f)) (b / ((1 + b ^ 2) * c)) (le_max_of_le_left (by positivity)) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rcases max_choice (b / c) (e / f) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
        · have := mul_pos b2 c2; linarith
        · linarith
      · rw [show (1 + b ^ 2) * (b / ((1 + b ^ 2) * c)) * c = b by field_simp]
      · have := mul_le_mul_of_nonneg_right (le_max_left (b / c) (e / f)) hc.le; linarith
      · have : 0 < b / ((1 + b ^ 2) * c) * f ^ 2 := by positivity
        linarith
      · have := mul_le_mul_of_nonneg_right (le_max_right (b / c) (e / f)) f2.le; rw [show e / f * f ^ 2 = e * f by field_simp] at this; exact this
      · have : 0 < (1 + b ^ 2) * (b / ((1 + b ^ 2) * c)) * f ^ 2 := by positivity
        have := mul_pos (sub_pos.2 eb) f0; linarith
      · have := mul_le_mul_of_nonneg_right (le_max_right (b / c) (e / f)) f2.le; rw [show e / f * f ^ 2 = e * f by field_simp] at this
        have := mul_pos hb f0; linarith
    have cf := mul_nonneg hc.le f0
    have f3 : f * b ≤ c * e := by
      have a1 : f * c ≤ e * b := by have := mul_nonneg b2.le cf; linarith
      refine le_of_mul_le_mul_right (?_ : _ * c ≤ _ * c) hc
      have := mul_le_mul_of_nonneg_right a1 hb.le; have := mul_le_mul_of_nonneg_right bb e0.le; linarith
    have L1 : (1 + c ^ 2) * b ^ 2 ≤ c ^ 2 := by
      by_contra n
      refine AC (not_le.1 n) (by linarith) f3 ?_
      have := mul_lt_mul_of_pos_left bbe J0; linarith
    obtain ⟨b1, c3⟩ := small L1
    refine ⟨L1, Or.inl ⟨f0, f1, ?_⟩⟩
    by_contra n; have n := not_lt.1 n
    have f4 : 4 * f < c := by
      have a1 := mul_le_mul_of_nonneg_right n hb.le
      have : 0 ≤ b ^ 2 * (f * c) := mul_nonneg b2.le (mul_nonneg f0 hc.le)
      have b3 : 4 * b ^ 2 ≤ c ^ 2 - b ^ 2 := by have := mul_le_mul_of_nonneg_right (by have := mul_lt_mul_of_pos_left c3 hc; linarith : 4 ≤ c ^ 2) b2.le; linarith
      refine lt_of_mul_lt_mul_right (?_ : 4 * f * c < c * c) hc.le
      -- `f c ≤ 2 b² / H`
      have c4 := mul_le_mul_of_nonneg_right (by have := mul_lt_mul_of_pos_left c3 hc; linarith : 4 ≤ c ^ 2) b2.le
      have a2 : (1 + b ^ 2) * (4 * f * c) ≤ 8 * b ^ 2 := by linarith
      have a3 : 8 * b ^ 2 < (1 + b ^ 2) * (c * c) := by linarith
      exact lt_of_mul_lt_mul_left (a2.trans_lt a3) H0.le
    have g : 0 < c - f := by linarith
    have q : ∀ r : ℝ, r / c * (f - c) ^ 2 = r * (c - f) / c * (c - f) := fun r => by field_simp; ring
    have mu : ∀ r s : ℝ, r ≤ s → r * (c - f) ≤ s * (c - f) := fun r s h => mul_le_mul_of_nonneg_right h g.le
    have E1 : (1 + c ^ 2) * e ≤ 8 / 3 * ((1 + c ^ 2) * b) * (c - f) / c := by
      rw [le_div_iff₀ hc]
      have a1 : 3 * c ≤ 4 * (c - f) := by linarith
      have := mul_le_mul_of_nonneg_left n (mul_pos J0 hc).le
      have := mul_le_mul_of_nonneg_left a1 (mul_pos J0 hb).le; linarith
    refine h.cd hb hc fc (b / c) (8 / 3 * ((1 + c ^ 2) * b) / c) (by positivity) w.ge ?_ ?_ ?_ ?_ ?_ ?_
    · rw [div_mul_cancel₀ _ hc.ne']; have := mul_pos J0 hb; linarith
    · have := mu _ _ E1; rw [neg_mul, q]; linarith
    · have := mul_pos (mul_pos J0 e0) g; linarith
    · have := mu _ _ E1; have := mul_pos (mul_pos hb (by positivity : 0 < 1 + c * f)) g; rw [neg_mul, q]; linarith
    · have := mu (-((1 + c ^ 2) * e - b * (1 + c * f))) (b * (c - f) / c) (by rw [le_div_iff₀ hc]; have := mul_le_mul_of_nonneg_left f3 J0.le; linarith)
      rw [q]; linarith
    · rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
      have : 4 < c ^ 2 := by have := mul_lt_mul_of_pos_left c3 hc; linarith
      have := mul_lt_mul_of_pos_right this c2; have := mul_pos b2 c2; linarith
  · have hf : 0 < -f := by linarith
    have g : 0 < c - f := by linarith
    have cf := mul_pos hc hf
    have bf := mul_pos hb hf
    have f1 : -(c * f) ≤ b * e := by
      by_contra n; have n := not_le.1 n
      have f2 : 0 < f ^ 2 := by have := f0.ne; positivity
      have fe := mul_pos hf e0
      have q1 : e / -f * f ^ 2 = e * -f := by field_simp
      have m1 := le_max_left (e / -f) (b / ((1 + b ^ 2) * c)); have m2 := le_max_right (e / -f) (b / ((1 + b ^ 2) * c))
      have L0 : 0 ≤ max (e / -f) (b / ((1 + b ^ 2) * c)) := le_max_of_le_right (by positivity)
      have t1 := mul_le_mul_of_nonneg_right m1 f2.le
      have t2 := (div_le_iff₀ (by positivity)).1 m2
      refine h.ab hb hc f0.ne (b / c) (max (e / -f) (b / ((1 + b ^ 2) * c))) (by positivity) L0 ?_ ?_ w.ge ?_ ?_ ?_ ?_
      · rcases max_choice (e / -f) (b / ((1 + b ^ 2) * c)) with q | q <;> rw [q, div_mul_div_comm, div_lt_one (by positivity)]
        · linarith
        · have := mul_pos b2 c2; linarith
      · linarith
      · linarith
      · have : 0 < b / c * f ^ 2 := by positivity
        linarith
      · have := mul_nonneg b2.le (mul_nonneg L0 f2.le); linarith
      · have : 0 < b / c * f ^ 2 := by positivity
        have := mul_pos (sub_pos.2 eb) hf; linarith
    have f3 : ((1 + c ^ 2) * e) * b < (1 + c ^ 2 + b ^ 2) * (c * (c - f)) → ((1 + c ^ 2) * e - b * (1 + c * f)) * b < (1 + c ^ 2 + b ^ 2) * (c * (c - f)) → False := fun q1 q2 => by
      obtain ⟨n, hn⟩ : ∃ n, n = max ((1 + c ^ 2) * b / c) (max ((1 + c ^ 2) * e / (c - f)) (((1 + c ^ 2) * e - b * (1 + c * f)) / (c - f))) := ⟨_, rfl⟩
      have m1 : (1 + c ^ 2) * b / c ≤ n := by rw [hn]; exact le_max_left _ _
      have m2 : (1 + c ^ 2) * e / (c - f) ≤ n := by rw [hn]; exact (le_max_left _ _).trans (le_max_right _ _)
      have m3 : ((1 + c ^ 2) * e - b * (1 + c * f)) / (c - f) ≤ n := by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _)
      have n1 := (div_le_iff₀ hc).1 m1
      have n2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ g).1 m2) g.le
      have n3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ g).1 m3) g.le
      refine h.cd hb hc fc (b / c) n (by positivity) w.ge n1 (by linarith) ?_ (by linarith) ?_ ?_
      · have := mul_pos (mul_pos J0 e0) g; linarith
      · rw [show b / c * (f - c) ^ 2 = b * (c - f) / c * (c - f) by field_simp; ring]
        have := mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ hc]; have := mul_pos J0 bf; have := mul_pos J0 (mul_pos hc e0); linarith : -((1 + c ^ 2) * e - b * (1 + c * f)) ≤ b * (c - f) / c) g.le
        linarith
      · have : ∀ r, r * (b / c) < 1 + c ^ 2 + b ^ 2 ↔ r * b < (1 + c ^ 2 + b ^ 2) * c := fun r => by rw [← mul_div_assoc, div_lt_iff₀ hc]
        rw [this, hn]
        rcases max_choice ((1 + c ^ 2) * b / c) (max ((1 + c ^ 2) * e / (c - f)) (((1 + c ^ 2) * e - b * (1 + c * f)) / (c - f))) with q | q <;> rw [q]
        · rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; have := mul_pos c2 c2; linarith
        rcases max_choice ((1 + c ^ 2) * e / (c - f)) (((1 + c ^ 2) * e - b * (1 + c * f)) / (c - f)) with q | q <;> rw [q]
        · rw [div_mul_eq_mul_div, div_lt_iff₀ g]; linarith
        · rw [div_mul_eq_mul_div, div_lt_iff₀ g]; linarith
    have f4 : (1 + c ^ 2 + b ^ 2) * (c * (c - f)) ≤ (1 + c ^ 2) * e * b ∨ (1 + c ^ 2 + b ^ 2) * (c * (c - f)) ≤ ((1 + c ^ 2) * e - b * (1 + c * f)) * b := by
      by_contra n; push Not at n; exact f3 n.1 n.2
    have Ncf := mul_pos (by positivity : 0 < 1 + c ^ 2) cf
    have f5 : (1 + c ^ 2) * (c ^ 2 - c * f) < (1 + c ^ 2) * (b * e) := by
      have := mul_pos b2 cf; have := mul_pos b2 c2
      rcases f4 with q | q <;> linarith
    have f6 := lt_of_mul_lt_mul_left f5 J0.le
    have f7 : -(c * f) < b * e := by linarith
    have f8 : (1 + c ^ 2) * b ^ 2 ≤ c ^ 2 := by
      by_contra n; refine AC (not_le.1 n) f7 (by have := mul_pos hc e0; linarith) ?_
      have := mul_pos c2 be0; linarith
    exact ⟨f8, Or.inr ⟨f0, f7, by linarith⟩⟩

end FirstTypes
