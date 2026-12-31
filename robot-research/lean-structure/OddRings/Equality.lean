import OddRings.Statement

/-!
# Equality in the path of differences; the regular ring (any real inner product space)
-/

open scoped InnerProductSpace
open Real Finset

namespace OddRings
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ} {s : ℕ → F}

/-- The step number `i` of the path of differences. -/
noncomputable def st (s : ℕ → F) (i : ℕ) : ℝ := arccos ((1 + D s i) / 2)

lemma cos_st (h : Seq m s) (i : ℕ) : cos (st s i) = (1 + D s i) / 2 := by
  have := abs_le.1 (h.D_abs i)
  exact cos_arccos (by linarith) (by linarith)

/-- Equality: two neighbouring steps are on one great circle. -/
lemma two_steps (h : Seq m s) (hm : Odd m) (m3 : 3 ≤ m) (e : ∑ i ∈ range m, st s i = π) :
    ⟪diff s 0, diff s 2⟫_ℝ = cos (st s 0 + st s 1) := by
  have a := angle_path (p := diff s) 2 (m - 2) (by omega)
  have t := InnerProductGeometry.angle_le_angle_add_angle (diff s 0) (diff s 2) (diff s m)
  have u := InnerProductGeometry.angle_le_angle_add_angle (diff s 0) (diff s 1) (diff s 2)
  have n0 : diff s 0 ≠ 0 := fun k => by have := diff_norm h 0; rw [k, norm_zero] at this; norm_num at this
  have z : InnerProductGeometry.angle (diff s 0) (diff s m) = π := by
    have := diff_end h hm 0
    rw [zero_add] at this; rw [this, InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self n0, sub_zero]
  rw [show 2 + (m - 2) = m by omega] at a
  have b : ∑ j ∈ range (m - 2), InnerProductGeometry.angle (diff s (2 + j)) (diff s (2 + j + 1)) = ∑ j ∈ range (m - 2), st s (j + 2) :=
    sum_congr rfl fun j _ => by rw [diff_angle h, add_comm 2 j]; rfl
  have c : ∑ i ∈ range m, st s i = st s 0 + st s 1 + ∑ j ∈ range (m - 2), st s (j + 2) := by
    conv_lhs => rw [show m = m - 2 + 1 + 1 by omega]
    rw [sum_range_succ', sum_range_succ']; simp only [zero_add, add_assoc, Nat.reduceAdd]; ring
  have d0 : InnerProductGeometry.angle (diff s 0) (diff s 1) = st s 0 := diff_angle h 0
  have d1 : InnerProductGeometry.angle (diff s 1) (diff s 2) = st s 1 := diff_angle h 1
  rw [b] at a; rw [z] at t; rw [d0, d1] at u
  have : InnerProductGeometry.angle (diff s 0) (diff s 2) = st s 0 + st s 1 := le_antisymm u (by linarith)
  rw [← this, InnerProductGeometry.cos_angle, diff_norm h, diff_norm h]; ring

/-- Equality: three neighbouring differences are linearly dependent. -/
lemma dependent (h : Seq m s) (hm : Odd m) (m3 : 3 ≤ m) (e : ∑ i ∈ range m, st s i = π) :
    sin (st s 1) • (s 0 - s 1) + sin (st s 0) • (s 2 - s 3) + sin (st s 0 + st s 1) • (s 1 - s 2) = 0 := by
  have z : sin (st s 1) • diff s 0 + sin (st s 0) • diff s 2 - sin (st s 0 + st s 1) • diff s 1 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have i02 := two_steps h hm m3 e
    have i01 : ⟪diff s 0, diff s 1⟫_ℝ = cos (st s 0) := by rw [cos_st h]; exact diff_inner h 0
    have i12 : ⟪diff s 1, diff s 2⟫_ℝ = cos (st s 1) := by rw [cos_st h]; exact diff_inner h 1
    have nn : ∀ i, ⟪diff s i, diff s i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, diff_norm h]; norm_num
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, nn]
    rw [real_inner_comm (diff s 0) (diff s 2), real_inner_comm (diff s 1) (diff s 2), real_inner_comm (diff s 0) (diff s 1), i02, i01, i12, sin_add, cos_add]
    have p := sin_sq_add_cos_sq (st s 0); have q := sin_sq_add_cos_sq (st s 1)
    linear_combination (-(sin (st s 1)) ^ 2) * p + (-(sin (st s 0)) ^ 2) * q
  have k : (√2)⁻¹ ≠ (0:ℝ) := inv_ne_zero s2pos.ne'
  apply smul_right_injective F k
  simp only [smul_zero]
  rw [← z]; simp only [diff]; norm_num; module

lemma st_eq (h : Seq m s) (hm : Odd m) (m3 : 3 ≤ m) (e : ∑ i ∈ range m, st s i = π) (h1 : ∀ i, D s i < 1) : st s 0 = st s 1 := by
  have a := congrArg (fun z => ⟪z, s 1⟫_ℝ) (dependent h hm m3 e)
  have o1 := h.orth 0; have o2 : ⟪s 2, s 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.orth 1
  have o3 : ⟪s 3, s 1⟫_ℝ = D s 1 := by rw [real_inner_comm]; rfl
  have n1 : ⟪s 1, s 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num
  rw [zero_add] at o1
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, o1, o2, o3, n1] at a
  have c1 := cos_st h 1
  rw [show D s 1 = 2 * cos (st s 1) - 1 by linarith, sin_add] at a
  have pos : ∀ i, 0 < st s i ∧ st s i < π := fun i => by
    have := abs_le.1 (h.D_abs i)
    exact ⟨arccos_pos.2 (by linarith [h1 i]), lt_of_le_of_lt (arccos_le_pi_div_two.2 (by linarith)) (by linarith [pi_pos])⟩
  have k : sin (st s 1) * (1 - cos (st s 0)) = sin (st s 0) * (1 - cos (st s 1)) := by linarith
  have ha : ∀ x : ℝ, sin x = 2 * sin (x / 2) * cos (x / 2) ∧ 1 - cos x = 2 * sin (x / 2) ^ 2 := fun x => by
    have u := sin_two_mul (x / 2); have v := cos_two_mul (x / 2); have w := sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at u v
    exact ⟨u, by linarith⟩
  rw [(ha _).1, (ha _).2, (ha (st s 0)).1, (ha (st s 1)).2] at k
  obtain ⟨p0, p1⟩ := pos 0; obtain ⟨q0, q1⟩ := pos 1
  have s0 : 0 < sin (st s 0 / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 : 0 < sin (st s 1 / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have z : sin (st s 0 / 2 - st s 1 / 2) = 0 := by
    rw [sin_sub]
    have : 4 * sin (st s 0 / 2) * sin (st s 1 / 2) * (sin (st s 0 / 2) * cos (st s 1 / 2) - cos (st s 0 / 2) * sin (st s 1 / 2)) = 0 := by linear_combination k
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have := (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 z
  linarith

lemma st_shift (k i : ℕ) : st (fun i => s (i + k)) i = st s (i + k) := by simp only [st, D_shift]

/-- **Equality in the path of differences**, no turn 0: all diagonals are `2 cos(π/m) - 1`, and the ring satisfies a linear recursion. -/
theorem all_equal (h : Seq m s) (hm : Odd m) (m3 : 3 ≤ m) (e : ∑ i ∈ range m, st s i = π) (h1 : ∀ i, D s i < 1) :
    (∀ i, D s i = 2 * cos (π / m) - 1) ∧
      ∀ i, s (i + 3) = s i + (2 * cos (π / m) - 1) • s (i + 1) - (2 * cos (π / m) - 1) • s (i + 2) := by
  have per : ∀ i, st s (i + m) = st s i := fun i => by simp only [st, h.D_per]
  have es : ∀ k, ∑ i ∈ range m, st (fun i => s (i + k)) i = π := fun k => by simp only [st_shift]; rw [sum_shift per k, e]
  have a : ∀ i, st s i = st s 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      have := st_eq (h.shift i) hm m3 (es i) (fun j => by rw [D_shift]; exact h1 _)
      rw [st_shift, st_shift, zero_add, add_comm 1 i] at this
      rw [← this, ih]
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have b : st s 0 = π / m := by
    rw [sum_congr rfl fun i _ => a i, sum_const, card_range, nsmul_eq_mul] at e
    field_simp; linarith
  have c : ∀ i, st s i = π / m := fun i => (a i).trans b
  refine ⟨fun i => by have := cos_st h i; rw [c] at this; linarith, fun i => ?_⟩
  have d := dependent (h.shift i) hm m3 (es i)
  simp only [st_shift, c] at d
  rw [← two_mul, sin_two_mul] at d
  have sp : sin (π / m) ≠ 0 := (sin_pos_of_pos_of_lt_pi (pim m3).1 (by linarith [(pim m3).2.1, pi_pos])).ne'
  apply smul_right_injective F sp
  simp only [zero_add] at d
  rw [add_comm 1 i, add_comm 2 i, add_comm 3 i] at d
  rw [← sub_eq_zero, ← neg_eq_zero, ← d]
  module

/-- **The recursion gives the regular ring.** -/
theorem regular_of_recursion (h : Seq m s) (m3 : 3 ≤ m)
    (hr : ∀ i, s (i + 3) = s i + (2 * cos (π / m) - 1) • s (i + 1) - (2 * cos (π / m) - 1) • s (i + 2)) :
    ∃ b : Fin 3 → F, Orthonormal ℝ b ∧ ∀ i, s i = reg b m i := by
  obtain ⟨p0, p1, c2, c1⟩ := pim m3
  have hp := pi_pos
  set c := cos (π / m) with hc
  have c0 : 0 < c := by linarith
  have q0 : 0 < 1 + c := by linarith
  have sp : 0 < sin (π / m) := sin_pos_of_pos_of_lt_pi p0 (by linarith)
  have sc : sin (π / m) ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
  set S := sin (π / m) with hS
  -- the axis
  let G : ℕ → F := fun i => (2 * (1 + c))⁻¹ • (s i + (2 * c) • s (i + 1) + s (i + 2))
  have Gc : ∀ i, G i = G 0 := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih]; simp only [G]
      rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring, hr]; congr 1; module
  set g := G 0 with hg
  have one : ∀ i, ⟪s i, s i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num
  have gs1 : ∀ i, ⟪g, s (i + 1)⟫_ℝ = c / (1 + c) := fun i => by
    rw [← Gc i]; simp only [G, inner_add_left, real_inner_smul_left]
    rw [h.orth, one, real_inner_comm, show i + 2 = i + 1 + 1 by ring, h.orth]; field_simp; ring
  have gs : ∀ i, ⟪g, s i⟫_ℝ = c / (1 + c) := fun i => by
    rcases i with _ | i
    · rw [← h.per 0, show 0 + m = m - 1 + 1 by omega]; exact gs1 _
    · exact gs1 i
  have gg : ⟪g, g⟫_ℝ = c / (1 + c) := by
    conv_lhs => rw [hg]
    simp only [G, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    have a := gs 0; have b := gs 1; have d := gs 2
    simp only [hg, G, inner_add_left, real_inner_smul_left] at a b d
    linear_combination (norm := (field_simp; ring)) (2 * (1 + c))⁻¹ * (a + 2 * c * b + d)
  let u : ℕ → F := fun i => s i - g
  have ug : ∀ i, ⟪u i, g⟫_ℝ = 0 := fun i => by simp only [u]; rw [inner_sub_left, real_inner_comm, gs, gg]; ring
  have uu : ∀ i, ⟪u i, u i⟫_ℝ = 1 / (1 + c) := fun i => by
    simp only [u]; rw [inner_sub_left, inner_sub_right, inner_sub_right, one, gs, gg, real_inner_comm, gs]; field_simp; ring
  have u1 : ⟪u 0, u 1⟫_ℝ = -c / (1 + c) := by
    have := h.orth 0
    rw [zero_add] at this
    simp only [u]; rw [inner_sub_left, inner_sub_right, inner_sub_right, this, gs, gg, real_inner_comm, gs]; ring
  have urec : ∀ i, u (i + 2) = (-(2 * c)) • u (i + 1) - u i := fun i => by
    have k : (2 * (1 + c)) • g = s i + (2 * c) • s (i + 1) + s (i + 2) := by
      rw [← Gc i]; simp only [G]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    have : s (i + 2) = (2 * (1 + c)) • g - s i - (2 * c) • s (i + 1) := by rw [k]; abel
    simp only [u]; rw [this]; module
  set f := π - π / m with hf
  have cf : cos f = -c := by rw [hf, cos_pi_sub]
  have sf : sin f = S := by rw [hf, sin_pi_sub]
  let w : F := S⁻¹ • (u 1 + c • u 0)
  have form : ∀ i : ℕ, u i = cos (i * f) • u 0 + sin (i * f) • w ∧ u (i + 1) = cos ((i + 1 : ℕ) * f) • u 0 + sin ((i + 1 : ℕ) * f) • w := fun i => by
    induction i with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, Nat.cast_one, one_mul]
      rw [cf, sf]; simp only [w]; rw [smul_smul, mul_inv_cancel₀ sp.ne']; module
    | succ i ih =>
      obtain ⟨a, b⟩ := ih
      refine ⟨b, ?_⟩
      rw [show i + 1 + 1 = i + 2 by ring, urec, a, b]
      have e1 : cos ((i + 2 : ℕ) * f) = -(2 * c) * cos ((i + 1 : ℕ) * f) - cos (i * f) := by
        have x := cos_add ((i + 1 : ℕ) * f) f
        have y := cos_sub ((i + 1 : ℕ) * f) f
        rw [show ((i + 2 : ℕ) : ℝ) * f = (i + 1 : ℕ) * f + f by push_cast; ring, show (i:ℝ) * f = (i + 1 : ℕ) * f - f by push_cast; ring, x, y, cf]; ring
      have e2 : sin ((i + 2 : ℕ) * f) = -(2 * c) * sin ((i + 1 : ℕ) * f) - sin (i * f) := by
        have x := sin_add ((i + 1 : ℕ) * f) f
        have y := sin_sub ((i + 1 : ℕ) * f) f
        rw [show ((i + 2 : ℕ) : ℝ) * f = (i + 1 : ℕ) * f + f by push_cast; ring, show (i:ℝ) * f = (i + 1 : ℕ) * f - f by push_cast; ring, x, y, cf]; ring
      rw [e1, e2]; module
  have wg : ⟪w, g⟫_ℝ = 0 := by simp only [w, inner_add_left, real_inner_smul_left, ug]; ring
  have w0 : ⟪u 0, w⟫_ℝ = 0 := by simp only [w, inner_add_right, real_inner_smul_right, u1, uu]; ring
  have ww : ⟪w, w⟫_ℝ = 1 / (1 + c) := by
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [uu, uu, real_inner_comm (u 0) (u 1), u1]
    field_simp; linear_combination -sc
  have r1 : √(1 + c) * √(1 + c) = 1 + c := mul_self_sqrt q0.le
  have r2 : √c * √c = c := mul_self_sqrt c0.le
  have r1p : 0 < √(1 + c) := sqrt_pos.2 q0
  have r2p : 0 < √c := sqrt_pos.2 c0
  refine ⟨![√(1 + c) • u 0, √(1 + c) • w, (√(1 + c) * (√c)⁻¹) • g], ?_, fun i => ?_⟩
  · have nrm : ∀ {z : F}, ⟪z, z⟫_ℝ = 1 → ‖z‖ = 1 := fun {z} k => by
      rw [real_inner_self_eq_norm_sq] at k; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 k
    have gu : ∀ i, ⟪g, u i⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact ug i
    have gw : ⟪g, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact wg
    have w0' : ⟪w, u 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact w0
    refine ⟨fun i => nrm ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, real_inner_smul_left, real_inner_smul_right]
      · rw [uu, ← mul_assoc, r1]; field_simp
      · rw [ww, ← mul_assoc, r1]; field_simp
      · rw [gg]; field_simp; rw [pow_two, pow_two, r1, r2]; ring
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, real_inner_smul_left, real_inner_smul_right, w0, w0', wg, gw, ug, gu, mul_zero]
  · have e : s i = u i + g := by simp only [u]; abel
    rw [e, (form i).1, reg]
    simp only [Matrix.cons_val]
    clear_value w
    rw [← hc, ← hf, smul_add, smul_add]
    simp only [smul_smul]
    rw [show (√(1 + c))⁻¹ * (√c * (√(1 + c) * (√c)⁻¹)) = 1 by field_simp, one_smul]
    congr 3 <;> field_simp

/-- **The regular sequence is a closed ring with all diagonals `2 cos(π/m) - 1`**, for any three orthonormal vectors. -/
theorem reg_seq {b : Fin 3 → F} (hb : Orthonormal ℝ b) (hm : Odd m) (m3 : 3 ≤ m) :
    Seq m (reg b m) ∧ ∀ i, D (reg b m) i = 2 * cos (π / m) - 1 := by
  obtain ⟨p0, p1, c2, c1⟩ := pim m3
  have m0 : (m:ℝ) ≠ 0 := by have : 0 < m := by omega
                            positivity
  have ip : ∀ i j : ℕ, ⟪reg b m i, reg b m j⟫_ℝ = (1 + cos (π / m))⁻¹ * (cos ((i:ℝ) * (π - π / m) - j * (π - π / m)) + cos (π / m)) := fun i j => by
    have n : ∀ k, ⟪b k, b k⟫_ℝ = 1 := fun k => by rw [real_inner_self_eq_norm_sq, hb.1]; norm_num
    have o : ∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0 := fun k l h => hb.2 h
    simp only [reg, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, n]
    rw [o 0 1 (by decide), o 0 2 (by decide), o 1 0 (by decide), o 1 2 (by decide), o 2 0 (by decide), o 2 1 (by decide), cos_sub]
    have r1 : (√(1 + cos (π / m)))⁻¹ * (√(1 + cos (π / m)))⁻¹ = (1 + cos (π / m))⁻¹ := by rw [← mul_inv, mul_self_sqrt (by linarith)]
    have r2 : √(cos (π / m)) * √(cos (π / m)) = cos (π / m) := mul_self_sqrt (by linarith)
    rw [← r1]
    linear_combination (√(1 + cos (π / m)))⁻¹ * (√(1 + cos (π / m)))⁻¹ * r2
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · obtain ⟨n, hn⟩ := hm
    have e : ((i + m : ℕ) : ℝ) * (π - π / m) = i * (π - π / m) + n * (2 * π) := by
      have : (m:ℝ) * (π - π / m) = n * (2 * π) := by
        have : (m:ℝ) = 2 * n + 1 := by exact_mod_cast hn
        rw [mul_sub, mul_div_cancel₀ _ m0, this]; ring
      push_cast; rw [add_mul, this]
    simp only [reg]; rw [e, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  · have := ip i i
    rw [sub_self, cos_zero, inv_mul_cancel₀ (by linarith), real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [ip, show (i:ℝ) * (π - π / m) - (i + 1 : ℕ) * (π - π / m) = -(π - π / m) by push_cast; ring, cos_neg, cos_pi_sub]; ring
  · rw [D, ip, show (i:ℝ) * (π - π / m) - (i + 2 : ℕ) * (π - π / m) = 2 * (π / m) - 2 * π by push_cast; ring, cos_sub_two_pi, cos_two_mul]
    field_simp [show 1 + cos (π / m) ≠ 0 by linarith]; ring

end OddRings
