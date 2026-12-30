import ReflectedRepairs.Centre
import ReflectedRepairs.CheckB

/-!
# Bad directions (math-model 046, sections 2 and 4)

`x, v, w` orthonormal, `z ⟂ v`.  With `q = cos θ`, `s = sin θ` the two components of `z`, a direction where `x` wins is bad only
if `M = q a - s c` is at least `1/√3` or at least `b` (`bad_height`), `a, b, c` its components in absolute value.  At a
given azimuth this is a lower bound for the height; `phi` turns it into a convex function of the height, so that between two grid
points the chord of the values there is a lower bound (`chord_phi`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace ReflectedRepairs

open WeightedWinners
open TriangleRules (E)
open PatternRule Polygon Mates SharedWinner TakeOver
open StarBases (norm_sq_frame refl inner_refl refl_orth refl_self)

/-! ### A convex function of the height -/

noncomputable def phi (q e a : ℝ) : ℝ := (q * a - e) / √(1 - a ^ 2)

section Phi
variable {q e a : ℝ}

lemma rt_pos (h0 : 1 / 2 ≤ a) (h1 : a < 1) : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)

lemma der_rt (h0 : 1 / 2 ≤ a) (h1 : a < 1) : HasDerivAt (fun a => √(1 - a ^ 2)) (-a / √(1 - a ^ 2)) a := by
  have p := rt_pos h0 h1
  have h : HasDerivAt (fun a : ℝ => 1 - a ^ 2) (-(2 * a)) a :=
    (((hasDerivAt_pow 2 a).const_sub 1)).congr_deriv (by push_cast; ring)
  refine (h.sqrt (by nlinarith)).congr_deriv ?_
  field_simp

lemma der_phi (h0 : 1 / 2 ≤ a) (h1 : a < 1) : HasDerivAt (phi q e) ((q - e * a) / √(1 - a ^ 2) ^ 3) a := by
  have p := rt_pos h0 h1
  have r2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ((((hasDerivAt_id a).const_mul q).sub_const e).div (der_rt h0 h1) p.ne').congr_deriv ?_
  simp only [id]
  set R := √(1 - a ^ 2)
  field_simp
  linear_combination q * r2

lemma der_phi' (h0 : 1 / 2 ≤ a) (h1 : a < 1) : HasDerivAt (fun a => (q - e * a) / √(1 - a ^ 2) ^ 3)
    ((3 * a * (q - e * a) - e * (1 - a ^ 2)) / √(1 - a ^ 2) ^ 5) a := by
  have p := rt_pos h0 h1
  have r2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ((((hasDerivAt_id a).const_mul e).const_sub q).div ((der_rt h0 h1).pow 3) (pow_pos p 3).ne').congr_deriv ?_
  simp only [id, Pi.pow_apply]
  set R := √(1 - a ^ 2)
  field_simp
  push_cast
  linear_combination (-e * R ^ 2) * r2

lemma phi_convex (hq : 0.7 ≤ q) (e1 : e ≤ 0.58) : ConvexOn ℝ (Ico (1 / 2) 1) (phi q e) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ico _ _)
    (f' := fun a => (q - e * a) / √(1 - a ^ 2) ^ 3) (f'' := fun a => (3 * a * (q - e * a) - e * (1 - a ^ 2)) / √(1 - a ^ 2) ^ 5)
    (fun x hx => (der_phi hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · have hx := interior_subset hx; exact (der_phi hx.1 hx.2).hasDerivWithinAt
  · have hx := interior_subset hx; exact (der_phi' hx.1 hx.2).hasDerivWithinAt
  · have hx := interior_subset hx
    refine div_nonneg ?_ (pow_nonneg (Real.sqrt_nonneg _) 5)
    have h1 := hx.1
    have h2 := hx.2
    have i1 : 0.7 * x ≤ q * x := mul_le_mul_of_nonneg_right hq (by linarith)
    have i2 : e * (1 + 2 * x ^ 2) ≤ 0.58 * (1 + 2 * x ^ 2) := mul_le_mul_of_nonneg_right e1 (by positivity)
    nlinarith

lemma phi_mono (hq : 0.7 ≤ q) (e1 : e ≤ 0.58) : StrictMonoOn (phi q e) (Ico (1 / 2) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun a => (q - e * a) / √(1 - a ^ 2) ^ 3) (convex_Ico _ _)
    (fun x hx => (der_phi hx.1 hx.2).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · have hx := interior_subset hx; exact (der_phi hx.1 hx.2).hasDerivWithinAt
  · have hx := interior_subset hx
    refine div_pos ?_ (pow_pos (rt_pos hx.1 hx.2) 3)
    have h1 := hx.1
    have h2 := hx.2
    nlinarith

/-- The chord of heights whose `phi` is below a concave function stays below a height whose `phi` is above it. -/
lemma chord_phi (hq : 0.7 ≤ q) (e1 : e ≤ 0.58) {A A' z w G G' : ℝ} (hA : A ∈ Ico (1 / 2 : ℝ) 1)
    (hA' : A' ∈ Ico (1 / 2 : ℝ) 1) (hz : z ∈ Ico (1 / 2 : ℝ) 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) (h1 : phi q e A ≤ G)
    (h2 : phi q e A' ≤ G') (h3 : (1 - w) * G + w * G' ≤ phi q e z) : (1 - w) * A + w * A' ≤ z := by
  by_contra h
  push Not at h
  have w2 := sub_nonneg.2 w1
  have c := (phi_convex hq e1).2 hA hA' w2 w0 (by ring)
  have m := (convex_Ico (1 / 2 : ℝ) 1) hA hA' w2 w0 (by ring)
  simp only [smul_eq_mul] at c m
  have := phi_mono hq e1 hz m h
  have b1 := mul_le_mul_of_nonneg_left h1 w2
  have b2 := mul_le_mul_of_nonneg_left h2 w0
  linarith

end Phi

/-! ### The checked inequalities -/

lemma le_sqrt_form {X Y : ℝ} {A : ℕ} (hA : A ≤ 9999999) (Y0 : 0 ≤ Y)
    (h : X ^ 2 ≤ Y ^ 2 * (10 ^ 14 - (A:ℝ) ^ 2)) : X ≤ Y * (10 ^ 7 * √(1 - ((A:ℝ) / 10 ^ 7) ^ 2)) := by
  have hA : (A:ℝ) ≤ 9999999 := by exact_mod_cast hA
  have A0 : (0:ℝ) ≤ A := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt]
  · refine h.trans (le_of_eq ?_); ring
  · rw [div_pow, sub_nonneg, div_le_one (by positivity)]; nlinarith

lemma cast_r {A : ℕ} (hA : A ≤ 9999999) : ((10 ^ 14 - A ^ 2 : ℕ) : ℝ) = 10 ^ 14 - (A:ℝ) ^ 2 := by
  rw [Nat.cast_sub (by nlinarith)]; push_cast; ring

/-- `kOK` in the real numbers. -/
lemma kOK_sound {q s A : ℕ} {e : ℕ × ℕ × ℕ × ℕ} (hA : A ≤ 9999999) (h5 : 5000000 ≤ A) (h : kOK q s e A = true) {C S : ℝ}
    (hC : (e.1 : ℝ) ≤ 10 ^ 15 * C) (hS : (e.2.2.1 : ℝ) ≤ 10 ^ 15 * S) :
    phi (q / 10 ^ 15) 0 (A / 10 ^ 7) ≤ C + s / 10 ^ 15 * S ∧ phi (q / 10 ^ 15) (E0 / 10 ^ 8) (A / 10 ^ 7) ≤ s / 10 ^ 15 * S := by
  simp only [kOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hA' : (A:ℝ) ≤ 9999999 := by exact_mod_cast hA
  have h5' : (5000000:ℝ) ≤ A := by exact_mod_cast h5
  have p : 0 < √(1 - ((A:ℝ) / 10 ^ 7) ^ 2) := rt_pos (by rw [le_div_iff₀ (by norm_num)]; linarith)
    (by rw [div_lt_one (by norm_num)]; linarith)
  have h1' : ((q:ℝ) * 10 ^ 15 * A) ^ 2 ≤ (e.1 * 10 ^ 15 + s * e.2.2.1) ^ 2 * (10 ^ 14 - (A:ℝ) ^ 2) := by
    rw [← cast_r hA]; exact_mod_cast h1
  have k1 := le_sqrt_form hA (by positivity) h1'
  have h2' : (((q * A * 10 ^ 8 - E0 * 10 ^ 22 : ℕ) : ℝ) * 10 ^ 15) ^ 2 ≤ (s * e.2.2.1 * 10 ^ 8) ^ 2 * (10 ^ 14 - (A:ℝ) ^ 2) := by
    rw [← cast_r hA]; exact_mod_cast h2
  have k2 := le_sqrt_form hA (by positivity) h2'
  have sub : (q:ℝ) * A * 10 ^ 8 - E0 * 10 ^ 22 ≤ ((q * A * 10 ^ 8 - E0 * 10 ^ 22 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    have : q * A * 10 ^ 8 ≤ (q * A * 10 ^ 8 - E0 * 10 ^ 22) + E0 * 10 ^ 22 := by omega
    exact_mod_cast this
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hsS := mul_le_mul_of_nonneg_left hS s0
  set R := √(1 - ((A:ℝ) / 10 ^ 7) ^ 2)
  constructor
  · unfold phi; rw [div_le_iff₀ p, sub_zero]
    have m := mul_le_mul_of_nonneg_right (show (e.1 * 10 ^ 15 + s * e.2.2.1 : ℝ) ≤ 10 ^ 30 * (C + s / 10 ^ 15 * S) by
      linarith) (show 0 ≤ 10 ^ 7 * R by positivity)
    have := k1.trans m
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 10 ^ 37 by norm_num)
    linarith
  · unfold phi; rw [div_le_iff₀ p]
    have m := mul_le_mul_of_nonneg_right (show (s * e.2.2.1 * 10 ^ 8 : ℝ) ≤ 10 ^ 38 * (s / 10 ^ 15 * S) by
      linarith) (show 0 ≤ 10 ^ 7 * R by positivity)
    have := k2.trans m
    have := mul_le_mul_of_nonneg_right sub (show (0:ℝ) ≤ 10 ^ 15 by norm_num)
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 10 ^ 45 by norm_num)
    linarith

/-! ### Bad directions -/

lemma inner_two {x v w z : E} (h : Frame x v w) (vz : ⟪v, z⟫_ℝ = 0) (p : E) :
    ⟪p, z⟫_ℝ = ⟪z, x⟫_ℝ * ⟪p, x⟫_ℝ + ⟪z, w⟫_ℝ * ⟪p, w⟫_ℝ := by
  rw [norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p z, real_inner_comm v z, vz]; ring

/-- **The condition `M ≥ min (1/√3, b)`**, with any `Q`, `s` around the two components of `z`. -/
lemma bad_height {x v w z : E} (h : Frame x v w) (nz : ‖z‖ = 1) (vz : ⟪v, z⟫_ℝ = 0) {Q s : ℝ} (s0 : 0 ≤ s)
    (q1 : |⟪z, x⟫_ℝ| ≤ Q) (q2 : |⟪z, w⟫_ℝ| ≤ Q) (s1 : s ≤ |⟪z, x⟫_ℝ|) (s2 : s ≤ |⟪z, w⟫_ℝ|) {p : E}
    (win : |⟪p, w⟫_ℝ| ≤ |⟪p, x⟫_ℝ|) (bad : p ∈ BadDir x v z) :
    (E0 : ℝ) / 10 ^ 8 * ‖p‖ ≤ Q * |⟪p, x⟫_ℝ| - s * |⟪p, w⟫_ℝ| ∨ |⟪p, v⟫_ℝ| ≤ Q * |⟪p, x⟫_ℝ| - s * |⟪p, w⟫_ℝ| := by
  obtain ⟨b1, b2⟩ := bad
  have sz : ∀ p, share p z = ⟪p, z⟫_ℝ ^ 2 := fun p => by unfold share; rw [nz]; simp
  have sv : ∀ p, share p v = ⟪p, v⟫_ℝ ^ 2 := fun p => by unfold share; rw [h.nb]; simp
  have r1 : ⟪refl x p, z⟫_ℝ = -(⟪z, x⟫_ℝ * ⟪p, x⟫_ℝ) + ⟪z, w⟫_ℝ * ⟪p, w⟫_ℝ := by
    rw [inner_two h vz, inner_refl, inner_refl, refl_self, refl_orth h.ac, inner_neg_right]; ring
  have r2 : ⟪refl x p, v⟫_ℝ = ⟪p, v⟫_ℝ := by rw [inner_refl, refl_orth h.ab]
  unfold Clear at b1 b2
  rw [sz, sv, inner_two h vz] at b1
  rw [sz, sv, r1, r2, LinearIsometryEquiv.norm_map] at b2
  -- the smaller one
  set A := ⟪z, x⟫_ℝ * ⟪p, x⟫_ℝ with hA
  set C := ⟪z, w⟫_ℝ * ⟪p, w⟫_ℝ with hC
  have aA : |A| = |⟪z, x⟫_ℝ| * |⟪p, x⟫_ℝ| := abs_mul _ _
  have aC : |C| = |⟪z, w⟫_ℝ| * |⟪p, w⟫_ℝ| := abs_mul _ _
  have key : ∃ m : ℝ, (m = |A| - |C| ∨ m = |C| - |A|) ∧ ¬(3 * m ^ 2 < ‖p‖ ^ 2 ∧ m ^ 2 < ⟪p, v⟫_ℝ ^ 2) := by
    rcases le_total 0 A with ha | ha <;> rcases le_total 0 C with hc | hc
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonneg hc]; rwa [neg_add_eq_sub] at b2
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg ha, abs_of_nonpos hc]; rwa [sub_neg_eq_add]
    · refine ⟨_, Or.inr rfl, ?_⟩
      rw [abs_of_nonpos ha, abs_of_nonneg hc]; rwa [sub_neg_eq_add, add_comm]
    · refine ⟨_, Or.inl rfl, ?_⟩
      rw [abs_of_nonpos ha, abs_of_nonpos hc]; rwa [sub_neg_eq_add]
  obtain ⟨m, hm, nm⟩ := key
  have a0 := abs_nonneg ⟪p, x⟫_ℝ
  have c0 := abs_nonneg ⟪p, w⟫_ℝ
  have i1 := mul_le_mul_of_nonneg_right q1 a0
  have i2 := mul_le_mul_of_nonneg_right q2 c0
  have i3 := mul_le_mul_of_nonneg_right s1 a0
  have i4 := mul_le_mul_of_nonneg_right s2 c0
  have Q0 : 0 ≤ Q := (abs_nonneg _).trans q1
  have i5 := mul_le_mul_of_nonneg_left win (add_nonneg Q0 s0)
  set N := Q * |⟪p, x⟫_ℝ| - s * |⟪p, w⟫_ℝ| with hN
  have hm' : |m| ≤ N := by
    rw [abs_le]
    rcases hm with rfl | rfl <;> rw [aA, aC] <;> constructor <;> linarith
  have N0 : 0 ≤ N := (abs_nonneg _).trans hm'
  have mN : m ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm' 2
  rw [not_and_or, not_lt, not_lt] at nm
  rcases nm with g | g
  · left
    refine le_of_sq_le_sq ?_ N0
    rw [mul_pow]
    have : ((E0:ℝ) / 10 ^ 8) ^ 2 ≤ 1 / 3 := by norm_num [E0]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖p‖)
    linarith
  · right
    exact abs_le_of_sq_le_sq (g.trans mN) N0

/-! ### Folding the circle -/

/-- The broken line of a table on `240` points, from its half. -/
lemma cell_fold (H : List ℕ) (u : ℝ) : ∃ (i : ℕ) (w : ℝ), i < 120 ∧ 0 ≤ w ∧ w ≤ 1 ∧
    |Real.cos u| = Real.cos ((i + w) * hh 240) ∧ |Real.sin u| = Real.sin ((i + w) * hh 240) ∧
    pl (tab 240 H) (u / hh 240) 0 = (1 - w) * H.getD i 0 + w * H.getD (i + 1) 0 := by
  have hπ := Real.pi_pos
  have h0 := hh_pos (n := 240) (by norm_num)
  have hnh : (240:ℝ) * hh 240 = Real.pi := by unfold hh; push_cast; field_simp
  set h := hh 240
  set k := ⌊u / h⌋ with hk
  set f := Int.fract (u / h) with hf
  have f0 : 0 ≤ f := Int.fract_nonneg _
  have f1 : f ≤ 1 := (Int.fract_lt_one _).le
  have eu : u = (k + f) * h := by rw [hk, hf, Int.floor_add_fract]; field_simp
  obtain ⟨r, hr, q, hq⟩ : ∃ r : ℕ, r < 240 ∧ ∃ q : ℤ, k = q * 240 + r := ⟨(k % 240).toNat, by omega, k / 240, by omega⟩
  have eu' : u = q * Real.pi + (r + f) * h := by rw [eu, hq, ← hnh]; push_cast; ring
  have absc : |Real.cos u| = |Real.cos ((r + f) * h)| := by rw [eu', abs_cos_int]
  have abss : |Real.sin u| = |Real.sin ((r + f) * h)| := by
    have e : ∀ s, |Real.sin s| = |Real.cos (Real.pi / 2 - s)| := fun s => by rw [Real.cos_pi_div_two_sub]
    rw [e, e, eu', show Real.pi / 2 - (q * Real.pi + (r + f) * h) = ((-q : ℤ) : ℝ) * Real.pi + (Real.pi / 2 - (r + f) * h) by
      push_cast; ring, abs_cos_int]
  have tr : ∀ j : ℤ, tab 240 H (k + j) = tab 240 H (r + j) := fun j => by
    have := per_mul (n := 240) (tab_per 240 H) q (r + j)
    rw [← this, hq]; congr 1; push_cast; ring
  have epl : pl (tab 240 H) (u / h) 0 = (1 - f) * tab 240 H r + f * tab 240 H (r + 1) := by
    unfold pl
    have t0 := tr 0
    rw [add_zero, add_zero] at t0
    rw [← hk, ← hf, Nat.cast_zero, zero_add, tr 1, t0]
  have tb : ∀ m : ℕ, m ≤ 120 → tab 240 H m = H.getD m 0 ∧ tab 240 H ((240 - m : ℕ) : ℤ) = H.getD m 0 := fun m hm => by
    unfold tab WeightedWinners.fold
    constructor <;> congr 1 <;> omega
  have fh : 0 ≤ f * h := mul_nonneg f0 h0.le
  have fh1 : f * h ≤ h := by nlinarith
  rcases Nat.lt_or_ge r 120 with hr' | hr'
  · refine ⟨r, f, hr', f0, f1, ?_, ?_, ?_⟩
    · rw [absc]; refine abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (r + f) * h := by positivity
                                                                                      linarith) ?_)
      have : (r:ℝ) + 1 ≤ 120 := by exact_mod_cast hr'
      nlinarith
    · rw [abss]; refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have : (r:ℝ) + 1 ≤ 120 := by exact_mod_cast hr'
      nlinarith
    · rw [epl, (tb r (by omega)).1, ← (tb (r + 1) (by omega)).1]; push_cast; rfl
  · have rr : (r:ℝ) + 1 ≤ 240 := by exact_mod_cast hr
    have rl : (120:ℝ) ≤ r := by exact_mod_cast hr'
    have ei : ((239 - r : ℕ) : ℝ) = 239 - r := by rw [Nat.cast_sub (by omega)]; norm_num
    have ang : (((239 - r : ℕ) : ℝ) + (1 - f)) * h = Real.pi - (r + f) * h := by rw [ei, ← hnh]; ring
    refine ⟨239 - r, 1 - f, by omega, by linarith, by linarith, ?_, ?_, ?_⟩
    · rw [absc, ang, Real.cos_pi_sub]
      refine abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_) <;> nlinarith
    · rw [abss, ang, Real.sin_pi_sub]
      refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_); nlinarith
    · have t1 := (tb (239 - r + 1) (by omega)).2
      have t2 := (tb (239 - r) (by omega)).2
      rw [show 240 - (239 - r + 1) = r by omega] at t1
      rw [show ((240 - (239 - r) : ℕ) : ℤ) = r + 1 by omega] at t2
      rw [epl, t1, t2]; ring

/-! ### Reading a row -/

lemma cells_sound {q s : ℕ} : ∀ (es : List (ℕ × ℕ × ℕ × ℕ)) (ls As : List ℕ), cells q s es ls As = true → ∀ i, i + 1 < As.length →
    (As.getD i 0 ≤ ls.getD i 0 ∧ As.getD (i + 1) 0 ≤ ls.getD (i + 1) 0) ∨
    ∃ (h : i + 1 < es.length), kOK q s es[i] (As.getD i 0) = true ∧ kOK q s es[i + 1] (As.getD (i + 1) 0) = true
  | e :: e' :: es, l :: l' :: ls, A :: A' :: As, h, i, hi => by
      simp only [cells, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
      cases i with
      | zero =>
        rcases h.1 with g | g
        · exact Or.inl (by simpa using g)
        · exact Or.inr ⟨by simp, by simpa using g⟩
      | succ i =>
        rcases cells_sound (e' :: es) (l' :: ls) (A' :: As) h.2 i (by simpa using hi) with g | ⟨g1, g2⟩
        · exact Or.inl (by simpa using g)
        · exact Or.inr ⟨by simpa using g1, by simpa using g2⟩
  | [], _, [], h, _, _ | [], _, [_], h, _, hi | [], _, _ :: _ :: _, h, _, _ => by first | simp at hi | simp [cells] at h
  | [_], _, [], h, _, _ | [_], _, [_], h, _, hi | [_], _, _ :: _ :: _, h, _, _ => by first | simp at hi | simp [cells] at h
  | _ :: _ :: _, [], [], h, _, _ | _ :: _ :: _, [], [_], h, _, hi | _ :: _ :: _, [], _ :: _ :: _, h, _, _ => by
      first | simp at hi | simp [cells] at h
  | _ :: _ :: _, [_], [], h, _, _ | _ :: _ :: _, [_], [_], h, _, hi | _ :: _ :: _, [_], _ :: _ :: _, h, _, _ => by
      first | simp at hi | simp [cells] at h
  | _ :: _ :: _, _ :: _ :: _, [], h, _, _ | _ :: _ :: _, _ :: _ :: _, [_], h, _, hi => by first | simp at hi | simp [cells] at h

lemma inside_sound : ∀ {l : List ℕ}, inside l = true → ∀ A ∈ l, 5000000 ≤ A ∧ A ≤ 9999999
  | [], _, _, h => by simp at h
  | B :: l, h, A, hA => by
      simp only [inside, Bool.and_eq_true, Nat.ble_eq] at h
      rcases List.mem_cons.1 hA with rfl | hA
      exacts [h.1, inside_sound h.2 A hA]

lemma unfoldA_eq {H : List ℕ} (hH : H.length = 121) : unfoldA H = vals 240 (tab 240 H) := by
  apply List.ext_getElem
  · simp [unfoldA, vals_len, hH]
  · intro i h1 h2
    have hi : i < 240 := by simpa [vals_len] using h2
    simp only [unfoldA, vals, List.getElem_append, List.getElem_map, List.getElem_range, List.length_take, hH]
    split_ifs with h
    · have h : i < 120 := by omega
      rw [List.getElem_take]
      unfold tab WeightedWinners.fold
      rw [← List.getD_eq_getElem _ 0]; congr 1; omega
    · have h : 120 ≤ i := by omega
      rw [List.getElem_reverse, List.getElem_drop]
      unfold tab WeightedWinners.fold
      rw [← List.getD_eq_getElem _ 0]; congr 1
      simp only [List.length_drop, hH]; omega

end ReflectedRepairs
