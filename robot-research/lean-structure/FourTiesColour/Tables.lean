import FourTiesColour.TabData
import FourTiesColour.Round
import PromotedCentres.Check
import MarkedComparisons.Statement

/-!
# The tables are right
-/

namespace FourTiesColour

open WeightedWinners Real

set_option maxRecDepth 20000

/-- The cosines at `i π/384`, `0 ≤ i ≤ 192`. -/
def cosL : List (ℕ × ℕ × ℕ × ℕ) := (10 ^ 15, 10 ^ 15, 0, 0) :: cos384

lemma hh384 : hh 384 = π / 384 := by unfold hh; norm_num

lemma hh_sq : hh 384 ^ 2 ≤ 6.6935e-5 := by
  have h1 := pi_pos
  have h2 := pi_lt_d4
  rw [hh384, div_pow]
  have : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ h1.le h2.le 2
  rw [div_le_iff₀ (by norm_num)]
  norm_num at this ⊢; linarith

lemma cos_384 : (9999665339174011034576028 / 10 ^ 25 : ℝ) ≤ cos (π / 384) ∧
    cos (π / 384) ≤ 9999665339174011034576048 / 10 ^ 25 := by
  have h6 := cos_192
  have h7 := cos_half (a := 9999665339174011034576028 / 10 ^ 25) (b := 9999665339174011034576048 / 10 ^ 25) (m := 192)
    (by norm_num) (by norm_num at h6 ⊢; exact h6) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h7 ⊢; exact h7

lemma one384_ok : Enc (10 ^ 15) (hh 384) 1 one384 := by
  have hπ := pi_pos
  obtain ⟨c1, c2⟩ := cos_384
  have s0 : 0 ≤ sin (π / 384) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have sq := sin_sq_add_cos_sq (π / 384)
  have c0 : 0 ≤ cos (π / 384) := le_trans (by norm_num) c1
  have q1 := pow_le_pow_left₀ (by norm_num) c1 2
  have q2 := pow_le_pow_left₀ c0 c2 2
  have e : ((1:ℕ):ℝ) * hh 384 = π / 384 := by rw [hh384]; norm_num
  constructor <;> rw [e] <;> norm_num [one384]
  · norm_num at c1; linarith
  · norm_num at c2; linarith
  · have : (one384.2.2.1 : ℝ) / 10 ^ 15 ≤ sin (π / 384) := by
      refine le_of_sq_le_sq ?_ s0
      norm_num [one384] at q2 ⊢; linarith
    norm_num [one384] at this; linarith
  · have : sin (π / 384) ≤ (one384.2.2.2 : ℝ) / 10 ^ 15 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      norm_num [one384] at q1 ⊢; linarith
    norm_num [one384] at this; linarith

theorem cosL_len : cosL.length = 193 := by decide +kernel

theorem cosL_ok : ∀ i (hi : i < cosL.length), Enc (10 ^ 15) (hh 384) i cosL[i] := by
  intro i hi
  have := steps_sound (P := 10 ^ 15) (by norm_num) one384_ok cos384 (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => ?_) i hi
  · rw [zero_add] at this; exact this
  · have hl : cos384.length = 192 := by decide +kernel
    rw [hl, zero_add] at hj
    have hj' : (j : ℝ) ≤ 192 := by exact_mod_cast hj
    have hπ := pi_pos
    refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have : 0 ≤ (j : ℝ) * hh 384 := by rw [hh384]; positivity
      linarith
    · rw [hh384]; nlinarith

/-! ### Interpolation -/

theorem up_one {g : ℝ → ℝ} {T : ℤ → ℕ} {e : ℝ}
    (hi : ∀ a w : ℝ, 0 ≤ w → w ≤ 1 → g (a + w) ≤ ((1 - w) * g a + w * g (a + 1)) + e)
    (hT : ∀ k : ℤ, g k + e ≤ T k) : Up g T := by
  intro x
  have t0 := Int.fract_nonneg x
  have t1 := (Int.fract_lt_one x).le
  have h := hi ⌊x⌋ (Int.fract x) t0 t1
  rw [Int.floor_add_fract] at h
  have h1 := mul_le_mul_of_nonneg_left (hT ⌊x⌋) (sub_nonneg.2 t1)
  have h2 := mul_le_mul_of_nonneg_left (hT (⌊x⌋ + 1)) t0
  push_cast at h2
  unfold lin
  nlinarith

/-- A trigonometric sum with two frequencies. -/
theorem cos_interp (A B C ω : ℝ) (a w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    let g := fun x => A + B * cos (ω * x) + C * cos (2 * ω * x)
    g (a + w) ≤ ((1 - w) * g a + w * g (a + 1)) + (|B| + 4 * |C|) * ω ^ 2 / 8 := by
  intro g
  have c : ∀ v x : ℝ, HasDerivAt (fun x => v * x) v x := fun v x => by simpa using (hasDerivAt_id x).const_mul v
  have d1 : ∀ x, HasDerivAt g (-(B * ω) * sin (ω * x) - (C * (2 * ω)) * sin (2 * ω * x)) x := fun x => by
    refine (((((hasDerivAt_cos _).comp x (c ω x)).const_mul B).const_add A).add
      (((hasDerivAt_cos _).comp x (c (2 * ω) x)).const_mul C)).congr_deriv ?_
    ring
  have d2 : ∀ x, HasDerivAt (fun x => -(B * ω) * sin (ω * x) - (C * (2 * ω)) * sin (2 * ω * x))
      (-(B * ω ^ 2) * cos (ω * x) - (C * (4 * ω ^ 2)) * cos (2 * ω * x)) x := fun x => by
    refine ((((hasDerivAt_sin _).comp x (c ω x)).const_mul (-(B * ω))).sub
      (((hasDerivAt_sin _).comp x (c (2 * ω) x)).const_mul (C * (2 * ω)))).congr_deriv ?_
    ring
  have := interp (C := (|B| + 4 * |C|) * ω ^ 2) d1 d2 (fun x => by
    have b1 : |-(B * ω ^ 2) * cos (ω * x)| ≤ |B| * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ω)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    have b2 : |C * (4 * ω ^ 2) * cos (2 * ω * x)| ≤ |C| * (4 * ω ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 4 * ω ^ 2 by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    refine (abs_sub _ _).trans ?_
    linarith) a 1 w w0 w1
  have := (abs_le.1 this).2
  rw [mul_one] at this
  linarith

/-! ### Values -/

/-- An even function with the period `m` on the integers is known from its values on `0 … m/2`. -/
theorem tab_le {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} (gp : ∀ (q : ℤ) (x : ℝ), g (q * m + x) = g x) (ge : ∀ x, g (-x) = g x)
    {H : List ℕ} (hl : m < 2 * H.length) (h : ∀ i < H.length, g i ≤ H.getD i 0) (k : ℤ) : g k ≤ tab m H k := by
  have i2 := fold_le (m := m) k
  have iH : fold m k < H.length := by omega
  refine le_trans (le_of_eq ?_) (h _ iH)
  obtain ⟨q, h | h⟩ := fold_cases hm k
  · have h' : (k:ℝ) = q * m + fold m k := by exact_mod_cast h
    rw [h', gp]
  · have h1 : (k:ℝ) = q * m - fold m k := by exact_mod_cast h
    have h' : (k:ℝ) = q * m + -(fold m k) := by rw [h1]; ring
    rw [h', gp, ge]

/-- A check for all entries: the entry `i` of `H` against the cosine at `s i`. -/
def chk (f : ℕ × ℕ × ℕ × ℕ → ℕ → Bool) (s : ℕ) (H : List ℕ) : Bool :=
  (List.range H.length).all fun i => Nat.blt (s * i) 193 && f (cosL.getD (s * i) (0, 0, 0, 0)) (H.getD i 0)

theorem chk_get {f : ℕ × ℕ × ℕ × ℕ → ℕ → Bool} {s : ℕ} {H : List ℕ} (h : chk f s H = true) {i : ℕ} (hi : i < H.length) :
    ∃ e, Enc (10 ^ 15) (hh 384) (s * i) e ∧ f e (H.getD i 0) = true ∧ 0 ≤ cos ((s * i : ℕ) * hh 384) := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.and_eq_true, Nat.blt_eq] at this
  have hl : s * i < cosL.length := by rw [cosL_len]; exact this.1
  refine ⟨_, ?_, this.2, ?_⟩
  · rw [List.getD_eq_getElem _ _ hl]; exact cosL_ok _ hl
  · have hj' : ((s * i : ℕ) : ℝ) ≤ 192 := by exact_mod_cast Nat.lt_succ_iff.1 this.1
    have hπ := pi_pos
    have p : 0 ≤ ((s * i : ℕ) : ℝ) * hh 384 := by rw [hh384]; positivity
    refine cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) ?_
    rw [hh384]; nlinarith

lemma n384 (x : ℝ) (q : ℤ) : (q * (384 : ℕ) + x) * hh 384 = q * π + x * hh 384 := by rw [hh384]; push_cast; ring

/-- From the cells of half a period to all. -/
theorem fold_cells {N m : ℕ} (hN : N = 2 * m) (hm : 0 < m) {g : ℝ → ℝ} (gp : ∀ (q : ℤ) (x : ℝ), g (q * N + x) = g x)
    (ge : ∀ x, g (-x) = g x) {H : List ℕ} {R : ℝ → ℝ → Prop}
    (h : ∀ i < m, ∀ w : ℝ, 0 ≤ w → w ≤ 1 → R ((1 - w) * H.getD i 0 + w * H.getD (i + 1) 0) (g (i + w))) (x : ℝ) :
    R (lin (fun k => (tab N H k : ℝ)) x) (g x) := by
  have t0 := Int.fract_nonneg x
  have t1 := (Int.fract_lt_one x).le
  have hx := Int.floor_add_fract x
  unfold lin
  set k := ⌊x⌋
  set t := Int.fract x
  have n0 : (0:ℤ) < N := by omega
  have k1 := Int.emod_nonneg k n0.ne'
  have k2 := Int.emod_lt_of_pos k n0
  have k3 := Int.emod_add_mul_ediv k N
  set q := k / N
  have k3r : (k:ℝ) = q * N + ((k % N : ℤ) : ℝ) := by exact_mod_cast (by linarith [mul_comm q (N:ℤ)] : k = q * N + k % N)
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le k1
  rw [hp] at k1 k2 k3 k3r
  have k4 : (k + 1) % N = if p + 1 = N then 0 else (p:ℤ) + 1 := by
    have : k + 1 = (p + 1 : ℤ) + N * q := by linarith
    rw [this, Int.add_mul_emod_self_left]
    split_ifs with h
    · rw [show (p:ℤ) + 1 = N by exact_mod_cast h, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have f1 : fold N k = min p (N - p) := by unfold fold; rw [hp]; simp
  have f2 : fold N (k + 1) = if p + 1 = N then 0 else min (p + 1) (N - (p + 1)) := by
    unfold fold; rw [k4]; split_ifs with h
    · simp
    · rw [show ((p:ℤ) + 1).toNat = p + 1 by omega]
  unfold tab
  simp only [f1, f2]
  rcases lt_or_ge p m with h' | h'
  · have := h p h' t t0 t1
    rw [ite_eq_right (by omega), show min p (N - p) = p by omega, show min (p + 1) (N - (p + 1)) = p + 1 by omega,
      ← hx, k3r, show (q:ℝ) * N + ((p:ℤ):ℝ) + t = q * N + (p + t) by push_cast; ring, gp]
    exact this
  · have := h (N - 1 - p) (by omega) (1 - t) (by linarith) (by linarith)
    have c : ((N - 1 - p : ℕ) : ℝ) = N - 1 - p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have e2 : (if p + 1 = N then 0 else min (p + 1) (N - (p + 1))) = N - 1 - p := by split_ifs <;> omega
    have e3 : g x = g (((N - 1 - p : ℕ) : ℝ) + (1 - t)) := by
      rw [← ge, ← gp (q + 1)]; congr 1; rw [← hx, k3r, c]; push_cast; ring
    rw [e2, show min p (N - p) = N - 1 - p + 1 by omega, e3]
    convert this using 1; ring

/-! ### Waves -/

/-- The chord of a wave, with a bound of the second derivative in one cell. -/
theorem wave_cell {r a h c : ℝ} (h0 : 0 ≤ h) (hc : ∀ s, a ≤ s → s ≤ a + h → -c ≤ wave'' r s) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    wave r (a + w * h) ≤ (1 - w) * wave r a + w * wave r (a + h) + c / 2 * (w * (1 - w) * h ^ 2) := by
  have cv : ConvexOn ℝ (Set.Icc a (a + h)) fun x => wave r x + c / 2 * x ^ 2 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := fun x => wave' r x + c * x) (f'' := fun x => wave'' r x + c)
      ?_ (fun x _ => ?_) (fun x _ => ?_) fun x hx => ?_
    · exact ((continuous_wave r).add (by fun_prop)).continuousOn
    · refine ((hasDerivAt_wave r x).add (((hasDerivAt_id x).pow 2).const_mul (c / 2))).hasDerivWithinAt.congr_deriv ?_
      simp; ring
    · refine ((hasDerivAt_wave' r x).add ((hasDerivAt_id x).const_mul c)).hasDerivWithinAt.congr_deriv ?_
      simp
    · rw [interior_Icc] at hx
      linarith [hc x hx.1.le hx.2.le]
  have := cv.2 (x := a) (y := a + h) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at this
  rw [show (1 - w) * a + w * (a + h) = a + w * h by ring] at this
  nlinarith

/-- The second derivative, from bounds of the cosine. -/
theorem wave2_ge {r y0 y1 c s : ℝ} (hr : 0 ≤ r) (c0 : 0 ≤ c) (h0 : 0 ≤ y0) (h1 : y0 ≤ r * cos s) (h2 : r * cos s ≤ y1)
    (h : (y1 * (1 + 3 * r ^ 2 - 2 * y0 ^ 2)) ^ 2 ≤ c ^ 2 * (1 + y0 ^ 2) ^ 5) : -c ≤ wave'' r s := by
  have p := root_pos (r * cos s)
  have q : √(1 + (r * cos s) ^ 2) ^ 2 = 1 + (r * cos s) ^ 2 := sq_sqrt (by positivity)
  have yr : r * cos s ≤ r := mul_le_of_le_one_right hr (cos_le_one s)
  unfold wave''
  set R := √(1 + (r * cos s) ^ 2)
  set y := r * cos s
  have y0' : 0 ≤ y := h0.trans h1
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ (pow_pos p 5)]
  have s0 : y0 ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h0 h1 2
  have s1 : y ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ y0' yr 2
  have b1 : y * (1 + 3 * r ^ 2 - 2 * y ^ 2) ≤ y1 * (1 + 3 * r ^ 2 - 2 * y0 ^ 2) := by
    refine mul_le_mul h2 (by linarith) (by nlinarith [sq_nonneg r]) (y0'.trans h2)
  refine b1.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  refine h.trans ?_
  rw [mul_pow, show (R ^ 5) ^ 2 = (R ^ 2) ^ 5 by ring, q]
  gcongr

theorem curv_alg {a b P y z q : ℝ} (b0 : 0 < b) (P0 : 0 < P)
    (h : (a * y) ^ 2 * ((b * P) ^ 2 + 3 * (a * P) ^ 2 - 2 * (a * z) ^ 2) ^ 2 * (b * P) ^ 4 * 66935 ^ 2 ≤
        640000 * q ^ 2 * ((b * P) ^ 2 + (a * z) ^ 2) ^ 5) :
    (a / b * (y / P) * (1 + 3 * (a / b) ^ 2 - 2 * (a / b * (z / P)) ^ 2)) ^ 2 ≤ (8 * q / 669.35) ^ 2 * (1 + (a / b * (z / P)) ^ 2) ^ 5 := by
  have B : 0 < b * P := mul_pos b0 P0
  have e1 : a / b * (y / P) * (1 + 3 * (a / b) ^ 2 - 2 * (a / b * (z / P)) ^ 2) =
      (a * y) * ((b * P) ^ 2 + 3 * (a * P) ^ 2 - 2 * (a * z) ^ 2) * (b * P) ^ 2 / (b * P) ^ 5 := by
    field_simp
  have e2 : 1 + (a / b * (z / P)) ^ 2 = ((b * P) ^ 2 + (a * z) ^ 2) / (b * P) ^ 2 := by field_simp
  have e3 : (8 * q / 669.35) ^ 2 = 640000 * q ^ 2 / 66935 ^ 2 := by ring
  rw [e1, e2, e3, div_pow, div_pow]
  rw [show ((b * P) ^ 5) ^ 2 = (b * P) ^ 10 by ring, show ((b * P) ^ 2) ^ 5 = (b * P) ^ 10 by ring, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq (by ring)) h

/-- `k`: the cell, `q` its error, `t`, `t'` the entries at its ends. -/
def wcOK (P a b : ℕ) (e e' : ℕ × ℕ × ℕ × ℕ) (q t t' : ℕ) : Bool :=
  upOK P a b e (t - q + 375) && upOK P a b e' (t' - q + 375) && Nat.ble q t && Nat.ble q t' &&
  Nat.ble (2 * (a * e'.1) ^ 2) ((b * P) ^ 2 + 3 * (a * P) ^ 2) &&
  Nat.ble ((a * e.2.1) ^ 2 * ((b * P) ^ 2 + 3 * (a * P) ^ 2 - 2 * (a * e'.1) ^ 2) ^ 2 * (b * P) ^ 4 * 66935 ^ 2)
    (640000 * q ^ 2 * ((b * P) ^ 2 + (a * e'.1) ^ 2) ^ 5)

theorem wc_curve {P a b : ℕ} (hP : 0 < P) (hb : 0 < b) {k : ℕ} (hk : k < 192) {e e' : ℕ × ℕ × ℕ × ℕ} {q : ℕ}
    (h5 : 2 * (a * e'.1) ^ 2 ≤ (b * P) ^ 2 + 3 * (a * P) ^ 2)
    (h6 : (a * e.2.1) ^ 2 * ((b * P) ^ 2 + 3 * (a * P) ^ 2 - 2 * (a * e'.1) ^ 2) ^ 2 * (b * P) ^ 4 * 66935 ^ 2 ≤
      640000 * q ^ 2 * ((b * P) ^ 2 + (a * e'.1) ^ 2) ^ 5) (he : Enc P (hh 384) k e) (he' : Enc P (hh 384) (k + 1) e') (s : ℝ)
    (s0 : k * hh 384 ≤ s) (s1 : s ≤ k * hh 384 + hh 384) : -(8 * q / 669.35) ≤ wave'' ((a : ℝ) / b) s := by
  have hπ := pi_pos
  have hp := hh_pos (n := 384) (by norm_num)
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have end' : ((k + 1 : ℕ) : ℝ) * hh 384 ≤ π / 2 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ 192 := by exact_mod_cast hk
    rw [hh384]; nlinarith
  have k0 : 0 ≤ (k : ℝ) * hh 384 := by positivity
  have k1 : ((k + 1 : ℕ) : ℝ) * hh 384 = k * hh 384 + hh 384 := by push_cast; ring
  have r0 : 0 ≤ (a : ℝ) / b := by positivity
  have c1 : cos s ≤ cos (k * hh 384) := cos_le_cos_of_nonneg_of_le_pi k0 (by linarith) s0
  have c2 : cos (((k + 1 : ℕ) : ℝ) * hh 384) ≤ cos s := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by rw [k1]; exact s1)
  have cl := he'.cl
  have ch := he.ch
  have d1 : (e'.1 : ℝ) / P ≤ cos s := by rw [div_le_iff₀ P0]; linarith [mul_le_mul_of_nonneg_left c2 P0.le]
  have d2 : cos s ≤ (e.2.1 : ℝ) / P := by rw [le_div_iff₀ P0]; linarith [mul_le_mul_of_nonneg_left c1 P0.le]
  have q0 : (0:ℝ) ≤ 8 * q / 669.35 := by positivity
  have z0 : (0:ℝ) ≤ (a : ℝ) / b * (e'.1 / P) := by positivity
  have h6' := (Nat.cast_le (α := ℝ)).2 h6
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow (_ - _), Nat.cast_sub h5] at h6'
  push_cast at h6'
  exact wave2_ge (y0 := (a : ℝ) / b * (e'.1 / P)) (y1 := (a : ℝ) / b * (e.2.1 / P)) r0 q0 z0
      (mul_le_mul_of_nonneg_left d1 r0) (mul_le_mul_of_nonneg_left d2 r0) (curv_alg b0 P0 (by norm_num at h6' ⊢; exact h6'))

theorem wcOK_sound {P a b : ℕ} (hP : 0 < P) (hb : 0 < b) {k : ℕ} (hk : k < 192) {e e' : ℕ × ℕ × ℕ × ℕ} {q t t' : ℕ}
    (h : wcOK P a b e e' q t t' = true) (he : Enc P (hh 384) k e) (he' : Enc P (hh 384) (k + 1) e') {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    10 ^ 7 * |wave ((a : ℝ) / b) ((k + w) * hh 384)| ≤ (1 - w) * t + w * t' := by
  have hπ := pi_pos
  have hp := hh_pos (n := 384) (by norm_num)
  have hq := hh_sq
  simp only [wcOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have end' : ((k + 1 : ℕ) : ℝ) * hh 384 ≤ π / 2 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ 192 := by exact_mod_cast hk
    rw [hh384]; nlinarith
  have k0 : 0 ≤ (k : ℝ) * hh 384 := by positivity
  have k1 : ((k + 1 : ℕ) : ℝ) * hh 384 = k * hh 384 + hh 384 := by push_cast; ring
  have cp : ∀ s, k * hh 384 ≤ s → s ≤ k * hh 384 + hh 384 → 0 ≤ cos s := fun s s0 s1 =>
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have u1 := up_sound hP hb h1 (cp _ le_rfl (by linarith)) he.ch
  have u2 := up_sound hP hb h2 (by rw [k1]; exact cp _ (by linarith) le_rfl) he'.ch
  push_cast [Nat.cast_sub h3, Nat.cast_sub h4] at u1 u2
  set r : ℝ := (a : ℝ) / b with hr
  have r0 : 0 ≤ r := by positivity
  have cell := wave_cell (r := r) (a := k * hh 384) (h := hh 384) (c := 8 * q / 669.35) hp.le
    (wc_curve hP hb hk h5 h6 he he') w0 w1
  clear h6 h5 h1 h2
  have pos : 0 ≤ wave r (k * hh 384 + w * hh 384) := by
    have := cp (k * hh 384 + w * hh 384) (le_add_of_nonneg_right (mul_nonneg w0 hp.le)) (add_le_add le_rfl (mul_le_of_le_one_left hp.le w1))
    unfold wave; positivity
  rw [show ((k:ℝ) + w) * hh 384 = k * hh 384 + w * hh 384 by ring, abs_of_nonneg pos]
  have g1 := (le_abs_self (wave r (k * hh 384)))
  have g2 := (le_abs_self (wave r (((k + 1 : ℕ) : ℝ) * hh 384)))
  rw [k1] at g2
  rw [show ((k:ℝ) + 1) * hh 384 = k * hh 384 + hh 384 by ring] at u2
  have w2 : 0 ≤ 1 - w := by linarith
  have m1 := mul_le_mul_of_nonneg_left (show 10 ^ 7 * wave r (k * hh 384) + q ≤ t by linarith) w2
  have m2 := mul_le_mul_of_nonneg_left (show 10 ^ 7 * wave r (k * hh 384 + hh 384) + q ≤ t' by linarith) w0
  have m3 : 10 ^ 7 * (8 * q / 669.35 / 2 * (w * (1 - w) * hh 384 ^ 2)) ≤ q := by
    have a1 : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
    have a2 : 0 ≤ w * (1 - w) := mul_nonneg w0 w2
    have a3 : w * (1 - w) * hh 384 ^ 2 ≤ 1 / 4 * 6.6935e-5 := mul_le_mul a1 hq (sq_nonneg _) (by norm_num)
    have a4 := mul_le_mul_of_nonneg_left a3 (show (0:ℝ) ≤ 10 ^ 7 * (8 * q / 669.35 / 2) by positivity)
    refine le_trans (le_of_eq (by ring)) (a4.trans (le_of_eq ?_))
    ring
  linarith

/-- All cells. -/
def allCells (f : ℕ → Bool) (n : ℕ) : Bool := (List.range n).all f

theorem allCells_get {f : ℕ → Bool} {n : ℕ} (h : allCells f n = true) {i : ℕ} (hi : i < n) : f i = true :=
  List.all_eq_true.1 h i (List.mem_range.2 hi)

theorem encL {i : ℕ} (hi : i ≤ 192) : Enc (10 ^ 15) (hh 384) i (cosL.getD i (0, 0, 0, 0)) := by
  have hl : i < cosL.length := by rw [cosL_len]; omega
  rw [List.getD_eq_getElem _ _ hl]; exact cosL_ok _ hl

theorem wave_tab {a b : ℕ} (hb : 0 < b) {H Q : List ℕ}
    (h : allCells (fun i => wcOK (10 ^ 15) a b (cosL.getD i (0, 0, 0, 0)) (cosL.getD (i + 1) (0, 0, 0, 0)) (Q.getD i 0) (H.getD i 0)
      (H.getD (i + 1) 0)) 192 = true) :
    Up (fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 384)|) (tab 384 H) := by
  refine fold_cells (N := 384) (m := 192) (by norm_num) (by norm_num) (g := fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 384)|)
    (R := fun u v => v ≤ u) (fun q x => ?_) (fun x => ?_) fun i hi w w0 w1 => ?_
  · rw [n384, wave_congr _ (abs_cos_int q (x * hh 384))]
  · rw [neg_mul, wave_even]
  · have e := encL (i := i + 1) (by omega)
    push_cast at e
    exact wcOK_sound (by norm_num) hb hi (allCells_get h hi) (encL (by omega)) (by exact_mod_cast e) w0 w1

theorem low_tab {a b a' b' : ℕ} (hb : 0 < b) (hb' : 0 < b') {H : List ℕ} (hl : H.length = 193)
    (h : PromotedCentres.cells (10 ^ 15) a b a' b' cosL (H.map (10 * ·)) = true) :
    Dn (fun x => 10 ^ 7 * PromotedCentres.glow ((a : ℝ) / b) ((a' : ℝ) / b') (x * hh 384)) (tab 384 H) := by
  have L := PromotedCentres.lowTab (n := 384) (m := 192) (by norm_num) (by norm_num) (by norm_num) hb hb' cosL_ok h (by simpa using hl)
  intro x
  have := L.low ⌊x⌋ (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x).le
  rw [Int.floor_add_fract] at this
  have e : ∀ k, tab 384 (H.map (10 * ·)) k = 10 * tab 384 H k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 10 * 0 by norm_num, List.getD_map]
  rw [e, e] at this
  unfold lin
  push_cast at this ⊢
  linarith

/-! ### Penalty and reward -/

/-- `pen` between a mate and 45 degrees. -/
theorem pen_tan {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ π / 4) : MarkedComparisons.pen β = max 0 (1 - √2 * tan β) := by
  have hπ := pi_pos
  have c0 : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have s0 : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have d0 : 0 ≤ cos (2 * β) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  unfold MarkedComparisons.pen MarkedComparisons.pn
  rw [abs_of_nonneg d0]
  congr 2
  have sq := sin_sq_add_cos_sq β
  have e : 2 * (1 - cos (2 * β)) / (1 + cos (2 * β)) = 2 * tan β ^ 2 := by
    rw [cos_two_mul, tan_eq_sin_div_cos, div_pow, show 1 + (2 * cos β ^ 2 - 1) = 2 * cos β ^ 2 by ring,
      show 1 - (2 * cos β ^ 2 - 1) = 2 * sin β ^ 2 by linear_combination (-2) * sq]
    field_simp
  rw [e, sqrt_mul (by norm_num), sqrt_sq]
  rw [tan_eq_sin_div_cos]; positivity

/-- The tangent of the tangent lies below. -/
theorem tan_ge {a u : ℝ} (h0 : 0 ≤ a) (hu : 0 ≤ u) (h1 : a + u ≤ π / 4) : tan a + (1 + tan a ^ 2) * u ≤ tan (a + u) := by
  have hπ := pi_pos
  have ca : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cu : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cs : 0 < cos (a + u) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sa : 0 ≤ sin a := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have su : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu (by linarith)
  have t := le_tan hu (by linarith : u < π / 2)
  have e1 : tan (a + u) - tan a = sin u / (cos (a + u) * cos a) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_sub_div _ _ cs.ne' ca.ne', ← sin_sub]
    congr 2; ring
  have e2 : 1 + tan a ^ 2 = 1 / cos a ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp; linarith [sin_sq_add_cos_sq a]
  have b1 : cos (a + u) ≤ cos a * cos u := by rw [cos_add]; nlinarith [mul_nonneg sa su]
  have b2 : sin u / (cos a * cos u * cos a) ≤ sin u / (cos (a + u) * cos a) := by
    apply div_le_div_of_nonneg_left su (by positivity)
    exact mul_le_mul_of_nonneg_right b1 ca.le
  have b3 : sin u / (cos a * cos u * cos a) = tan u / cos a ^ 2 := by rw [tan_eq_sin_div_cos]; field_simp
  have b4 : u / cos a ^ 2 ≤ tan u / cos a ^ 2 := div_le_div_of_nonneg_right t (by positivity)
  rw [e2]
  have : 1 / cos a ^ 2 * u = u / cos a ^ 2 := by ring
  linarith

/-- With `τ = s / c ≤ tan`, `√2 ≥ 1.41421`, `π / 384 ≥ 0.00818`: the two ends of a line above the penalty. -/
def pcOK (e : ℕ × ℕ × ℕ × ℕ) (t t' : ℕ) : Bool :=
  Nat.ble (12096 * 10 ^ 5 * e.2.1) (t * 10 ^ 5 * e.2.1 + 12096 * 141421 * e.2.2.1) &&
  Nat.ble (12096 * 10 ^ 10 * e.2.1 ^ 2) (t' * 10 ^ 10 * e.2.1 ^ 2 + 12096 * 141421 * (10 ^ 5 * e.2.2.1 * e.2.1 + 818 * (e.2.1 ^ 2 + e.2.2.1 ^ 2)))

theorem pcOK_sound {k : ℕ} (hk : k < 96) {e : ℕ × ℕ × ℕ × ℕ} {t t' : ℕ} (h : pcOK e t t' = true) (he : Enc (10 ^ 15) (hh 384) k e)
    {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : 12096 * MarkedComparisons.pen ((k + w) * hh 384) ≤ (1 - w) * t + w * t' := by
  have hπ := pi_gt_d4
  have hp := hh_pos (n := 384) (by norm_num)
  have k0 : 0 ≤ (k : ℝ) * hh 384 := by positivity
  have hk' : (k : ℝ) + 1 ≤ 96 := by exact_mod_cast hk
  have end' : (k + w) * hh 384 ≤ π / 4 := by rw [hh384]; nlinarith
  have hh0 : (0.00818 : ℝ) ≤ hh 384 := by rw [hh384]; linarith
  have w2 : 0 ≤ 1 - w := by linarith
  rw [pen_tan (by positivity) end', mul_max_of_nonneg _ _ (by norm_num), mul_zero]
  refine max_le (by positivity) ?_
  have ta := tan_ge (a := k * hh 384) (u := w * hh 384) k0 (by positivity) (by linarith)
  rw [show k * hh 384 + w * hh 384 = (k + w) * hh 384 by ring] at ta
  simp only [pcOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  have c0 : 0 < cos (k * hh 384) := cos_pos_of_mem_Ioo ⟨by linarith, by nlinarith⟩
  have C0 : (0:ℝ) < e.2.1 := lt_of_lt_of_le (by positivity) he.ch
  have S0 : (0:ℝ) ≤ e.2.2.1 := Nat.cast_nonneg _
  have τ0 : (0:ℝ) ≤ e.2.2.1 / e.2.1 := by positivity
  have τ : (e.2.2.1 : ℝ) / e.2.1 ≤ tan (k * hh 384) := by
    rw [tan_eq_sin_div_cos, div_le_div_iff₀ C0 c0]
    have a1 := mul_le_mul_of_nonneg_right he.sl c0.le
    have a2 := mul_le_mul_of_nonneg_left he.ch (le_trans S0 he.sl)
    have P0 : (0:ℝ) < (10 ^ 15 : ℕ) := by norm_num
    refine le_of_mul_le_mul_left ?_ P0
    nlinarith
  have r2 : (1.41421 : ℝ) ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h1' : (12096:ℝ) * (1 - 1.41421 * (e.2.2.1 / e.2.1)) ≤ t := by
    have : (12096:ℝ) * 10 ^ 5 * e.2.1 ≤ t * 10 ^ 5 * e.2.1 + 12096 * 141421 * e.2.2.1 := by exact_mod_cast h1
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 10 ^ 5 * e.2.1 by positivity)
    have q : (e.2.2.1 : ℝ) / e.2.1 * e.2.1 = e.2.2.1 := div_mul_cancel₀ _ C0.ne'
    linear_combination this - 12096 * 1.41421 * 10 ^ 5 * q
  have h2' : (12096:ℝ) * (1 - 1.41421 * (e.2.2.1 / e.2.1 + (1 + (e.2.2.1 / e.2.1) ^ 2) * 0.00818)) ≤ t' := by
    have : (12096:ℝ) * 10 ^ 10 * e.2.1 ^ 2 ≤ t' * 10 ^ 10 * e.2.1 ^ 2 +
        12096 * 141421 * (10 ^ 5 * e.2.2.1 * e.2.1 + 818 * (e.2.1 ^ 2 + e.2.2.1 ^ 2)) := by exact_mod_cast h2
    refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 10 ^ 10 * e.2.1 ^ 2 by positivity)
    have q : (e.2.2.1 : ℝ) / e.2.1 * e.2.1 = e.2.2.1 := div_mul_cancel₀ _ C0.ne'
    generalize (e.2.2.1 : ℝ) / e.2.1 = τ at *
    rw [← q] at this
    nlinarith
  generalize (e.2.2.1 : ℝ) / e.2.1 = τ' at *
  set T := tan (k * hh 384)
  have T0 : 0 ≤ T := τ0.trans τ
  have mid : τ' + (1 + τ' ^ 2) * (w * 0.00818) ≤ tan ((k + w) * hh 384) := by
    refine le_trans (add_le_add τ ?_) ta
    refine mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left hh0 w0) (by positivity) (by positivity)
  have mid2 : 1.41421 * (τ' + (1 + τ' ^ 2) * (w * 0.00818)) ≤ √2 * tan ((k + w) * hh 384) :=
    mul_le_mul r2 mid (by positivity) (by positivity)
  have m1 := mul_le_mul_of_nonneg_left h1' w2
  have m2 := mul_le_mul_of_nonneg_left h2' w0
  nlinarith

theorem pen_tab {H : List ℕ} (h : allCells (fun i => pcOK (cosL.getD i (0, 0, 0, 0)) (H.getD i 0) (H.getD (i + 1) 0)) 96 = true) :
    Up (fun x => 12096 * MarkedComparisons.pen (x * hh 384)) (tab 192 H) := by
  refine fold_cells (N := 192) (m := 96) (by norm_num) (by norm_num) (g := fun x => 12096 * MarkedComparisons.pen (x * hh 384))
    (R := fun u v => v ≤ u) (fun q x => ?_) (fun x => ?_) fun i hi w w0 w1 => ?_
  · unfold MarkedComparisons.pen
    rw [show 2 * ((q * (192 : ℕ) + x) * hh 384) = q * π + 2 * (x * hh 384) by rw [hh384]; push_cast; ring, abs_cos_int]
  · unfold MarkedComparisons.pen
    rw [show 2 * (-x * hh 384) = -(2 * (x * hh 384)) by ring, cos_neg]
  · exact pcOK_sound hi (allCells_get h hi) (encL (by omega)) w0 w1

/-- A table for `p |cos| + 1`. -/
theorem cos_tab {p : ℕ} (hp : (p : ℝ) * 6.6935e-5 / 8 ≤ 1) {H : List ℕ} (hl : H.length = 193)
    (h : chk (fun e t => Nat.ble (p * e.2.1 + 10 ^ 15) (t * 10 ^ 15)) 1 H = true) :
    Up (fun x => p * |cos (x * hh 384)|) (tab 384 H) := by
  have hq := hh_sq
  refine up_one (e := 1) (fun a w w0 w1 => ?_) fun k => ?_
  · have i := interp (C := 1) hasDerivAt_cos (fun x => (hasDerivAt_sin x).neg) (fun x => by rw [abs_neg]; exact abs_cos_le_one x)
      (a * hh 384) (hh 384) w w0 w1
    rw [show a * hh 384 + w * hh 384 = (a + w) * hh 384 by ring, show a * hh 384 + hh 384 = (a + 1) * hh 384 by ring] at i
    have t := abs_le.1 i
    set A := cos (a * hh 384)
    set B := cos ((a + 1) * hh 384)
    have w2 : 0 ≤ 1 - w := by linarith
    have tri : |cos ((a + w) * hh 384)| ≤ (1 - w) * |A| + w * |B| + 1 / 8 * hh 384 ^ 2 := by
      have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w2
      have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w2
      have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w0
      have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w0
      rw [abs_le]; constructor <;> linarith [t.1, t.2]
    have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have m := mul_le_mul_of_nonneg_left tri p0
    have m2 := mul_le_mul_of_nonneg_left hq p0
    linarith
  · refine tab_le (m := 384) (by norm_num) (g := fun x => p * |cos (x * hh 384)| + 1) (fun q x => ?_) (fun x => ?_) (by omega)
      (fun i hi => ?_) k
    · rw [n384, abs_cos_int]
    · rw [neg_mul, cos_neg]
    · obtain ⟨e, e1, e2, e3⟩ := chk_get h hi
      rw [one_mul] at e1 e3
      rw [Nat.ble_eq] at e2
      have e2 : (p:ℝ) * e.2.1 + 10 ^ 15 ≤ H.getD i 0 * 10 ^ 15 := by exact_mod_cast e2
      have ch := mul_le_mul_of_nonneg_left e1.ch (Nat.cast_nonneg (α := ℝ) p)
      push_cast at ch
      rw [abs_of_nonneg e3]
      linarith

/-- A table for `(p c² + q c⁴) + e`, `c` the cosine at `s x`. -/
def polOK (p q e : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble (p * c.2.1 ^ 2 * (10 ^ 15) ^ 2 + q * c.2.1 ^ 4 + e * (10 ^ 15) ^ 4) (t * (10 ^ 15) ^ 4)

theorem pol_tab {p q e : ℕ} {s m : ℕ} (hs : s * m = 384) {H : List ℕ} (hl : m < 2 * H.length)
    (h : chk (polOK p q e) s H = true)
    (he : ((p : ℝ) / 2 + q / 2 + 4 * (q / 8)) * (2 * s) ^ 2 * 6.6935e-5 / 8 ≤ e) :
    Up (fun x => p * cos (s * (x * hh 384)) ^ 2 + q * cos (s * (x * hh 384)) ^ 4) (tab m H) := by
  have m0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h; · simp [h] at hs
                        exact h
  have hsm : (s : ℝ) * m = 384 := by exact_mod_cast hs
  have expand : ∀ y : ℝ, p * cos y ^ 2 + q * cos y ^ 4 =
      ((p : ℝ) / 2 + 3 * q / 8) + (p / 2 + q / 2) * cos (2 * y) + q / 8 * cos (2 * (2 * y)) := fun y => by
    rw [cos_two_mul (2 * y), cos_two_mul]; ring
  have hq := hh_sq
  refine up_one (e := e) (fun a w w0 w1 => ?_) fun k => ?_
  · have := cos_interp ((p : ℝ) / 2 + 3 * q / 8) (p / 2 + q / 2) (q / 8) (2 * (s * hh 384)) a w w0 w1
    simp only at this ⊢
    rw [expand, expand, expand]
    have k1 : ∀ x : ℝ, 2 * (s * hh 384) * x = 2 * (s * (x * hh 384)) := fun x => by ring
    have k2 : ∀ x : ℝ, 2 * (2 * (s * hh 384)) * x = 2 * (2 * (s * (x * hh 384))) := fun x => by ring
    rw [k1, k1, k1, k2, k2, k2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this
    refine this.trans (add_le_add le_rfl (le_trans ?_ he))
    have : (2 * (s * hh 384)) ^ 2 = (2 * s) ^ 2 * hh 384 ^ 2 := by ring
    rw [this, ← mul_assoc]
    gcongr
  · refine tab_le m0 (g := fun x => p * cos (s * (x * hh 384)) ^ 2 + q * cos (s * (x * hh 384)) ^ 4 + e)
      (fun z x => ?_) (fun x => ?_) hl (fun i hi => ?_) k
    · have ab : |cos (s * ((z * m + x) * hh 384))| = |cos (s * (x * hh 384))| := by
        rw [← abs_cos_int z (s * (x * hh 384)), hh384]; congr 2
        linear_combination (z * π / 384) * hsm
      have s2 := (sq_eq_sq_iff_abs_eq_abs _ _).2 ab
      rw [show ∀ c : ℝ, c ^ 4 = (c ^ 2) ^ 2 by intro c; ring, s2]; ring
    · rw [show (s : ℝ) * (-x * hh 384) = -(s * (x * hh 384)) by ring, cos_neg]
    · obtain ⟨c, e1, e2, e3⟩ := chk_get h hi
      rw [polOK, Nat.ble_eq] at e2
      have e2' : (p : ℝ) * c.2.1 ^ 2 * (10 ^ 15) ^ 2 + q * c.2.1 ^ 4 + e * (10 ^ 15) ^ 4 ≤ (H.getD i 0) * (10 ^ 15) ^ 4 := by
        exact_mod_cast e2
      have e4 := e1.ch
      rw [show (s : ℝ) * (i * hh 384) = ((s * i : ℕ) : ℝ) * hh 384 by push_cast; ring]
      set y := cos (((s * i : ℕ) : ℝ) * hh 384)
      push_cast at e4
      have p2 := pow_le_pow_left₀ (by positivity) e4 2
      have p4 := pow_le_pow_left₀ (by positivity) e4 4
      refine le_of_mul_le_mul_right (le_trans ?_ e2') (show (0 : ℝ) < (10 ^ 15) ^ 4 by positivity)
      have m1 := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ p * (10 ^ 15) ^ 2 by positivity)
      have m2 := mul_le_mul_of_nonneg_left p4 (show (0 : ℝ) ≤ q by positivity)
      linarith

end FourTiesColour
