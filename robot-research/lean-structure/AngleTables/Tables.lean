import AngleTables.TabData
import AngleTables.Round
import MarkedComparisons.Tangent

/-!
# The tables are right
-/

namespace AngleTables

open WeightedWinners Real
open TurnsHarmonic (F2 jc js)
open MarkedComparisons (pen pn pen_eq)

set_option maxRecDepth 20000

/-- The cosines at `i π/768`, `0 ≤ i ≤ 384`. -/
def cosL : List (ℕ × ℕ × ℕ × ℕ) := (10 ^ 15, 10 ^ 15, 0, 0) :: cos768

lemma hh768 : hh 768 = π / 768 := by unfold hh; norm_num

lemma hh_sq : hh 768 ^ 2 ≤ 1.67335e-5 := by
  have h1 := pi_pos
  have h2 := pi_lt_d4
  rw [hh768, div_pow]
  have : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ h1.le h2.le 2
  rw [div_le_iff₀ (by norm_num)]
  norm_num at this ⊢; linarith

lemma cos_384 : (9999665339174011034576028 / 10 ^ 25 : ℝ) ≤ cos (π / 384) ∧
    cos (π / 384) ≤ 9999665339174011034576048 / 10 ^ 25 := by
  have h6 := cos_192
  have h7 := cos_half (a := 9999665339174011034576028 / 10 ^ 25) (b := 9999665339174011034576048 / 10 ^ 25) (m := 192)
    (by norm_num) (by norm_num at h6 ⊢; exact h6) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h7 ⊢; exact h7

lemma cos_768 : (9999916334443506491475576 / 10 ^ 25 : ℝ) ≤ cos (π / 768) ∧
    cos (π / 768) ≤ 9999916334443506491475596 / 10 ^ 25 := by
  have h6 := cos_384
  have h7 := cos_half (a := 9999916334443506491475576 / 10 ^ 25) (b := 9999916334443506491475596 / 10 ^ 25) (m := 384)
    (by norm_num) (by norm_num at h6 ⊢; exact h6) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h7 ⊢; exact h7

lemma one768_ok : Enc (10 ^ 15) (hh 768) 1 one768 := by
  have hπ := pi_pos
  obtain ⟨c1, c2⟩ := cos_768
  have s0 : 0 ≤ sin (π / 768) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have sq := sin_sq_add_cos_sq (π / 768)
  have c0 : 0 ≤ cos (π / 768) := le_trans (by norm_num) c1
  have q1 := pow_le_pow_left₀ (by norm_num) c1 2
  have q2 := pow_le_pow_left₀ c0 c2 2
  have e : ((1:ℕ):ℝ) * hh 768 = π / 768 := by rw [hh768]; norm_num
  constructor <;> rw [e] <;> norm_num [one768]
  · norm_num at c1; linarith
  · norm_num at c2; linarith
  · have : (one768.2.2.1 : ℝ) / 10 ^ 15 ≤ sin (π / 768) := by
      refine le_of_sq_le_sq ?_ s0
      norm_num [one768] at q2 ⊢; linarith
    norm_num [one768] at this; linarith
  · have : sin (π / 768) ≤ (one768.2.2.2 : ℝ) / 10 ^ 15 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      norm_num [one768] at q1 ⊢; linarith
    norm_num [one768] at this; linarith

theorem cosL_len : cosL.length = 385 := by decide +kernel

theorem cosL_ok : ∀ i (hi : i < cosL.length), Enc (10 ^ 15) (hh 768) i cosL[i] := by
  intro i hi
  have := steps_sound (P := 10 ^ 15) (by norm_num) one768_ok cos768 (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => ?_) i hi
  · rw [zero_add] at this; exact this
  · have hl : cos768.length = 384 := by decide +kernel
    rw [hl, zero_add] at hj
    have hj' : (j : ℝ) ≤ 384 := by exact_mod_cast hj
    have hπ := pi_pos
    refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have : 0 ≤ (j : ℝ) * hh 768 := by rw [hh768]; positivity
      linarith
    · rw [hh768]; nlinarith

/-! ### Interpolation -/

theorem up_cell {g : ℝ → ℝ} {T : ℤ → ℕ} {e : ℝ}
    (hi : ∀ (a : ℤ) (w : ℝ), 0 ≤ w → w ≤ 1 → g (a + w) ≤ ((1 - w) * g a + w * g (a + 1)) + e)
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

theorem up_one {g : ℝ → ℝ} {T : ℤ → ℕ} {e : ℝ}
    (hi : ∀ a w : ℝ, 0 ≤ w → w ≤ 1 → g (a + w) ≤ ((1 - w) * g a + w * g (a + 1)) + e)
    (hT : ∀ k : ℤ, g k + e ≤ T k) : Up g T := up_cell (fun a => hi a) hT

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

lemma wave2_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1.055) (s : ℝ) : |wave'' r s| ≤ 1.123 := by
  have p := root_pos (r * cos s)
  have q : √(1 + (r * cos s) ^ 2) ^ 2 = 1 + (r * cos s) ^ 2 := sq_sqrt (by positivity)
  unfold wave''
  set R := √(1 + (r * cos s) ^ 2)
  set y := r * cos s with hy
  have hy2 : y ^ 2 ≤ r ^ 2 := by
    rw [hy, mul_pow]; nlinarith [cos_sq_le_one s, sq_nonneg r]
  have r2 : r ^ 2 ≤ 1.113025 := by nlinarith
  rw [abs_div, abs_of_pos (pow_pos p 5), div_le_iff₀ (pow_pos p 5), abs_neg]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have e : (1.123 * R ^ 5) ^ 2 = 1.261129 * (1 + y ^ 2) ^ 5 := by rw [← q]; ring
  rw [e]
  have w0 := sq_nonneg y
  have a2 : (y * (1 + 3 * r ^ 2 - 2 * y ^ 2)) ^ 2 = y ^ 2 * (1 + 3 * r ^ 2 - 2 * y ^ 2) ^ 2 := by ring
  rw [a2]
  generalize y ^ 2 = w at *
  have a0 : 0 ≤ 1 + 3 * r ^ 2 - 2 * w := by nlinarith [sq_nonneg r]
  have a1 : 1 + 3 * r ^ 2 - 2 * w ≤ 4.339075 - 2 * w := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 a1 2) w0).trans ?_
  nlinarith [sq_nonneg (w - 0.2), pow_nonneg w0 3, pow_nonneg w0 4, pow_nonneg w0 5]

theorem wave_up {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1.055) {T : ℤ → ℕ}
    (hT : ∀ k : ℤ, 10 ^ 7 * |wave r (k * hh 768)| + 24 ≤ T k) : Up (fun x => 10 ^ 7 * |wave r (x * hh 768)|) T := by
  refine up_one (fun a w w0 w1 => ?_) hT
  have i := interp (hasDerivAt_wave r) (hasDerivAt_wave' r) (wave2_le r0 r1) (a * hh 768) (hh 768) w w0 w1
  have hq := hh_sq
  rw [show a * hh 768 + w * hh 768 = (a + w) * hh 768 by ring, show a * hh 768 + hh 768 = (a + 1) * hh 768 by ring] at i
  have t := abs_le.1 i
  set A := wave r (a * hh 768)
  set B := wave r ((a + 1) * hh 768)
  have w2 : 0 ≤ 1 - w := by linarith
  have tri : |wave r ((a + w) * hh 768)| ≤ (1 - w) * |A| + w * |B| + 1.123 / 8 * hh 768 ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w2
    have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w2
    have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w0
    have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w0
    rw [abs_le]; constructor <;> linarith [t.1, t.2]
  show 10 ^ 7 * |wave r ((a + w) * hh 768)| ≤ _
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
  (List.range H.length).all fun i => Nat.blt (s * i) 385 && f (cosL.getD (s * i) (0, 0, 0, 0)) (H.getD i 0)

theorem chk_get {f : ℕ × ℕ × ℕ × ℕ → ℕ → Bool} {s : ℕ} {H : List ℕ} (h : chk f s H = true) {i : ℕ} (hi : i < H.length) :
    ∃ e, Enc (10 ^ 15) (hh 768) (s * i) e ∧ f e (H.getD i 0) = true ∧ 0 ≤ cos ((s * i : ℕ) * hh 768) := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [Bool.and_eq_true, Nat.blt_eq] at this
  have hl : s * i < cosL.length := by rw [cosL_len]; exact this.1
  refine ⟨_, ?_, this.2, ?_⟩
  · rw [List.getD_eq_getElem _ _ hl]; exact cosL_ok _ hl
  · have hj' : ((s * i : ℕ) : ℝ) ≤ 384 := by exact_mod_cast Nat.lt_succ_iff.1 this.1
    have hπ := pi_pos
    have p : 0 ≤ ((s * i : ℕ) : ℝ) * hh 768 := by rw [hh768]; positivity
    refine cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) ?_
    rw [hh768]; nlinarith

lemma n768 (x : ℝ) (q : ℤ) : (q * (768 : ℕ) + x) * hh 768 = q * π + x * hh 768 := by rw [hh768]; push_cast; ring

theorem wave_tab {a b : ℕ} (hb : 0 < b) (h1 : (a : ℝ) / b ≤ 1.055) {H : List ℕ} (hl : H.length = 385)
    (h : chk (fun e t => upOK (10 ^ 15) a b e (t + 351)) 1 H = true) :
    Up (fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 768)|) (tab 768 H) := by
  refine wave_up (by positivity) h1 fun k => ?_
  refine tab_le (m := 768) (by norm_num) (g := fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 768)| + 24)
    (fun q x => ?_) (fun x => ?_) (by omega) (fun i hi => ?_) k
  · rw [n768, wave_congr _ (abs_cos_int q (x * hh 768))]
  · rw [neg_mul, wave_even]
  · obtain ⟨e, e1, e2, e3⟩ := chk_get h hi
    rw [one_mul] at e1 e3
    have := up_sound (P := 10 ^ 15) (by norm_num) hb e2 e3 e1.ch
    push_cast at this
    linarith

theorem low_tab {H : List ℕ} (hl : H.length = 193) (h : chk (fun e t => Nat.ble 351 t && lowOK (10 ^ 15) e (t - 351)) 1 H = true) :
    Dn (fun x => 10 ^ 7 * low (x * hh 768)) (tab 384 H) := by
  have hq := hh_sq
  have L : LowTable 768 (tab 384 H) := by
    refine ⟨fun k => tab_per 384 H k, fun k => ?_⟩
    set i := fold 384 k with hi
    have i2 := fold_le (m := 384) k
    have iH : i < H.length := by omega
    obtain ⟨e, e1, e2, e3⟩ := chk_get h iH
    rw [one_mul] at e1 e3
    rw [Bool.and_eq_true, Nat.ble_eq] at e2
    have l1 := low_sound (P := 10 ^ 15) (by norm_num) e2.2 e1.cl
    rw [Nat.cast_sub e2.1] at l1
    push_cast at l1
    have hnh : ((384 : ℕ):ℝ) * hh 768 = π / 2 := by rw [hh768]; push_cast; ring
    have cw : low (k * hh 768) = low (i * hh 768) := by
      obtain ⟨q, h | h⟩ := fold_cases (m := 384) (by omega) k
      · have : (k:ℝ) * hh 768 = i * hh 768 + q * (π / 2) := by
          have h' : (k:ℝ) = q * (384 : ℕ) + i := by exact_mod_cast h
          rw [h', ← hnh]; ring
        rw [this, low_perz]
      · have : (k:ℝ) * hh 768 = -(i * hh 768) + q * (π / 2) := by
          have h' : (k:ℝ) = q * (384 : ℕ) - i := by exact_mod_cast h
          rw [h', ← hnh]; ring
        rw [this, low_perz, low_even]
    have l2 : |wave 1 (i * hh 768)| ≤ low (i * hh 768) := le_max_left _ _
    have e : tab 384 H k = H.getD i 0 := rfl
    rw [e, cw]; linarith
  intro x
  obtain ⟨w, hw, w0, w1, hi⟩ := low_interp (n := 768) (m := 192) (by norm_num) (by norm_num) L (-x * hh 768)
  have hp := hh_pos (n := 768) (by norm_num)
  rw [mul_div_assoc, div_self hp.ne', mul_one] at hw hi
  have := hi 0
  rw [show ((0 : ℤ) : ℝ) * hh 768 - -x * hh 768 = x * hh 768 by push_cast; ring] at this
  refine le_trans (le_of_eq ?_) this
  unfold lin
  by_cases h0 : w = 0
  · have fx : x = ((-⌊-x⌋ : ℤ) : ℝ) := by push_cast; linarith
    have f0 : Int.fract x = 0 := by rw [fx]; exact Int.fract_intCast _
    have f1 : ⌊x⌋ = -⌊-x⌋ := by conv_lhs => rw [fx]
                                exact Int.floor_intCast _
    rw [f0, f1, h0, zero_sub]; ring
  · have f1 : ⌊x⌋ = -⌊-x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast
      have : 0 < w := lt_of_le_of_ne w0 (Ne.symm h0)
      constructor <;> linarith
    have f0 : Int.fract x = 1 - w := by rw [Int.fract, f1]; push_cast; linarith
    rw [f0, f1, show (0 : ℤ) - (⌊-x⌋ + 1) = -⌊-x⌋ - 1 by ring, show (0 : ℤ) - ⌊-x⌋ = -⌊-x⌋ - 1 + 1 by ring]; ring

/-- A table for `(p c² + q c⁴) + e`, `c` the cosine at `s x`. -/
def polOK (p q e : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble (p * c.2.1 ^ 2 * (10 ^ 15) ^ 2 + q * c.2.1 ^ 4 + e * (10 ^ 15) ^ 4) (t * (10 ^ 15) ^ 4)

theorem pol_tab {p q e : ℕ} {s m : ℕ} (hs : s * m = 768) {H : List ℕ} (hl : m < 2 * H.length)
    (h : chk (polOK p q e) s H = true)
    (he : ((p : ℝ) / 2 + q / 2 + 4 * (q / 8)) * (2 * s) ^ 2 * 1.67335e-5 / 8 ≤ e) :
    Up (fun x => p * cos (s * (x * hh 768)) ^ 2 + q * cos (s * (x * hh 768)) ^ 4) (tab m H) := by
  have m0 : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h; · simp [h] at hs
                        exact h
  have hsm : (s : ℝ) * m = 768 := by exact_mod_cast hs
  have expand : ∀ y : ℝ, p * cos y ^ 2 + q * cos y ^ 4 =
      ((p : ℝ) / 2 + 3 * q / 8) + (p / 2 + q / 2) * cos (2 * y) + q / 8 * cos (2 * (2 * y)) := fun y => by
    rw [cos_two_mul (2 * y), cos_two_mul]; ring
  have hq := hh_sq
  refine up_one (e := e) (fun a w w0 w1 => ?_) fun k => ?_
  · have := cos_interp ((p : ℝ) / 2 + 3 * q / 8) (p / 2 + q / 2) (q / 8) (2 * (s * hh 768)) a w w0 w1
    simp only at this ⊢
    rw [expand, expand, expand]
    have k1 : ∀ x : ℝ, 2 * (s * hh 768) * x = 2 * (s * (x * hh 768)) := fun x => by ring
    have k2 : ∀ x : ℝ, 2 * (2 * (s * hh 768)) * x = 2 * (2 * (s * (x * hh 768))) := fun x => by ring
    rw [k1, k1, k1, k2, k2, k2, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at this
    refine this.trans (add_le_add le_rfl (le_trans ?_ he))
    have : (2 * (s * hh 768)) ^ 2 = (2 * s) ^ 2 * hh 768 ^ 2 := by ring
    rw [this, ← mul_assoc]
    gcongr
  · refine tab_le m0 (g := fun x => p * cos (s * (x * hh 768)) ^ 2 + q * cos (s * (x * hh 768)) ^ 4 + e)
      (fun z x => ?_) (fun x => ?_) hl (fun i hi => ?_) k
    · have ab : |cos (s * ((z * m + x) * hh 768))| = |cos (s * (x * hh 768))| := by
        rw [← abs_cos_int z (s * (x * hh 768)), hh768]; congr 2
        linear_combination (z * π / 768) * hsm
      have s2 := (sq_eq_sq_iff_abs_eq_abs _ _).2 ab
      rw [show ∀ c : ℝ, c ^ 4 = (c ^ 2) ^ 2 by intro c; ring, s2]; ring
    · rw [show (s : ℝ) * (-x * hh 768) = -(s * (x * hh 768)) by ring, cos_neg]
    · obtain ⟨c, e1, e2, e3⟩ := chk_get h hi
      rw [polOK, Nat.ble_eq] at e2
      have e2' : (p : ℝ) * c.2.1 ^ 2 * (10 ^ 15) ^ 2 + q * c.2.1 ^ 4 + e * (10 ^ 15) ^ 4 ≤ (H.getD i 0) * (10 ^ 15) ^ 4 := by
        exact_mod_cast e2
      have e4 := e1.ch
      rw [show (s : ℝ) * (i * hh 768) = ((s * i : ℕ) : ℝ) * hh 768 by push_cast; ring]
      set y := cos (((s * i : ℕ) : ℝ) * hh 768)
      push_cast at e4
      have p2 := pow_le_pow_left₀ (by positivity) e4 2
      have p4 := pow_le_pow_left₀ (by positivity) e4 4
      refine le_of_mul_le_mul_right (le_trans ?_ e2') (show (0 : ℝ) < (10 ^ 15) ^ 4 by positivity)
      have m1 := mul_le_mul_of_nonneg_left p2 (show (0 : ℝ) ≤ p * (10 ^ 15) ^ 2 by positivity)
      have m2 := mul_le_mul_of_nonneg_left p4 (show (0 : ℝ) ≤ q by positivity)
      linarith

/-! ### The penalty -/

theorem tan_convex : ConvexOn ℝ (Set.Icc 0 (π / 4)) fun y => 2 * y ^ 2 - tan y := by
  have hpi := pi_pos
  have cp : ∀ y ∈ Set.Icc 0 (π / 4), 0 < cos y := fun y hy =>
    cos_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have der : ∀ y ∈ Set.Icc 0 (π / 4), HasDerivAt (fun y => 2 * y ^ 2 - tan y) (4 * y - 1 / cos y ^ 2) y := fun y hy => by
    refine (((hasDerivAt_pow 2 y).const_mul 2).sub (hasDerivAt_tan (cp y hy).ne')).congr_deriv ?_
    push_cast; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (fun y hy => (der y hy).continuousAt.continuousWithinAt)
    (fun y hy => ?_) fun x hx y hy hxy => ?_
  · rw [interior_Icc] at hy
    exact (der y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx hy
    have hx' : x ∈ Set.Icc 0 (π / 4) := ⟨hx.1.le, hx.2.le⟩
    have hy' : y ∈ Set.Icc 0 (π / 4) := ⟨hy.1.le, hy.2.le⟩
    rw [(der x hx').deriv, (der y hy').deriv]
    have half : ∀ z ∈ Set.Icc 0 (π / 4), 1 / 2 ≤ cos z ^ 2 := fun z hz => by
      have := cos_nonneg_of_mem_Icc (x := 2 * z) ⟨by linarith [hz.1], by linarith [hz.2]⟩
      rw [cos_two_mul] at this; linarith
    have a1 := half x hx'
    have a2 := half y hy'
    have e : cos x ^ 2 - cos y ^ 2 = sin (y - x) * sin (y + x) := by
      rw [sin_sub, sin_add]
      linear_combination (cos y ^ 2) * (sin_sq_add_cos_sq x) - (cos x ^ 2) * (sin_sq_add_cos_sq y)
    have s1 : sin (y - x) ≤ y - x := sin_le (by linarith)
    have s0 : 0 ≤ sin (y - x) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hx.1, hy.2])
    have d : cos x ^ 2 - cos y ^ 2 ≤ y - x := by rw [e]; nlinarith [sin_le_one (y + x)]
    have p : 1 / 4 ≤ cos x ^ 2 * cos y ^ 2 := by nlinarith
    have q : 1 / cos y ^ 2 - 1 / cos x ^ 2 ≤ 4 * (y - x) := by
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith

/-- `(18000 (1 - √2 tan y) - ρ)₊`. -/
noncomputable def pg (ρ y : ℝ) : ℝ := max 0 (18000 * (1 - √2 * tan y) - ρ)

theorem pg_interp (ρ : ℝ) {a b w : ℝ} (ha : a ∈ Set.Icc 0 (π / 4)) (hb : b ∈ Set.Icc 0 (π / 4)) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (hab : (b - a) ^ 2 = hh 768 ^ 2) : pg ρ ((1 - w) * a + w * b) ≤ (1 - w) * pg ρ a + w * pg ρ b + 1 / 4 := by
  have h := tan_convex.2 ha hb (sub_nonneg.2 w1) w0 (by ring)
  simp only [smul_eq_mul] at h
  have hq := hh_sq
  have s2 : √2 ≤ 1.415 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have s0 : 0 ≤ √2 := sqrt_nonneg _
  have w2 : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have w3 : 0 ≤ w * (1 - w) := mul_nonneg w0 (sub_nonneg.2 w1)
  have h1 : (1 - w) * tan a + w * tan b - tan ((1 - w) * a + w * b) ≤ hh 768 ^ 2 / 2 := by
    have : (1 - w) * (2 * a ^ 2) + w * (2 * b ^ 2) - 2 * ((1 - w) * a + w * b) ^ 2 = 2 * (w * (1 - w)) * (b - a) ^ 2 := by ring
    rw [hab] at this
    nlinarith [sq_nonneg (hh 768)]
  have h2 := mul_le_mul_of_nonneg_left h1 s0
  have h3 : √2 * (hh 768 ^ 2 / 2) ≤ 1.415 * (1.67335e-5 / 2) := by gcongr
  have w4 := sub_nonneg.2 w1
  unfold pg
  refine max_le (by positivity) ?_
  have k1 := mul_le_mul_of_nonneg_left (le_max_right 0 (18000 * (1 - √2 * tan a) - ρ)) w4
  have k2 := mul_le_mul_of_nonneg_left (le_max_right 0 (18000 * (1 - √2 * tan b) - ρ)) w0
  nlinarith

theorem pen_even (θ : ℝ) : pen (-θ) = pen θ := by unfold pen; rw [mul_neg, cos_neg]
theorem pen_per (θ : ℝ) (q : ℤ) : pen (q * (π / 2) + θ) = pen θ := by
  unfold pen
  rw [show 2 * (q * (π / 2) + θ) = q * π + 2 * θ by ring, abs_cos_int]

theorem pg_eq {ρ y : ℝ} (hρ : 0 ≤ ρ) (hy : y ∈ Set.Icc 0 (π / 4)) : max 0 (18000 * pen y - ρ) = pg ρ y := by
  rw [pen_eq (by rw [abs_of_nonneg hy.1]; exact hy.2), abs_of_nonneg hy.1, pg]
  rcases le_total 0 (1 - √2 * tan y) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, max_eq_left (by linarith), max_eq_left (by linarith)]

/-- `t ≥ (18000 pen - ρ)₊ + 1/4` at an angle with the cosine and sine `c`. -/
def penOK (ρ : ℕ) (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble 1 t && Nat.ble (72001 * c.2.1 * 10 ^ 8) (4 * ((t + ρ) * 10 ^ 8 * c.1 + 18000 * 141421356 * c.2.2.1))

theorem pen_tab {ρ : ℕ} {H : List ℕ} (hl : H.length = 193) (h : chk (penOK ρ) 1 H = true) :
    Up (fun x => max 0 (18000 * pen (x * hh 768) - ρ)) (tab 384 H) := by
  have hπ := pi_pos
  have h0 := hh_pos (n := 768) (by norm_num)
  have hr : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have h384 : (384 : ℝ) * hh 768 = π / 2 := by rw [hh768]; ring
  have per : ∀ (q : ℤ) (x : ℝ), max 0 (18000 * pen ((q * (384 : ℕ) + x) * hh 768) - ρ) = max 0 (18000 * pen (x * hh 768) - ρ) := fun q x => by
    rw [show (q * (384 : ℕ) + x) * hh 768 = q * (384 * hh 768) + x * hh 768 by push_cast; ring, h384, pen_per]
  have ev : ∀ x : ℝ, max 0 (18000 * pen (-x * hh 768) - ρ) = max 0 (18000 * pen (x * hh 768) - ρ) := fun x => by
    rw [neg_mul, pen_even]
  have mem : ∀ y : ℝ, 0 ≤ y → y ≤ 192 → y * hh 768 ∈ Set.Icc 0 (π / 4) := fun y a b =>
    ⟨by positivity, by nlinarith⟩
  -- one cell in the first half of a period
  have cell : ∀ a b w : ℝ, 0 ≤ a → a ≤ 192 → 0 ≤ b → b ≤ 192 → (b - a) ^ 2 = 1 → 0 ≤ w → w ≤ 1 →
      max 0 (18000 * pen (((1 - w) * a + w * b) * hh 768) - ρ) ≤
        ((1 - w) * max 0 (18000 * pen (a * hh 768) - ρ) + w * max 0 (18000 * pen (b * hh 768) - ρ)) + 1 / 4 := by
    intro a b w a0 a1 b0 b1 hab w0 w1
    have w4 := sub_nonneg.2 w1
    rw [pg_eq hr (mem _ (by positivity) (by nlinarith)), pg_eq hr (mem a a0 a1), pg_eq hr (mem b b0 b1)]
    have := pg_interp ρ (mem a a0 a1) (mem b b0 b1) w0 w1 (by rw [← sub_mul, mul_pow, hab, one_mul])
    rwa [show (1 - w) * (a * hh 768) + w * (b * hh 768) = ((1 - w) * a + w * b) * hh 768 by ring] at this
  refine up_cell (e := 1 / 4) (fun k w w0 w1 => ?_) fun k => ?_
  · obtain ⟨r, q, r0, r1, hk⟩ : ∃ r q : ℤ, 0 ≤ r ∧ r < 384 ∧ k = q * 384 + r :=
      ⟨k % 384, k / 384, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
    have hk' : (k : ℝ) = q * (384 : ℕ) + r := by rw [hk]; push_cast; ring
    have r0' : (0 : ℝ) ≤ r := by exact_mod_cast r0
    rw [hk', add_assoc ((q : ℝ) * ((384 : ℕ) : ℝ)) r w, add_assoc ((q : ℝ) * ((384 : ℕ) : ℝ)) r 1, per, per, per]
    by_cases hr2 : r < 192
    · have hr2' : (r : ℝ) + 1 ≤ 192 := by exact_mod_cast hr2
      have := cell r (r + 1) w r0' (by linarith) (by linarith) hr2' (by ring) w0 w1
      rwa [show (1 - w) * (r : ℝ) + w * (r + 1) = r + w by ring] at this
    · have hr2' : (192 : ℝ) ≤ r := by exact_mod_cast not_lt.1 hr2
      have hr3' : (r : ℝ) + 1 ≤ 384 := by exact_mod_cast r1
      have := cell (384 - r) (384 - (r + 1)) w (by linarith) (by linarith) (by linarith) (by linarith) (by ring) w0 w1
      have fl : ∀ x : ℝ, max 0 (18000 * pen ((384 - x) * hh 768) - ρ) = max 0 (18000 * pen (x * hh 768) - ρ) := fun x => by
        rw [show (384 : ℝ) - x = (1 : ℤ) * (384 : ℕ) + -x by push_cast; ring, per, ev]
      rw [show (1 - w) * (384 - (r : ℝ)) + w * (384 - (r + 1)) = 384 - (r + w) by ring, fl, fl, fl] at this
      exact this
  · refine tab_le (m := 384) (by norm_num) (g := fun x => max 0 (18000 * pen (x * hh 768) - ρ) + 1 / 4)
      (fun q x => by simp only [per]) (fun x => by simp only [ev]) (by omega) (fun i hi => ?_) k
    obtain ⟨c, e1, e2, e3⟩ := chk_get h hi
    rw [one_mul] at e1 e3
    generalize H.getD i 0 = t at *
    rw [penOK, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at e2
    have i2 : (i : ℝ) ≤ 192 := by exact_mod_cast (show i ≤ 192 by omega)
    have hm := mem i (Nat.cast_nonneg _) i2
    rw [pg_eq hr hm, pg]
    have t1 : (1 : ℝ) ≤ t := by exact_mod_cast e2.1
    have e4 : (72001 : ℝ) * c.2.1 * 10 ^ 8 ≤ 4 * ((t + ρ) * 10 ^ 8 * c.1 + 18000 * 141421356 * c.2.2.1) := by exact_mod_cast e2.2
    have c0 : 0 < cos (i * hh 768) := cos_pos_of_mem_Ioo ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have s0 : 0 ≤ sin (i * hh 768) := sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2])
    have s2 : (141421356 : ℝ) / 10 ^ 8 ≤ √2 := by rw [le_sqrt' (by norm_num)]; norm_num
    have a1 := e1.ch
    have a2 := e1.cl
    have a3 := e1.sl
    rw [← le_sub_iff_add_le]
    refine max_le (by linarith) ?_
    rw [tan_eq_sin_div_cos]
    set C := cos (i * hh 768)
    set Sn := sin (i * hh 768)
    have m1 : ((t : ℝ) + ρ) * c.1 ≤ (t + ρ) * ((10 ^ 15 : ℕ) * C) := mul_le_mul_of_nonneg_left a2 (by positivity)
    push_cast at a1 a3 m1
    have m2 := mul_le_mul_of_nonneg_right s2 s0
    have key : 72001 * C ≤ 4 * (t + ρ) * C + 72000 * (√2 * Sn) := by linarith
    have e5 : 18000 * (1 - √2 * (Sn / C)) = (18000 * C - 18000 * (√2 * Sn)) / C := by field_simp
    rw [e5, sub_le_iff_le_add, div_le_iff₀ c0]
    linarith

/-! ### The reward -/

def cosOK (c : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool := Nat.ble (360000 * c.2.1 + 10 ^ 15) (10 * t * 10 ^ 15)

theorem cos_tab {H : List ℕ} (hl : H.length = 385) (h : chk cosOK 1 H = true) :
    Up (fun x => 36000 * |cos (x * hh 768)|) (tab 768 H) := by
  have hq := hh_sq
  refine up_one (e := 1 / 10) (fun a w w0 w1 => ?_) fun k => ?_
  · have i := (abs_le.1 (interp (C := 1) hasDerivAt_cos (fun x => (hasDerivAt_sin x).neg) (fun x => by
      rw [abs_neg]; exact abs_cos_le_one x) (a * hh 768) (hh 768) w w0 w1))
    rw [show a * hh 768 + w * hh 768 = (a + w) * hh 768 by ring, show a * hh 768 + hh 768 = (a + 1) * hh 768 by ring] at i
    set A := cos (a * hh 768)
    set B := cos ((a + 1) * hh 768)
    have w2 : 0 ≤ 1 - w := by linarith
    have tri : |cos ((a + w) * hh 768)| ≤ (1 - w) * |A| + w * |B| + 1 / 8 * hh 768 ^ 2 := by
      have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w2
      have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w2
      have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w0
      have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w0
      rw [abs_le]; constructor <;> linarith [i.1, i.2]
    linarith
  · refine tab_le (m := 768) (by norm_num) (g := fun x => 36000 * |cos (x * hh 768)| + 1 / 10)
      (fun q x => ?_) (fun x => ?_) (by omega) (fun i hi => ?_) k
    · rw [n768, abs_cos_int]
    · rw [neg_mul, cos_neg]
    · obtain ⟨c, e1, e2, e3⟩ := chk_get h hi
      rw [one_mul] at e1 e3
      rw [cosOK, Nat.ble_eq] at e2
      have e2 : (360000 : ℝ) * c.2.1 + 10 ^ 15 ≤ 10 * (H.getD i 0) * 10 ^ 15 := by exact_mod_cast e2
      have a1 := e1.ch
      push_cast at a1
      rw [abs_of_nonneg e3]
      linarith

end AngleTables
