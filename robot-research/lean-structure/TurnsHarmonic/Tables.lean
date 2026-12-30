import TurnsHarmonic.TabData
import TurnsHarmonic.Round

/-!
# The tables are right
-/

namespace TurnsHarmonic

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
    (hT : ∀ k : ℤ, 10 ^ 7 * |wave r (k * hh 384)| + 94 ≤ T k) : Up (fun x => 10 ^ 7 * |wave r (x * hh 384)|) T := by
  refine up_one (fun a w w0 w1 => ?_) hT
  have i := interp (hasDerivAt_wave r) (hasDerivAt_wave' r) (wave2_le r0 r1) (a * hh 384) (hh 384) w w0 w1
  have hq := hh_sq
  rw [show a * hh 384 + w * hh 384 = (a + w) * hh 384 by ring, show a * hh 384 + hh 384 = (a + 1) * hh 384 by ring] at i
  have t := abs_le.1 i
  set A := wave r (a * hh 384)
  set B := wave r ((a + 1) * hh 384)
  have w2 : 0 ≤ 1 - w := by linarith
  have tri : |wave r ((a + w) * hh 384)| ≤ (1 - w) * |A| + w * |B| + 1.123 / 8 * hh 384 ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) w2
    have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) w2
    have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) w0
    have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) w0
    rw [abs_le]; constructor <;> linarith [t.1, t.2]
  show 10 ^ 7 * |wave r ((a + w) * hh 384)| ≤ _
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

theorem wave_tab {a b : ℕ} (hb : 0 < b) (h1 : (a : ℝ) / b ≤ 1.055) {H : List ℕ} (hl : H.length = 193)
    (h : chk (fun e t => upOK (10 ^ 15) a b e (t + 281)) 1 H = true) :
    Up (fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 384)|) (tab 384 H) := by
  refine wave_up (by positivity) h1 fun k => ?_
  refine tab_le (m := 384) (by norm_num) (g := fun x => 10 ^ 7 * |wave ((a : ℝ) / b) (x * hh 384)| + 94)
    (fun q x => ?_) (fun x => ?_) (by omega) (fun i hi => ?_) k
  · rw [n384, wave_congr _ (abs_cos_int q (x * hh 384))]
  · rw [neg_mul, wave_even]
  · obtain ⟨e, e1, e2, e3⟩ := chk_get h hi
    rw [one_mul] at e1 e3
    have := up_sound (P := 10 ^ 15) (by norm_num) hb e2 e3 e1.ch
    push_cast at this
    linarith

theorem low_tab {H : List ℕ} (hl : H.length = 97) (h : chk (fun e t => Nat.ble 281 t && lowOK (10 ^ 15) e (t - 281)) 1 H = true) :
    Dn (fun x => 10 ^ 7 * low (x * hh 384)) (tab 192 H) := by
  have hq := hh_sq
  have L : LowTable 384 (tab 192 H) := by
    refine ⟨fun k => tab_per 192 H k, fun k => ?_⟩
    set i := fold 192 k with hi
    have i2 := fold_le (m := 192) k
    have iH : i < H.length := by omega
    obtain ⟨e, e1, e2, e3⟩ := chk_get h iH
    rw [one_mul] at e1 e3
    rw [Bool.and_eq_true, Nat.ble_eq] at e2
    have l1 := low_sound (P := 10 ^ 15) (by norm_num) e2.2 e1.cl
    rw [Nat.cast_sub e2.1] at l1
    push_cast at l1
    have hnh : ((192 : ℕ):ℝ) * hh 384 = π / 2 := by rw [hh384]; push_cast; ring
    have cw : low (k * hh 384) = low (i * hh 384) := by
      obtain ⟨q, h | h⟩ := fold_cases (m := 192) (by omega) k
      · have : (k:ℝ) * hh 384 = i * hh 384 + q * (π / 2) := by
          have h' : (k:ℝ) = q * (192 : ℕ) + i := by exact_mod_cast h
          rw [h', ← hnh]; ring
        rw [this, low_perz]
      · have : (k:ℝ) * hh 384 = -(i * hh 384) + q * (π / 2) := by
          have h' : (k:ℝ) = q * (192 : ℕ) - i := by exact_mod_cast h
          rw [h', ← hnh]; ring
        rw [this, low_perz, low_even]
    have l2 : |wave 1 (i * hh 384)| ≤ low (i * hh 384) := le_max_left _ _
    have e : tab 192 H k = H.getD i 0 := rfl
    rw [e, cw]; linarith
  intro x
  obtain ⟨w, hw, w0, w1, hi⟩ := low_interp (n := 384) (m := 96) (by norm_num) (by norm_num) L (-x * hh 384)
  have hp := hh_pos (n := 384) (by norm_num)
  rw [mul_div_assoc, div_self hp.ne', mul_one] at hw hi
  have := hi 0
  rw [show ((0 : ℤ) : ℝ) * hh 384 - -x * hh 384 = x * hh 384 by push_cast; ring] at this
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

end TurnsHarmonic
