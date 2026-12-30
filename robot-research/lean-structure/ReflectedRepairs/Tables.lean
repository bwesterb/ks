import ReflectedRepairs.Interp
import ReflectedRepairs.Data
import WeightedWinners.Angle

/-! # The tables of `Data.lean` are right -/

namespace ReflectedRepairs

open Real WeightedWinners

/-! ### Cosines -/

lemma cos_15 : (9781476007338056379281 / 10 ^ 22 : ℝ) ≤ cos (π / 15) ∧ cos (π / 15) ≤ 9781476007338056379290 / 10 ^ 22 := by
  have f1 : (22360679774997896964091 / 10 ^ 22 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have f2 : √5 ≤ 22360679774997896964092 / 10 ^ 22 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have t1 : (17320508075688772935274 / 10 ^ 22 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have t2 : √3 ≤ 17320508075688772935275 / 10 ^ 22 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hπ := pi_pos
  have c5 := cos_pi_div_five
  have c : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, c5]
    have : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
    linear_combination this / 8
  have s0 : 0 ≤ sin (2 * (π / 5)) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have sq := sin_sq_add_cos_sq (2 * (π / 5))
  rw [c] at sq
  have five : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have sq' : sin (2 * (π / 5)) ^ 2 = (5 + √5) / 8 := by linear_combination sq - five / 16
  have s1 : (9510565162951535721164 / 10 ^ 22 : ℝ) ≤ sin (2 * (π / 5)) :=
    le_of_sq_le_sq (by rw [sq']; norm_num at f1 ⊢; linarith) s0
  have s2 : sin (2 * (π / 5)) ≤ 9510565162951535721165 / 10 ^ 22 :=
    le_of_sq_le_sq (by rw [sq']; norm_num at f2 ⊢; linarith) (by norm_num)
  have e : cos (π / 15) = (√5 - 1) / 8 + √3 / 2 * sin (2 * (π / 5)) := by
    rw [show π / 15 = 2 * (π / 5) - π / 3 by ring, cos_sub, c, cos_pi_div_three, sin_pi_div_three]; ring
  have m1 := mul_le_mul t1 s1 (by norm_num) (by positivity)
  have m2 := mul_le_mul t2 s2 s0 (by norm_num)
  rw [e]
  constructor
  · norm_num at f1 m1 ⊢; linarith
  · norm_num at f2 m2 ⊢; linarith

lemma cos_30 : (9945218953682733369225 / 10 ^ 22 : ℝ) ≤ cos (π / 30) ∧ cos (π / 30) ≤ 9945218953682733369229 / 10 ^ 22 := by
  have := cos_half (a := 9945218953682733369225 / 10 ^ 22) (b := 9945218953682733369229 / 10 ^ 22) (m := 15) (by norm_num) (by exact_mod_cast cos_15) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_60 : (9986295347545738737844 / 10 ^ 22 : ℝ) ≤ cos (π / 60) ∧ cos (π / 60) ≤ 9986295347545738737846 / 10 ^ 22 := by
  have := cos_half (a := 9986295347545738737844 / 10 ^ 22) (b := 9986295347545738737846 / 10 ^ 22) (m := 30) (by norm_num) (by exact_mod_cast cos_30) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_120 : (9996573249755572800367 / 10 ^ 22 : ℝ) ≤ cos (π / 120) ∧ cos (π / 120) ≤ 9996573249755572800368 / 10 ^ 22 := by
  have := cos_half (a := 9996573249755572800367 / 10 ^ 22) (b := 9996573249755572800368 / 10 ^ 22) (m := 60) (by norm_num) (by exact_mod_cast cos_60) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_240 : (9999143275740070322489 / 10 ^ 22 : ℝ) ≤ cos (π / 240) ∧ cos (π / 240) ≤ 9999143275740070322490 / 10 ^ 22 := by
  have := cos_half (a := 9999143275740070322489 / 10 ^ 22) (b := 9999143275740070322490 / 10 ^ 22) (m := 120) (by norm_num) (by exact_mod_cast cos_120) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_480 : (9999785816641292023250 / 10 ^ 22 : ℝ) ≤ cos (π / 480) ∧ cos (π / 480) ≤ 9999785816641292023252 / 10 ^ 22 := by
  have := cos_half (a := 9999785816641292023250 / 10 ^ 22) (b := 9999785816641292023252 / 10 ^ 22) (m := 240) (by norm_num) (by exact_mod_cast cos_240) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_960 : (9999946454016964390850 / 10 ^ 22 : ℝ) ≤ cos (π / 960) ∧ cos (π / 960) ≤ 9999946454016964390851 / 10 ^ 22 := by
  have := cos_half (a := 9999946454016964390850 / 10 ^ 22) (b := 9999946454016964390851 / 10 ^ 22) (m := 480) (by norm_num) (by exact_mod_cast cos_480) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this
lemma cos_1920 : (9999986613495281172283 / 10 ^ 22 : ℝ) ≤ cos (π / 1920) ∧ cos (π / 1920) ≤ 9999986613495281172284 / 10 ^ 22 := by
  have := cos_half (a := 9999986613495281172283 / 10 ^ 22) (b := 9999986613495281172284 / 10 ^ 22) (m := 960) (by norm_num) (by exact_mod_cast cos_960) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

lemma hh_eq (n : ℕ) : ((1 : ℕ) : ℝ) * hh n = π / n := by unfold hh; simp

/-- The enclosures of one step from those of its cosine. -/
lemma one_enc {n : ℕ} (hn : 1 ≤ n) {l u : ℝ} (hc : l ≤ cos (π / n) ∧ cos (π / n) ≤ u) (l0 : 0 ≤ l) {o : ℕ × ℕ × ℕ × ℕ}
    (h1 : (o.1 : ℝ) ≤ 10 ^ 15 * l) (h2 : 10 ^ 15 * u ≤ o.2.1) (h3 : ((o.2.2.1 : ℝ) / 10 ^ 15) ^ 2 ≤ 1 - u ^ 2)
    (h4 : 1 - l ^ 2 ≤ ((o.2.2.2 : ℝ) / 10 ^ 15) ^ 2) : Enc (10 ^ 15) (hh n) 1 o := by
  have hπ := pi_pos
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have s0 : 0 ≤ sin (π / n) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  have sq := sin_sq_add_cos_sq (π / n)
  have q1 := pow_le_pow_left₀ l0 hc.1 2
  have q2 := pow_le_pow_left₀ (l0.trans hc.1) hc.2 2
  constructor <;> rw [hh_eq] <;> simp only [Nat.cast_pow, Nat.cast_ofNat]
  · exact h1.trans (mul_le_mul_of_nonneg_left hc.1 (by norm_num))
  · exact (mul_le_mul_of_nonneg_left hc.2 (by norm_num)).trans h2
  · have : (o.2.2.1 : ℝ) / 10 ^ 15 ≤ sin (π / n) := le_of_sq_le_sq (by linarith) s0
    rwa [div_le_iff₀ (by norm_num), mul_comm] at this
  · have : sin (π / n) ≤ (o.2.2.2 : ℝ) / 10 ^ 15 := le_of_sq_le_sq (by linarith) (by positivity)
    rwa [le_div_iff₀ (by norm_num), mul_comm] at this

theorem oneA : Enc (10 ^ 15) (hh 240) 1 one240 := by
  have c := cos_240
  refine one_enc (n := 240) (by norm_num) (by exact_mod_cast c) (by norm_num) ?_ ?_ ?_ ?_ <;> norm_num [one240]

theorem oneB : Enc (10 ^ 15) (hh 1920) 1 one1920 := by
  have c := cos_1920
  refine one_enc (n := 1920) (by norm_num) (by exact_mod_cast c) (by norm_num) ?_ ?_ ?_ ?_ <;> norm_num [one1920]

lemma cos_ge {n j : ℕ} (hn : 0 < n) (hj : 2 * j ≤ n) : 0 ≤ cos (j * hh n) := by
  have hπ := pi_pos
  have h0 := hh_pos hn
  have hj : (2:ℝ) * j ≤ n := by exact_mod_cast hj
  have : (n:ℝ) * hh n = π := by unfold hh; field_simp
  exact cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (j:ℝ) * hh n := by positivity
                                                  linarith) (by nlinarith)

def fullA : List (ℕ × ℕ × ℕ × ℕ) := (10 ^ 15, 10 ^ 15, 0, 0) :: cosA
def fullB : List (ℕ × ℕ × ℕ × ℕ) := (10 ^ 15, 10 ^ 15, 0, 0) :: cosB

lemma lenA : cosA.length = 120 := by decide +kernel
lemma lenB : cosB.length = 480 := by decide +kernel

theorem okA : ∀ i (hi : i < fullA.length), Enc (10 ^ 15) (hh 240) i fullA[i] := by
  intro i hi
  have := steps_sound (P := 10 ^ 15) (by norm_num) oneA cosA (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => cos_ge (by norm_num) (by rw [lenA] at hj; omega)) i hi
  rwa [zero_add] at this

theorem okB : ∀ i (hi : i < fullB.length), Enc (10 ^ 15) (hh 1920) i fullB[i] := by
  intro i hi
  have := steps_sound (P := 10 ^ 15) (by norm_num) oneB cosB (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) (by decide +kernel) (fun j hj => cos_ge (by norm_num) (by rw [lenB] at hj; omega)) i hi
  rwa [zero_add] at this

/-! ### The second derivative -/

/-- Bounds for the second derivative, in steps of `cos²`. -/
lemma wave''_level {s w0 C : ℝ} (h0 : 0 ≤ w0) (hw : w0 ≤ cos s ^ 2) (C0 : 0 ≤ C)
    (c0 : 0 ≤ C ^ 2 * (1 + w0) ^ 5 - w0 * (4 - 2 * w0) ^ 2)
    (c1 : 0 ≤ 5 * C ^ 2 * (1 + w0) ^ 4 - (16 - 32 * w0 + 12 * w0 ^ 2))
    (c2 : 0 ≤ 10 * C ^ 2 * (1 + w0) ^ 3 + 16 - 12 * w0) (c3 : 0 ≤ 10 * C ^ 2 * (1 + w0) ^ 2 - 4) : |wave'' 1 s| ≤ C := by
  have p := root_pos (1 * cos s)
  have q : √(1 + (1 * cos s) ^ 2) ^ 2 = 1 + (1 * cos s) ^ 2 := sq_sqrt (by positivity)
  unfold wave''
  set R := √(1 + (1 * cos s) ^ 2)
  rw [abs_div, abs_of_pos (pow_pos p 5), div_le_iff₀ (pow_pos p 5), abs_neg]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have e : (C * R ^ 5) ^ 2 = C ^ 2 * (1 + (1 * cos s) ^ 2) ^ 5 := by rw [← q]; ring
  rw [e]
  have a2 : (1 * cos s * (1 + 3 * 1 ^ 2 - 2 * (1 * cos s) ^ 2)) ^ 2 = cos s ^ 2 * (4 - 2 * cos s ^ 2) ^ 2 := by ring
  rw [a2, one_mul]
  obtain ⟨t, ht⟩ : ∃ t, cos s ^ 2 = w0 + t := ⟨cos s ^ 2 - w0, by ring⟩
  have t0 : 0 ≤ t := by linarith
  rw [ht]
  have : C ^ 2 * (1 + (w0 + t)) ^ 5 - (w0 + t) * (4 - 2 * (w0 + t)) ^ 2 =
      (C ^ 2 * (1 + w0) ^ 5 - w0 * (4 - 2 * w0) ^ 2) + (5 * C ^ 2 * (1 + w0) ^ 4 - (16 - 32 * w0 + 12 * w0 ^ 2)) * t +
      (10 * C ^ 2 * (1 + w0) ^ 3 + 16 - 12 * w0) * t ^ 2 + (10 * C ^ 2 * (1 + w0) ^ 2 - 4) * t ^ 3 +
      5 * C ^ 2 * (1 + w0) * t ^ 4 + C ^ 2 * t ^ 5 := by ring
  have : 0 ≤ C ^ 2 * (1 + (w0 + t)) ^ 5 - (w0 + t) * (4 - 2 * (w0 + t)) ^ 2 := by rw [this]; positivity
  linarith

/-- The bound for the two cells at the grid point `i`, and `C h²/8` in units of `10⁻⁷`, rounded up. -/
noncomputable def lev (i : ℕ) : ℝ :=
  if i ≤ 23 then 0.42 else if i ≤ 34 then 0.494 else if i ≤ 46 then 0.608 else if i ≤ 59 then 0.77 else 1.12
def errOf (i : ℕ) : ℕ :=
  if i ≤ 23 then 90 else if i ≤ 34 then 106 else if i ≤ 46 then 131 else if i ≤ 59 then 165 else 240

lemma lev_err (i : ℕ) : 10 ^ 7 * (lev i / 8 * hh 240 ^ 2) ≤ errOf i := by
  have h : hh 240 ^ 2 ≤ (3.1416 / 240) ^ 2 := by
    unfold hh; have := pi_lt_d4; have := pi_pos; push_cast; gcongr
  have h0 : 0 ≤ hh 240 ^ 2 := sq_nonneg _
  unfold lev errOf
  split_ifs <;> norm_num at h ⊢ <;> linarith

lemma lev_nonneg (i : ℕ) : 0 ≤ lev i := by unfold lev; split_ifs <;> norm_num

lemma cos_sq_shift (q : ℤ) (s : ℝ) : cos (q * π + s) ^ 2 = cos s ^ 2 := by
  rw [← sq_abs, abs_cos_int, sq_abs]

lemma cos_sq_int (q : ℤ) (s : ℝ) : cos (q * π - s) ^ 2 = cos s ^ 2 := by
  rw [sub_eq_add_neg, cos_sq_shift, cos_neg]

lemma lev_ok (k : ℤ) (s : ℝ) (hs : |s - k * hh 240| ≤ hh 240) : |wave'' 1 s| ≤ lev (fold 240 k) := by
  have hπ := pi_pos
  have h0 := hh_pos (n := 240) (by norm_num)
  have hnh : (240:ℝ) * hh 240 = π := by unfold hh; push_cast; field_simp
  set i := fold 240 k with hi
  -- the cosine at `s` is one at a distance at most `(i + 1) h` from `0`
  have near : ∃ t : ℝ, cos s ^ 2 = cos t ^ 2 ∧ |t| ≤ (i + 1) * hh 240 := by
    obtain ⟨q, h | h⟩ := fold_cases (m := 240) (by norm_num) k
    · refine ⟨s - q * π, ?_, ?_⟩
      · rw [← cos_sq_shift q (s - q * π)]; ring_nf
      · have h' : (k:ℝ) = q * 240 + i := by exact_mod_cast h
        rw [h'] at hs
        have := abs_le.1 hs
        rw [abs_le, ← hnh]
        have : 0 ≤ (i:ℝ) * hh 240 := by positivity
        constructor <;> nlinarith
    · refine ⟨q * π - s, ?_, ?_⟩
      · rw [cos_sq_int]
      · have h' : (k:ℝ) = q * 240 - i := by exact_mod_cast h
        rw [h'] at hs
        have := abs_le.1 hs
        rw [abs_le, ← hnh]
        have : 0 ≤ (i:ℝ) * hh 240 := by positivity
        constructor <;> nlinarith
  obtain ⟨t, e, ht⟩ := near
  have key : ∀ m : ℕ, m ≤ 120 → i + 1 ≤ m → ∀ w : ℝ, 0 ≤ w → w ≤ cos (m * hh 240) → w ^ 2 ≤ cos s ^ 2 := by
    intro m hm him w w0 hw
    have m1 : (m:ℝ) ≤ 120 := by exact_mod_cast hm
    have m2 : (i:ℝ) + 1 ≤ m := by exact_mod_cast him
    have : cos (m * hh 240) ≤ cos |t| := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by nlinarith) (ht.trans (mul_le_mul_of_nonneg_right m2 h0.le))
    rw [e, ← cos_abs t]
    exact pow_le_pow_left₀ w0 (hw.trans this) 2
  have enc : ∀ m : ℕ, ∀ hm : m < fullA.length, (fullA[m].1 : ℝ) / 10 ^ 15 ≤ cos (m * hh 240) := fun m hm => by
    have := (okA m hm).cl
    rw [div_le_iff₀ (by norm_num), mul_comm]; exact_mod_cast this
  have enc' : ∀ (m w : ℕ) (hm : m < fullA.length), w * 10 ^ 11 ≤ fullA[m].1 → (w : ℝ) / 10 ^ 4 ≤ cos (m * hh 240) :=
    fun m w hm h => by
      refine le_trans ?_ (enc m hm)
      have : (w : ℝ) * 10 ^ 11 ≤ fullA[m].1 := by exact_mod_cast h
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  unfold lev
  split_ifs with h1 h2 h3 h4
  · have := key 24 (by norm_num) (by omega) ((9487 : ℕ) / 10 ^ 4) (by norm_num)
      (enc' 24 9487 (by decide +kernel) (by decide +kernel))
    exact wave''_level (w0 := 0.9) (by norm_num) (by norm_num at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have := key 35 (by norm_num) (by omega) ((8945 : ℕ) / 10 ^ 4) (by norm_num)
      (enc' 35 8945 (by decide +kernel) (by decide +kernel))
    exact wave''_level (w0 := 0.8) (by norm_num) (by norm_num at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have := key 47 (by norm_num) (by omega) ((8166 : ℕ) / 10 ^ 4) (by norm_num)
      (enc' 47 8166 (by decide +kernel) (by decide +kernel))
    exact wave''_level (w0 := 0.6668) (by norm_num) (by norm_num at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have := key 60 (by norm_num) (by omega) ((7071 : ℕ) / 10 ^ 4) (by norm_num)
      (enc' 60 7071 (by decide +kernel) (by decide +kernel))
    exact wave''_level (w0 := 0.4999) (by norm_num) (by norm_num at this ⊢; linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact wave''_le (by norm_num) (by norm_num) s

/-! ### The two tables -/

def upChk (e : ℕ × ℕ × ℕ × ℕ) (p : ℕ × ℕ) : Bool :=
  upOK (10 ^ 15) 1 1 e (p.1 + 375 - errOf p.2) && Nat.ble (errOf p.2) p.1

lemma wave_fold {n : ℕ} (hn : 0 < n) (k : ℤ) : |wave 1 (k * hh n)| = |wave 1 (fold n k * hh n)| := by
  have hnh : (n:ℝ) * hh n = π := by unfold hh; field_simp
  apply wave_congr
  obtain ⟨q, h | h⟩ := fold_cases hn k
  · have : (k:ℝ) * hh n = q * Real.pi + fold n k * hh n := by
      have h' : (k:ℝ) = q * n + fold n k := by exact_mod_cast h
      rw [← hnh]; linear_combination hh n * h'
    rw [this, abs_cos_int]
  · have : (k:ℝ) * hh n = q * Real.pi + -(fold n k * hh n) := by
      have h' : (k:ℝ) = q * n - fold n k := by exact_mod_cast h
      rw [← hnh]; linear_combination hh n * h'
    rw [this, abs_cos_int, Real.cos_neg]

theorem up240 : Upper 240 (fun s => |wave 1 s|) (tab 240 upT) := by
  refine upper_wave (by norm_num) (tab_per 240 upT) (C := fun k => lev (fold 240 k)) (fun k => lev_nonneg _)
    lev_ok fun k => ?_
  have i2 := fold_le (m := 240) k
  rw [wave_fold (by norm_num)]
  set i := fold 240 k with hi
  have len : upT.length = 121 := by decide +kernel
  have iH : i < upT.zipIdx.length := by rw [List.length_zipIdx, len]; omega
  obtain ⟨il, hu⟩ := allOK_get (f := upChk) (l := fullA) (m := upT.zipIdx) (by decide +kernel) i iH
  have iU : i < upT.length := by rwa [List.length_zipIdx] at iH
  have eq : tab 240 upT k = upT[i] := by unfold tab; rw [← hi, List.getD_eq_getElem _ _ iU]
  simp only [upChk, List.getElem_zipIdx, zero_add, Bool.and_eq_true, Nat.ble_eq] at hu
  have := up_sound (P := 10 ^ 15) (by norm_num) (by norm_num) hu.1 (cos_ge (by norm_num) i2) (okA i il).ch
  have le := lev_err i
  rw [eq]
  have c : ((upT[i] + 375 - errOf i : ℕ) : ℝ) = upT[i] + 375 - errOf i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c] at this
  norm_num at this ⊢; linarith

def lowChk (e : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool := lowOK (10 ^ 15) e (t - 375) && Nat.ble 375 t

theorem low240_grid (k : ℤ) : (tab 120 lowT k : ℝ) ≤ 10 ^ 7 * low (k * hh 240) := by
  have hnh : ((120 : ℕ):ℝ) * hh 240 = Real.pi / 2 := by unfold hh; push_cast; field_simp; norm_num
  set i := fold 120 k with hi
  have i2 := fold_le (m := 120) k
  have len : lowT.length = 61 := by decide +kernel
  have iH : i < lowT.length := by omega
  obtain ⟨il, hu⟩ := allOK_get (f := lowChk) (l := fullA) (m := lowT) (by decide +kernel) i iH
  simp only [lowChk, Bool.and_eq_true, Nat.ble_eq] at hu
  have eq : tab 120 lowT k = lowT[i] := by unfold tab; rw [← hi, List.getD_eq_getElem _ _ iH]
  have snd := low_sound (by norm_num) hu.1 (okA i il).cl
  rw [eq]
  have cw : low (k * hh 240) = low (i * hh 240) := by
    obtain ⟨q, h | h⟩ := fold_cases (m := 120) (by omega) k
    · have : (k:ℝ) * hh 240 = i * hh 240 + q * (Real.pi / 2) := by
        have h' : (k:ℝ) = q * (120 : ℕ) + i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, low_perz]
    · have : (k:ℝ) * hh 240 = -(i * hh 240) + q * (Real.pi / 2) := by
        have h' : (k:ℝ) = q * (120 : ℕ) - i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, low_perz]
      unfold low
      rw [wave_congr 1 (t := i * hh 240) (by rw [Real.cos_neg]),
        wave_congr 1 (s := -(i * hh 240) + Real.pi / 2) (t := i * hh 240 + Real.pi / 2)
        (by rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg, abs_neg])]
  have : |wave 1 (i * hh 240)| ≤ low (i * hh 240) := le_max_left _ _
  rw [cw]
  have c : ((lowT[i] - 375 : ℕ) : ℝ) = lowT[i] - 375 := by rw [Nat.cast_sub hu.2]; norm_num
  rw [c] at snd; linarith

lemma low_half (k : ℤ) : tab 120 lowT (k + 120) = tab 120 lowT k := tab_per 120 lowT k

theorem low240 : Lower 240 low (tab 120 lowT) :=
  lower_low (m := 60) (by norm_num) (by norm_num) (fun k => by
    rw [← low_half k, ← low_half (k + 120)]; congr 1; push_cast; ring) low240_grid

end ReflectedRepairs
