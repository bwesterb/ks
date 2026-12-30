import WeightedWinners.Grid

/-!
# The checker, for the kernel

Lists of natural numbers, unit `10⁻⁷`.  Everything is a comparison of sums, products and differences of natural
numbers.  `CosTable`: enclosures of `cos (k h)`, `sin (k h)` in units `1/P`, checked one step at a time.
-/

namespace WeightedWinners

open Finset

/-! ### Cosines -/

/-- Enclosures of `cos (k h)` and `sin (k h)`, in units of `1/P`. -/
structure Enc (P : ℕ) (h : ℝ) (k : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Prop where
  cl : (e.1 : ℝ) ≤ P * Real.cos (k * h)
  ch : P * Real.cos (k * h) ≤ e.2.1
  sl : (e.2.2.1 : ℝ) ≤ P * Real.sin (k * h)
  sh : P * Real.sin (k * h) ≤ e.2.2.2

/-- One step: from `e` and the enclosure `o` of one step to `f`. -/
def stepOK (P : ℕ) (o e f : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (Nat.ble f.1 0 || Nat.ble (P * f.1 + e.2.2.2 * o.2.2.2) (e.1 * o.1)) &&
  Nat.ble (e.2.1 * o.2.1) (P * f.2.1 + e.2.2.1 * o.2.2.1) &&
  Nat.ble (P * f.2.2.1) (e.2.2.1 * o.1 + e.1 * o.2.2.1) &&
  Nat.ble (e.2.2.2 * o.2.1 + e.2.1 * o.2.2.2) (P * f.2.2.2)

def stepsOK (P : ℕ) (o : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | e, f :: l => stepOK P o e f && stepsOK P o f l

lemma Enc.step {P : ℕ} (hP : 0 < P) {h : ℝ} {k : ℕ} {o e f : ℕ × ℕ × ℕ × ℕ} (ho : Enc P h 1 o)
    (he : Enc P h k e) (hs : stepOK P o e f = true) (cp : 0 ≤ Real.cos (((k + 1 : ℕ) : ℝ) * h)) :
    Enc P h (k + 1) f := by
  simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have s2 : (e.2.1:ℝ) * o.2.1 ≤ P * f.2.1 + e.2.2.1 * o.2.2.1 := by exact_mod_cast s2
  have s3 : (P:ℝ) * f.2.2.1 ≤ e.2.2.1 * o.1 + e.1 * o.2.2.1 := by exact_mod_cast s3
  have s4 : (e.2.2.2:ℝ) * o.2.1 + e.2.1 * o.2.2.2 ≤ P * f.2.2.2 := by exact_mod_cast s4
  obtain ⟨o1, o2, o3, o4⟩ := ho
  obtain ⟨e1, e2, e3, e4⟩ := he
  simp only [Nat.cast_one, one_mul] at o1 o2 o3 o4
  have n1 : (0:ℝ) ≤ o.1 := by positivity
  have n2 : (0:ℝ) ≤ o.2.2.1 := by positivity
  have n3 : (0:ℝ) ≤ e.1 := by positivity
  have n4 : (0:ℝ) ≤ e.2.2.1 := by positivity
  have c := Real.cos_add (k * h) h
  have s := Real.sin_add (k * h) h
  have ek : ((k + 1 : ℕ) : ℝ) * h = k * h + h := by push_cast; ring
  set C := P * Real.cos (k * h)
  set S := P * Real.sin (k * h)
  set C1 := P * Real.cos h
  set S1 := P * Real.sin h
  have m1 : (e.1:ℝ) * o.1 ≤ C * C1 := mul_le_mul e1 o1 n1 (n3.trans e1)
  have m2 : C * C1 ≤ e.2.1 * o.2.1 := mul_le_mul e2 o2 (n1.trans o1) (n3.trans (e1.trans e2))
  have m3 : (e.2.2.1:ℝ) * o.2.2.1 ≤ S * S1 := mul_le_mul e3 o3 n2 (n4.trans e3)
  have m4 : S * S1 ≤ e.2.2.2 * o.2.2.2 := mul_le_mul e4 o4 (n2.trans o3) (n4.trans (e3.trans e4))
  have m5 : (e.2.2.1:ℝ) * o.1 ≤ S * C1 := mul_le_mul e3 o1 n1 (n4.trans e3)
  have m6 : S * C1 ≤ e.2.2.2 * o.2.1 := mul_le_mul e4 o2 (n1.trans o1) (n4.trans (e3.trans e4))
  have m7 : (e.1:ℝ) * o.2.2.1 ≤ C * S1 := mul_le_mul e1 o3 n2 (n3.trans e1)
  have m8 : C * S1 ≤ e.2.1 * o.2.2.2 := mul_le_mul e2 o4 (n2.trans o3) (n3.trans (e1.trans e2))
  have i1 : P * (P * Real.cos (((k + 1 : ℕ) : ℝ) * h)) = C * C1 - S * S1 := by rw [ek, c]; ring
  have i2 : P * (P * Real.sin (((k + 1 : ℕ) : ℝ) * h)) = S * C1 + C * S1 := by rw [ek, s]; ring
  constructor
  · rcases s1 with s1 | s1
    · rw [Nat.le_zero.1 s1]; simpa using mul_nonneg P0.le cp
    · have s1 : (P:ℝ) * f.1 + e.2.2.2 * o.2.2.2 ≤ e.1 * o.1 := by exact_mod_cast s1
      refine le_of_mul_le_mul_left ?_ P0; simp only [i1]; linarith
  all_goals refine le_of_mul_le_mul_left ?_ P0; simp only [i1, i2]; linarith

lemma steps_sound {P : ℕ} (hP : 0 < P) {h : ℝ} {o : ℕ × ℕ × ℕ × ℕ} (ho : Enc P h 1 o) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ × ℕ) (k : ℕ), Enc P h k e → stepsOK P o e l = true →
      (∀ j ≤ k + l.length, 0 ≤ Real.cos (j * h)) → ∀ i (hi : i < (e :: l).length), Enc P h (k + i) ((e :: l)[i])
  | [], e, k, he, _, _, i, hi => by
      obtain rfl : i = 0 := by simpa using hi
      simpa using he
  | f :: l, e, k, he, hs, cp, i, hi => by
      simp only [stepsOK, Bool.and_eq_true] at hs
      cases i with
      | zero => simpa using he
      | succ i =>
        have := steps_sound hP ho l f (k + 1) (ho.step hP he hs.1 (cp _ (by simp))) hs.2
          (fun j hj => cp j (by simp only [List.length_cons]; omega)) i (by simpa using hi)
        rw [show k + (i + 1) = k + 1 + i by ring]
        simpa using this

/-! ### Values of `wave` -/

/-- `t` is at least `10⁷ |wave (a/b)|` at an angle with cosine at most `c/P`; `375` is the interpolation error. -/
def upOK (P a b : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble (a ^ 2 * e.2.1 ^ 2 * (10 ^ 14 - (t - 375) ^ 2)) ((t - 375) ^ 2 * b ^ 2 * P ^ 2) && Nat.ble 375 t

def lowOK (P : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble ((t + 375) ^ 2 * (P ^ 2 + e.1 ^ 2)) (e.1 ^ 2 * 10 ^ 14)

def allOK {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: l, b :: m => f a b && allOK f l m

lemma allOK_get {α β : Type} {f : α → β → Bool} : ∀ {l : List α} {m : List β}, allOK f l m = true →
    ∀ i (hm : i < m.length), ∃ hl : i < l.length, f l[i] m[i] = true
  | _, [], _, i, hm => by simp at hm
  | [], _ :: _, h, _, _ => by simp [allOK] at h
  | a :: l, b :: m, h, i, hm => by
      simp only [allOK, Bool.and_eq_true] at h
      cases i with
      | zero => exact ⟨by simp, by simpa using h.1⟩
      | succ i =>
        obtain ⟨hl, h'⟩ := allOK_get h.2 i (by simpa using hm)
        exact ⟨by simpa using hl, by simpa using h'⟩

lemma up_sound {P a b : ℕ} (hP : 0 < P) (hb : 0 < b) {e : ℕ × ℕ × ℕ × ℕ} {t : ℕ} (h : upOK P a b e t = true)
    {s : ℝ} (c0 : 0 ≤ Real.cos s) (c1 : P * Real.cos s ≤ e.2.1) :
    10 ^ 7 * |wave ((a : ℝ) / b) s| + 375 ≤ t := by
  simp only [upOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h, h2⟩ := h
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left] at h
  have u0 : (0:ℝ) ≤ u := by positivity
  suffices H : (10 ^ 7 * |wave ((a : ℝ) / b) s|) ≤ u by push_cast; linarith
  refine le_of_sq_le_sq ?_ u0
  rw [mul_pow, sq_abs, wave, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have h' : (a:ℝ) ^ 2 * e.2.1 ^ 2 * (10 ^ 14 - u ^ 2) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by
    have q : ((10 ^ 14 : ℕ) : ℝ) - ((u ^ 2 : ℕ) : ℝ) ≤ ((10 ^ 14 - u ^ 2 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      have : 10 ^ 14 ≤ (10 ^ 14 - u ^ 2) + u ^ 2 := by omega
      exact_mod_cast this
    have h' : (a:ℝ) ^ 2 * e.2.1 ^ 2 * ((10 ^ 14 - u ^ 2 : ℕ) : ℝ) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by exact_mod_cast h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h'
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using q
  rcases le_or_gt (10 ^ 14 : ℝ) (u ^ 2) with hu | hu
  · have q : 0 ≤ ((a:ℝ) / b * Real.cos s) ^ 2 := sq_nonneg _
    nlinarith
  · have c2 : (P * Real.cos s) ^ 2 ≤ (e.2.1:ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
    have h3 : (a:ℝ) ^ 2 * (P * Real.cos s) ^ 2 * (10 ^ 14 - u ^ 2) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by
      refine le_trans ?_ h'
      have : (0:ℝ) ≤ 10 ^ 14 - u ^ 2 := by linarith
      gcongr
    have h4 : ((a:ℝ) / b * Real.cos s) ^ 2 * (10 ^ 14 - u ^ 2) ≤ u ^ 2 := by
      have e1 : ((a:ℝ) / b * Real.cos s) ^ 2 * (10 ^ 14 - u ^ 2) =
          ((a:ℝ) ^ 2 * (P * Real.cos s) ^ 2 * (10 ^ 14 - u ^ 2)) / (b ^ 2 * P ^ 2) := by field_simp
      rw [e1, div_le_iff₀ (by positivity)]; linarith
    linarith

lemma low_sound {P : ℕ} (hP : 0 < P) {e : ℕ × ℕ × ℕ × ℕ} {t : ℕ} (h : lowOK P e t = true)
    {s : ℝ} (c1 : (e.1 : ℝ) ≤ P * Real.cos s) : (t : ℝ) + 375 ≤ 10 ^ 7 * |wave 1 s| := by
  simp only [lowOK, Nat.ble_eq] at h
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have h : ((t:ℝ) + 375) ^ 2 * (P ^ 2 + e.1 ^ 2) ≤ e.1 ^ 2 * 10 ^ 14 := by exact_mod_cast h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_abs, wave, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    le_div_iff₀ (by positivity), one_mul]
  have e0 : (0:ℝ) ≤ e.1 := by positivity
  have c2 : (e.1:ℝ) ^ 2 ≤ (P * Real.cos s) ^ 2 := pow_le_pow_left₀ e0 c1 2
  have t0 : (0:ℝ) ≤ ((t:ℝ) + 375) ^ 2 := by positivity
  rcases le_or_gt (((t:ℝ) + 375) ^ 2) (10 ^ 14) with ht | ht
  · have h3 : ((t:ℝ) + 375) ^ 2 * P ^ 2 ≤ (P * Real.cos s) ^ 2 * (10 ^ 14 - ((t:ℝ) + 375) ^ 2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right c2 (by linarith)); linarith
    have : ((t:ℝ) + 375) ^ 2 ≤ Real.cos s ^ 2 * (10 ^ 14 - ((t:ℝ) + 375) ^ 2) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < P ^ 2)
      nlinarith
    linarith
  · exfalso
    have : (0:ℝ) < ((t:ℝ) + 375) ^ 2 * P ^ 2 := by nlinarith [pow_pos P0 2]
    nlinarith [sq_nonneg (e.1:ℝ)]

/-! ### Tables -/

/-- `min (k mod m, m - k mod m)`. -/
def fold (m : ℕ) (k : ℤ) : ℕ := min (k % m).toNat (m - (k % m).toNat)

def tab (m : ℕ) (H : List ℕ) (k : ℤ) : ℕ := H.getD (fold m k) 0

lemma tab_per (m : ℕ) (H : List ℕ) (k : ℤ) : tab m H (k + m) = tab m H k := by
  unfold tab fold; rw [Int.add_emod_right]

lemma fold_cases {m : ℕ} (hm : 0 < m) (k : ℤ) :
    ∃ q : ℤ, k = q * m + fold m k ∨ k = q * m - fold m k := by
  have m0 : (0:ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg k m0.ne'
  have h2 := Int.emod_lt_of_pos k m0
  have h3 := Int.emod_add_mul_ediv k m
  unfold fold
  rcases min_choice (k % m).toNat (m - (k % m).toNat) with e | e <;> rw [e]
  · exact ⟨k / m, Or.inl (by rw [Int.toNat_of_nonneg h1]; linarith [mul_comm (k / (m:ℤ)) (m:ℤ)])⟩
  · refine ⟨k / m + 1, Or.inr ?_⟩
    rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg h1]; linarith [mul_comm (k / (m:ℤ)) (m:ℤ)]

lemma fold_le {m : ℕ} (k : ℤ) : 2 * fold m k ≤ m := by unfold fold; omega

lemma abs_cos_int (q : ℤ) (s : ℝ) : |Real.cos (q * Real.pi + s)| = |Real.cos s| := by
  rw [Real.cos_add, Real.sin_int_mul_pi, zero_mul, sub_zero, abs_mul, Real.abs_cos_int_mul_pi, one_mul]

lemma wave_congr (r : ℝ) {s t : ℝ} (h : |Real.cos s| = |Real.cos t|) : |wave r s| = |wave r t| := by
  have e : ∀ s, |wave r s| = |r| * |Real.cos s| / √(1 + (r ^ 2 * |Real.cos s| ^ 2)) := by
    intro s
    unfold wave
    rw [abs_div, abs_mul, abs_of_pos (root_pos _), mul_pow, sq_abs]
  rw [e, e, h]

/-- The conditions on the numbers of a table for `|wave (a/b)|`. -/
theorem upTable {n P a b : ℕ} (hn : 0 < n) (hP : 0 < P) (hb : 0 < b) (he : 0.14 * hh n ^ 2 * 10 ^ 7 ≤ 375)
    {l : List (ℕ × ℕ × ℕ × ℕ)} (hl : ∀ i (hi : i < l.length), Enc P (hh n) i l[i]) {H : List ℕ}
    (hH : allOK (upOK P a b) l H = true) (hlen : n < 2 * H.length) : UpTable n ((a:ℝ) / b) (tab n H) := by
  have hπ := Real.pi_pos
  have h0 := hh_pos hn
  have hnh : (n:ℝ) * hh n = Real.pi := by unfold hh; field_simp
  refine ⟨tab_per n H, fun k => ?_⟩
  set i := fold n k with hi
  have i2 := fold_le (m := n) k
  have iH : i < H.length := by omega
  obtain ⟨il, hu⟩ := allOK_get hH i iH
  have eq : tab n H k = H[i] := by unfold tab; rw [← hi, List.getD_eq_getElem _ _ iH]
  have ir : (i:ℝ) * hh n ≤ Real.pi / 2 := by
    have h2 : (2:ℝ) * i ≤ n := by exact_mod_cast i2
    have h3 := mul_le_mul_of_nonneg_right h2 h0.le
    rw [hnh] at h3
    clear he
    linarith
  have ip : 0 ≤ (i:ℝ) * hh n := by positivity
  have c0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := i * hh n) (by linarith) ir
  have := up_sound hP hb hu c0 (hl i il).ch
  rw [eq]
  have cw : |wave ((a:ℝ) / b) (k * hh n)| = |wave ((a:ℝ) / b) (i * hh n)| := by
    apply wave_congr
    obtain ⟨q, h | h⟩ := fold_cases hn k
    · have : (k:ℝ) * hh n = q * Real.pi + i * hh n := by
        have h' : (k:ℝ) = q * n + i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, abs_cos_int]
    · have : (k:ℝ) * hh n = q * Real.pi + -(i * hh n) := by
        have h' : (k:ℝ) = q * n - i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, abs_cos_int, Real.cos_neg]
  rw [cw]; linarith

theorem lowTable {n m P : ℕ} (hm : 0 < m) (hn : n = 4 * m) (hP : 0 < P)
    (he : 0.14 * hh n ^ 2 * 10 ^ 7 ≤ 375) {l : List (ℕ × ℕ × ℕ × ℕ)}
    (hl : ∀ i (hi : i < l.length), Enc P (hh n) i l[i]) {H : List ℕ}
    (hH : allOK (lowOK P) l H = true) (hlen : m < H.length) : LowTable n (tab (2 * m) H) := by
  have hπ := Real.pi_pos
  have h0 := hh_pos (n := n) (by omega)
  have hnh : ((2 * m : ℕ):ℝ) * hh n = Real.pi / 2 := by unfold hh; rw [hn]; push_cast; field_simp; norm_num
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := tab_per (2 * m) H k
    rwa [show (((2 * m : ℕ)) : ℤ) = (n:ℤ) / 2 by omega] at this
  set i := fold (2 * m) k with hi
  have i2 := fold_le (m := 2 * m) k
  have iH : i < H.length := by omega
  obtain ⟨il, hu⟩ := allOK_get hH i iH
  have eq : tab (2 * m) H k = H[i] := by unfold tab; rw [← hi, List.getD_eq_getElem _ _ iH]
  have := low_sound hP hu (hl i il).cl
  rw [eq]
  have cw : low (k * hh n) = low (i * hh n) := by
    obtain ⟨q, h | h⟩ := fold_cases (m := 2 * m) (by omega) k
    · have : (k:ℝ) * hh n = i * hh n + q * (Real.pi / 2) := by
        have h' : (k:ℝ) = q * (2 * m : ℕ) + i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, low_perz]
    · have : (k:ℝ) * hh n = -(i * hh n) + q * (Real.pi / 2) := by
        have h' : (k:ℝ) = q * (2 * m : ℕ) - i := by exact_mod_cast h
        rw [h', ← hnh]; ring
      rw [this, low_perz]
      unfold low
      rw [wave_congr 1 (t := i * hh n) (by rw [Real.cos_neg]),
        wave_congr 1 (s := -(i * hh n) + Real.pi / 2) (t := i * hh n + Real.pi / 2)
        (by rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg, abs_neg])]
  have : |wave 1 (i * hh n)| ≤ low (i * hh n) := le_max_left _ _
  rw [cw]; linarith

/-! ### Certificates -/

/-- `∑ (x - y)`, truncated at 0. -/
def ssum : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => (x - y) + ssum xs ys
  | _, _ => 0

def tails (R : ℕ) (W : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, x :: l => Nat.ble (ssum (x :: l) W) R && tails R W k l

def mok : List ℕ → List ℕ → List ℕ → Bool
  | x :: xs, y :: ys, w :: ws => Nat.ble (min x y) w && mok xs ys ws
  | _, _, [] => true
  | _, _, _ => false

def msum : List ℕ → List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys, _ :: ws => min x y + msum xs ys ws
  | _, _, _ => 0

/-- `D` lists the values of `f` at `0, 1, …`. -/
def Lists (D : List ℕ) (f : ℤ → ℕ) : Prop := ∀ i (h : i < D.length), D[i] = f i

lemma ssum_eq : ∀ (W D : List ℕ) (f : ℤ → ℕ), Lists D f → W.length ≤ D.length →
    ssum D W = ∑ j ∈ range W.length, (f j - W.getD j 0)
  | [], D, f, _, _ => by cases D <;> simp [ssum]
  | w :: W, [], f, _, h => by simp at h
  | w :: W, x :: D, f, hD, h => by
      have h0 := hD 0 (by simp)
      have ih := ssum_eq W D (fun k => f (k + 1)) (fun i hi => by
        have := hD (i + 1) (by simpa using hi)
        simpa using this) (by simpa using h)
      rw [ssum, ih, List.length_cons, sum_range_succ', add_comm]
      simp at h0 ⊢; rw [h0]

lemma tails_sound {R : ℕ} {W : List ℕ} : ∀ (k : ℕ) (l : List ℕ), tails R W k l = true →
    ∀ i < k, ssum (l.drop i) W ≤ R
  | 0, _, _, i, hi => by omega
  | _ + 1, [], h, _, _ => by simp [tails] at h
  | k + 1, x :: l, h, i, hi => by
      simp only [tails, Bool.and_eq_true, Nat.ble_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using tails_sound k l h.2 i (by omega)

lemma Lists.drop {D : List ℕ} {f : ℤ → ℕ} (h : Lists D f) (s : ℕ) : Lists (D.drop s) fun k => f (k + s) := by
  intro i hi
  rw [List.getElem_drop, h]; congr 1; push_cast; ring

/-- All shifts `s0 ≤ s < s0 + k` of the table. -/
lemma part_sound {R s0 k n : ℕ} {W D : List ℕ} {f : ℤ → ℕ} (hD : Lists D f) (hW : W.length = n)
    (h : tails R W k (D.drop s0) = true) {s : ℕ} (h1 : s0 ≤ s) (h2 : s < s0 + k) (h3 : s + n ≤ D.length) :
    ∑ j ∈ range n, (f (j + s) - W.getD j 0) ≤ R := by
  have := tails_sound k _ h (s - s0) (by omega)
  rw [List.drop_drop, show s0 + (s - s0) = s by omega,
    ssum_eq _ _ _ (hD.drop s) (by rw [List.length_drop]; omega), hW] at this
  exact this

lemma mok_sound : ∀ (W X Y : List ℕ) (f g : ℤ → ℕ), Lists X f → Lists Y g → mok X Y W = true →
    (∀ j < W.length, min (f j) (g j) ≤ W.getD j 0) ∧ msum X Y W = ∑ j ∈ range W.length, min (f j) (g j)
  | [], X, Y, f, g, _, _, _ => by cases X <;> cases Y <;> simp [msum]
  | w :: W, [], Y, f, g, _, _, h => by simp [mok] at h
  | w :: W, _ :: _, [], f, g, _, _, h => by simp [mok] at h
  | w :: W, x :: X, y :: Y, f, g, hX, hY, h => by
      simp only [mok, Bool.and_eq_true, Nat.ble_eq] at h
      have h0 := hX 0 (by simp)
      have h1 := hY 0 (by simp)
      simp at h0 h1
      obtain ⟨i1, i2⟩ := mok_sound W X Y (fun k => f (k + 1)) (fun k => g (k + 1))
        (fun i hi => by have := hX (i + 1) (by simpa using hi); simpa using this)
        (fun i hi => by have := hY (i + 1) (by simpa using hi); simpa using this) h.2
      constructor
      · intro j hj
        cases j with
        | zero => simpa [← h0, ← h1] using h.1
        | succ j => simpa using i1 j (by simpa using hj)
      · rw [msum, i2, List.length_cons, sum_range_succ', add_comm]
        simp [h0, h1]

/-- **A certificate from lists**: `W j = M j + v j`. -/
theorem cert_of_lists {κ : Type} [Fintype κ] {n K : ℕ} (hn : 0 < n) {T : κ → ℤ → ℕ} {D : κ → List ℕ}
    (hT : ∀ k j, T k (j + n) = T k j) (hD : ∀ k, Lists (D k) (T k)) {A : κ → Set ℤ} {s0 c : κ → ℕ}
    {R : κ → ℕ} {W X Y : List ℕ} {f g : ℤ → ℕ} (pf : ∀ j, f (j + n) = f j) (pg : ∀ j, g (j + n) = g j)
    (hX : Lists X f) (hY : Lists Y g) (hW : W.length = n) (hm : mok X Y W = true)
    (ht : ∀ k, tails (R k) W (c k) ((D k).drop (s0 k)) = true)
    (htot : W.sum + ∑ k, R k ≤ n * K + msum X Y W)
    (hA : ∀ k, ∀ a ∈ A k, ∃ s : ℕ, s0 k ≤ s ∧ s < s0 k + c k ∧ s + n ≤ (D k).length ∧ (n:ℤ) ∣ a + s) :
    Cert n T A (fun j => min (f j) (g j)) K := by
  obtain ⟨m1, m2⟩ := mok_sound W X Y f g hX hY hm
  rw [hW] at m1 m2
  have n0 : (0:ℤ) < n := by exact_mod_cast hn
  have md : ∀ j : ℕ, j < n → ((j:ℤ) % n).toNat = j := fun j hj => by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
  refine ⟨fun j => W.getD (j % n).toNat 0 - min (f j) (g j), R, fun j => ?_, fun k a ha => ?_, ?_⟩
  · simp only [Int.add_emod_right, pf, pg]
  · obtain ⟨s, s1, s2, s3, q, hq⟩ := hA k a ha
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (part_sound (hD k) hW (ht k) s1 s2 s3)
    have hj := mem_range.1 hj
    have := m1 j hj
    simp only [md j hj]
    have e : T k (j - a) = T k (j + s) := by
      have pz : ∀ (q : ℤ) j, T k (j + q * n) = T k j := by
        intro q
        induction q using Int.induction_on with
        | zero => simp
        | succ i ih => intro j; rw [← ih j, ← hT k (j + (i:ℤ) * n)]; ring_nf
        | pred i ih => intro j; rw [← ih j, ← hT k (j + (-(i:ℤ) - 1) * n)]; ring_nf
      rw [← pz q (j - a)]; congr 1; linarith
    rw [e]
    congr 1
    omega
  · have s1 : W.sum = ∑ j ∈ range n, W.getD j 0 := by
      rw [← hW]
      clear * -
      induction W with
      | nil => simp
      | cons w W ih => rw [List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]; simp
    have s2 : ∑ j ∈ range n, (W.getD ((j:ℤ) % n).toNat 0 - min (f j) (g j)) + msum X Y W = W.sum := by
      rw [m2, s1, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      have := m1 j hj
      rw [md j hj]; omega
    show ∑ j ∈ range n, (W.getD ((j:ℤ) % n).toNat 0 - min (f j) (g j)) + _ ≤ _
    omega

end WeightedWinners
