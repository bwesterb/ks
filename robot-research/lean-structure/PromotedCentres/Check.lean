import PromotedCentres.Net

/-!
# The checks for the kernel

Lists of natural numbers, unit `10⁻⁸`.  `upTab`, `lowTab`: tables above `|wave|` and below `glow`; `pens`: the penalty.
-/

namespace PromotedCentres

open Finset WeightedWinners

/-! ### The tables -/

/-- `t - q` is at least `10⁸ |wave (a / b)|` at an angle with cosine at most `e.2.1 / P`; `q` is the error of a chord. -/
def upOK' (P a b q : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (t : ℕ) : Bool :=
  Nat.ble (a ^ 2 * e.2.1 ^ 2 * (10 ^ 16 - (t - q) ^ 2)) ((t - q) ^ 2 * b ^ 2 * P ^ 2) && Nat.ble q t

/-- `t` is at most `10⁸ wave (a / b)` at an angle with cosine at least `c / P`. -/
def lw (P a b c t : ℕ) : Bool := Nat.ble (t ^ 2 * (b ^ 2 * P ^ 2 + a ^ 2 * c ^ 2)) (a ^ 2 * c ^ 2 * 10 ^ 16)

/-- In every cell both ends lie below the same arch. -/
def cells (P a b a' b' : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool
  | e :: e' :: l, t :: t' :: m => ((lw P a b e.1 t && lw P a b e'.1 t') || (lw P a' b' e.2.2.1 t && lw P a' b' e'.2.2.1 t')) &&
      cells P a b a' b' (e' :: l) (t' :: m)
  | _, [_] => true
  | _, _ => false

lemma cells_get {P a b a' b' : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ × ℕ)} {m : List ℕ}, cells P a b a' b' l m = true →
    ∀ i (hm : i + 1 < m.length), ∃ hl : i + 1 < l.length,
      (lw P a b l[i].1 m[i] = true ∧ lw P a b l[i + 1].1 m[i + 1] = true) ∨
      (lw P a' b' l[i].2.2.1 m[i] = true ∧ lw P a' b' l[i + 1].2.2.1 m[i + 1] = true)
  | e :: e' :: l, t :: t' :: m, h, i, hm => by
      simp only [cells, Bool.and_eq_true, Bool.or_eq_true] at h
      cases i with
      | zero => exact ⟨by simp, by simpa using h.1⟩
      | succ i =>
        obtain ⟨hl, h'⟩ := cells_get h.2 i (by simpa using hm)
        exact ⟨by simpa using hl, by simpa using h'⟩
  | _, [_], _, i, hm => by simp at hm
  | _, [], h, i, hm => by simp at hm
  | [], _ :: _ :: _, h, _, _ => by simp [cells] at h
  | [_], _ :: _ :: _, h, _, _ => by simp [cells] at h

section
variable {P a b : ℕ}

lemma up_sound' {q : ℕ} (hP : 0 < P) (hb : 0 < b) {e : ℕ × ℕ × ℕ × ℕ} {t : ℕ} (h : upOK' P a b q e t = true)
    {s : ℝ} (c0 : 0 ≤ Real.cos s) (c1 : P * Real.cos s ≤ e.2.1) : 10 ^ 8 * |wave ((a : ℝ) / b) s| + q ≤ t := by
  simp only [upOK', Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h, h2⟩ := h
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [Nat.add_sub_cancel_left] at h
  have u0 : (0:ℝ) ≤ u := by positivity
  suffices H : (10 ^ 8 * |wave ((a : ℝ) / b) s|) ≤ u by push_cast; linarith
  refine le_of_sq_le_sq ?_ u0
  rw [mul_pow, sq_abs, wave, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  have h' : (a:ℝ) ^ 2 * e.2.1 ^ 2 * (10 ^ 16 - u ^ 2) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by
    have q : ((10 ^ 16 : ℕ) : ℝ) - ((u ^ 2 : ℕ) : ℝ) ≤ ((10 ^ 16 - u ^ 2 : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]
      have : 10 ^ 16 ≤ (10 ^ 16 - u ^ 2) + u ^ 2 := by omega
      exact_mod_cast this
    have h' : (a:ℝ) ^ 2 * e.2.1 ^ 2 * ((10 ^ 16 - u ^ 2 : ℕ) : ℝ) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by exact_mod_cast h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h'
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using q
  rcases le_or_gt (10 ^ 16 : ℝ) (u ^ 2) with hu | hu
  · have q : 0 ≤ ((a:ℝ) / b * Real.cos s) ^ 2 := sq_nonneg _
    nlinarith
  · have c2 : (P * Real.cos s) ^ 2 ≤ (e.2.1:ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) c1 2
    have h3 : (a:ℝ) ^ 2 * (P * Real.cos s) ^ 2 * (10 ^ 16 - u ^ 2) ≤ u ^ 2 * b ^ 2 * P ^ 2 := by
      refine le_trans ?_ h'
      have : (0:ℝ) ≤ 10 ^ 16 - u ^ 2 := by linarith
      gcongr
    have h4 : ((a:ℝ) / b * Real.cos s) ^ 2 * (10 ^ 16 - u ^ 2) ≤ u ^ 2 := by
      have e1 : ((a:ℝ) / b * Real.cos s) ^ 2 * (10 ^ 16 - u ^ 2) =
          ((a:ℝ) ^ 2 * (P * Real.cos s) ^ 2 * (10 ^ 16 - u ^ 2)) / (b ^ 2 * P ^ 2) := by field_simp
      rw [e1, div_le_iff₀ (by positivity)]; linarith
    linarith

lemma lw_sound (hP : 0 < P) (hb : 0 < b) {c t : ℕ} (h : lw P a b c t = true) {s : ℝ} (c1 : (c : ℝ) ≤ P * Real.cos s) :
    (t : ℝ) ≤ 10 ^ 8 * wave ((a : ℝ) / b) s := by
  simp only [lw, Nat.ble_eq] at h
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have e0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  have cs : 0 ≤ Real.cos s := by
    by_contra hn; push Not at hn; have := mul_neg_of_pos_of_neg P0 hn; linarith
  have h : (t:ℝ) ^ 2 * (b ^ 2 * P ^ 2 + a ^ 2 * c ^ 2) ≤ a ^ 2 * c ^ 2 * 10 ^ 16 := by exact_mod_cast h
  have w0 : 0 ≤ wave ((a : ℝ) / b) s := by unfold wave; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, wave, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have c2 : (c:ℝ) ^ 2 ≤ (P * Real.cos s) ^ 2 := pow_le_pow_left₀ e0 c1 2
  have e1 : ((a:ℝ) / b * Real.cos s) ^ 2 = a ^ 2 * (P * Real.cos s) ^ 2 / (b ^ 2 * P ^ 2) := by field_simp
  have d0 : (0:ℝ) < b ^ 2 * P ^ 2 := by positivity
  rw [e1]
  have goal : (t:ℝ) ^ 2 * (b ^ 2 * P ^ 2 + a ^ 2 * (P * Real.cos s) ^ 2) ≤ a ^ 2 * (P * Real.cos s) ^ 2 * 10 ^ 16 := by
    have a0 : (0:ℝ) ≤ a ^ 2 := by positivity
    rcases le_or_gt ((t:ℝ) ^ 2) (10 ^ 16) with ht | ht
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c2 a0) (sub_nonneg.2 ht)
      linarith
    · exfalso
      have p1 : (0:ℝ) < t ^ 2 * (b ^ 2 * P ^ 2) := by positivity
      have p2 : (0:ℝ) ≤ a ^ 2 * c ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left ht.le p2
      linarith
  have : (t:ℝ) ^ 2 * (1 + a ^ 2 * (P * Real.cos s) ^ 2 / (b ^ 2 * P ^ 2)) =
      t ^ 2 * (b ^ 2 * P ^ 2 + a ^ 2 * (P * Real.cos s) ^ 2) / (b ^ 2 * P ^ 2) := by field_simp
  rw [this, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) d0.le

end

variable {n : ℕ}

lemma n_hh (hn : 0 < n) : (n:ℝ) * hh n = Real.pi := by
  unfold hh; have : (n:ℝ) ≠ 0 := by positivity
  field_simp

/-- **A table above `|wave (a / b)|`.** -/
theorem upTab {P a b q : ℕ} {C : ℝ} (hn : 0 < n) (hP : 0 < P) (hb : 0 < b) (hC : ∀ s, |wave'' ((a:ℝ) / b) s| ≤ C)
    (he : 10 ^ 8 * (C / 8 * hh n ^ 2) ≤ q)
    {l : List (ℕ × ℕ × ℕ × ℕ)} (hl : ∀ i (hi : i < l.length), Enc P (hh n) i l[i]) {H : List ℕ}
    (hH : allOK (upOK' P a b q) l H = true) (hlen : n < 2 * H.length) : UpT n (fun s => |wave ((a:ℝ) / b) s|) (tab n H) := by
  have hπ := Real.pi_pos
  have h0 := hh_pos hn
  have hnh := n_hh hn
  have node : ∀ k : ℤ, 10 ^ 8 * |wave ((a:ℝ) / b) (k * hh n)| + q ≤ tab n H k := fun k => by
    set i := WeightedWinners.fold n k with hi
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
    have := up_sound' hP hb hu c0 (hl i il).ch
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
    rw [cw]; exact this
  refine ⟨tab_per n H, fun k t t0 t1 => ?_⟩
  have i := interp (hasDerivAt_wave ((a:ℝ) / b)) (hasDerivAt_wave' _) hC (k * hh n) (hh n) t t0 t1
  have n1 := node k
  have n2 := node (k + 1)
  rw [show ((k + 1 : ℤ) : ℝ) * hh n = k * hh n + hh n by push_cast; ring] at n2
  rw [show ((k:ℝ) + t) * hh n = k * hh n + t * hh n by ring]
  set A := wave ((a:ℝ) / b) (k * hh n)
  set B := wave ((a:ℝ) / b) (k * hh n + hh n)
  have t2 : 0 ≤ 1 - t := by linarith
  have b1 := abs_le.1 i
  have tri : |wave ((a:ℝ) / b) (k * hh n + t * hh n)| ≤ (1 - t) * |A| + t * |B| + C / 8 * hh n ^ 2 := by
    have q1 := mul_le_mul_of_nonneg_left (le_abs_self A) t2
    have q2 := mul_le_mul_of_nonneg_left (neg_abs_le A) t2
    have q3 := mul_le_mul_of_nonneg_left (le_abs_self B) t0
    have q4 := mul_le_mul_of_nonneg_left (neg_abs_le B) t0
    rw [abs_le]; constructor <;> linarith [b1.1, b1.2]
  have m1 := mul_le_mul_of_nonneg_left n1 t2
  have m2 := mul_le_mul_of_nonneg_left n2 t0
  have : (10:ℝ) ^ 8 * |wave ((a:ℝ) / b) (k * hh n + t * hh n)| ≤ 10 ^ 8 * ((1 - t) * |A| + t * |B|) + 10 ^ 8 * (C / 8 * hh n ^ 2) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left tri (by norm_num)
  linarith

lemma glow_perz (ρ σ : ℝ) (q : ℤ) (s : ℝ) : glow ρ σ (q * Real.pi + s) = glow ρ σ s := by
  unfold glow
  rw [wave_congr ρ (abs_cos_int q s), show q * Real.pi + s + Real.pi / 2 = q * Real.pi + (s + Real.pi / 2) by ring,
    wave_congr σ (abs_cos_int q (s + Real.pi / 2))]

lemma glow_neg (ρ σ s : ℝ) : glow ρ σ (-s) = glow ρ σ s := by
  unfold glow
  rw [wave_congr ρ (t := s) (by rw [Real.cos_neg]), wave_congr σ (s := -s + Real.pi / 2) (t := s + Real.pi / 2)
    (by rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_neg, neg_neg, abs_neg])]

/-- **A table below `glow`.** -/
theorem lowTab {m P a b a' b' : ℕ} (hm : 0 < m) (hn : n = 2 * m) (hP : 0 < P) (hb : 0 < b) (hb' : 0 < b')
    {l : List (ℕ × ℕ × ℕ × ℕ)} (hl : ∀ i (hi : i < l.length), Enc P (hh n) i l[i]) {H : List ℕ}
    (hH : cells P a b a' b' l H = true) (hlen : H.length = m + 1) :
    LowT n (glow ((a:ℝ) / b) ((a':ℝ) / b')) (tab n H) := by
  have hπ := Real.pi_pos
  have h0 := hh_pos (n := n) (by omega)
  have hnh := n_hh (n := n) (by omega)
  have hmh : (m:ℝ) * hh n = Real.pi / 2 := by
    have : (n:ℝ) = 2 * m := by exact_mod_cast hn
    rw [this] at hnh; linarith
  -- a cell of the first half
  have cell : ∀ i < m, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * (H.getD i 0 : ℝ) + t * H.getD (i + 1) 0 ≤
      10 ^ 8 * glow ((a:ℝ) / b) ((a':ℝ) / b') ((i + t) * hh n) := by
    intro i hi t t0 t1
    obtain ⟨il, h⟩ := cells_get hH i (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have t2 : 0 ≤ 1 - t := by linarith
    have e1 := hl i (by omega)
    have e2 := hl (i + 1) il
    have ip : 0 ≤ (i:ℝ) * hh n := by positivity
    have iq : (((i + 1 : ℕ) : ℝ)) * hh n ≤ Real.pi / 2 := by
      rw [← hmh]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h0.le
    have ii : (i:ℝ) * hh n ≤ ((i + 1 : ℕ) : ℝ) * hh n := mul_le_mul_of_nonneg_right (by push_cast; linarith) h0.le
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have l1 := lw_sound hP hb h1 e1.cl
      have l2 := lw_sound hP hb h2 e2.cl
      have c := chord_below (r := (a:ℝ) / b) (by positivity) (a := i * hh n) (b := ((i + 1 : ℕ) : ℝ) * hh n) (by linarith) iq ii t0 t1
      rw [show (1 - t) * (i * hh n) + t * (((i + 1 : ℕ) : ℝ) * hh n) = (i + t) * hh n by push_cast; ring] at c
      have g : wave ((a:ℝ) / b) ((i + t) * hh n) ≤ glow ((a:ℝ) / b) ((a':ℝ) / b') ((i + t) * hh n) :=
        (le_abs_self _).trans (le_max_left _ _)
      have m1 := mul_le_mul_of_nonneg_left l1 t2
      have m2 := mul_le_mul_of_nonneg_left l2 t0
      linarith
    · have sc : ∀ u : ℝ, Real.sin u = Real.cos (Real.pi / 2 - u) := fun u => (Real.cos_pi_div_two_sub u).symm
      have l1 := lw_sound hP hb' h1 (by have := e1.sl; rwa [sc] at this)
      have l2 := lw_sound hP hb' h2 (by have := e2.sl; rwa [sc] at this)
      have c := chord_below (r := (a':ℝ) / b') (by positivity) (a := Real.pi / 2 - ((i + 1 : ℕ) : ℝ) * hh n)
        (b := Real.pi / 2 - i * hh n) (by linarith) (by linarith) (by linarith) t2 (by linarith)
      rw [show (1 - (1 - t)) * (Real.pi / 2 - ((i + 1 : ℕ) : ℝ) * hh n) + (1 - t) * (Real.pi / 2 - i * hh n) =
        Real.pi / 2 - (i + t) * hh n by push_cast; ring] at c
      have g : wave ((a':ℝ) / b') (Real.pi / 2 - (i + t) * hh n) ≤ glow ((a:ℝ) / b) ((a':ℝ) / b') ((i + t) * hh n) := by
        refine (le_abs_self _).trans (le_trans (le_of_eq ?_) (le_max_right _ _))
        refine wave_congr _ ?_
        rw [Real.cos_pi_div_two_sub, Real.cos_add_pi_div_two, abs_neg]
      have m1 := mul_le_mul_of_nonneg_left l1 t2
      have m2 := mul_le_mul_of_nonneg_left l2 t0
      linarith
  refine ⟨tab_per n H, fun k t t0 t1 => ?_⟩
  have n0 : (0:ℤ) < n := by omega
  have k1 := Int.emod_nonneg k n0.ne'
  have k2 := Int.emod_lt_of_pos k n0
  have k3 := Int.emod_add_mul_ediv k n
  set q := k / n
  have k3r : (k:ℝ) = q * n + ((k % n : ℤ) : ℝ) := by exact_mod_cast (by linarith [mul_comm q (n:ℤ)] : k = q * n + k % n)
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le k1
  rw [hp] at k1 k2 k3 k3r
  have k4 : (k + 1) % n = if p + 1 = n then 0 else (p:ℤ) + 1 := by
    have : k + 1 = (p + 1 : ℤ) + n * q := by linarith
    rw [this, Int.add_mul_emod_self_left]
    split_ifs with h
    · rw [show (p:ℤ) + 1 = n by exact_mod_cast h, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have f1 : WeightedWinners.fold n k = min p (n - p) := by unfold WeightedWinners.fold; rw [hp]; simp
  have f2 : WeightedWinners.fold n (k + 1) = if p + 1 = n then 0 else min (p + 1) (n - (p + 1)) := by
    unfold WeightedWinners.fold; rw [k4]; split_ifs with h
    · simp
    · rw [show ((p:ℤ) + 1).toNat = p + 1 by omega]
  unfold tab
  rw [f1, f2]
  rcases lt_or_ge p m with h | h
  · have := cell p h t t0 t1
    rw [if_neg (by omega), show min p (n - p) = p by omega, show min (p + 1) (n - (p + 1)) = p + 1 by omega,
      show ((k:ℝ) + t) * hh n = q * Real.pi + (p + t) * hh n by rw [k3r, ← hnh]; push_cast; ring, glow_perz]
    exact this
  · have := cell (n - 1 - p) (by omega) (1 - t) (by linarith) (by linarith)
    have c : ((n - 1 - p : ℕ) : ℝ) = n - 1 - p := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have e2 : (if p + 1 = n then 0 else min (p + 1) (n - (p + 1))) = n - 1 - p := by split_ifs <;> omega
    rw [e2, show min p (n - p) = n - 1 - p + 1 by omega,
      show ((k:ℝ) + t) * hh n = ((q + 1 : ℤ) : ℝ) * Real.pi + -((((n - 1 - p : ℕ) : ℝ) + (1 - t)) * hh n) by
        rw [k3r, ← hnh, c]; push_cast; ring, glow_perz, glow_neg]
    linarith

/-! ### Cosines -/

lemma enc_one {l u : ℝ} (hn : 2 ≤ n) (h : l ≤ Real.cos (Real.pi / n) ∧ Real.cos (Real.pi / n) ≤ u) (l0 : 0 ≤ l)
    {e : ℕ × ℕ × ℕ × ℕ} (e1 : (e.1 : ℝ) ≤ 10 ^ 15 * l) (e2 : 10 ^ 15 * u ≤ (e.2.1 : ℝ))
    (e3 : (e.2.2.1 : ℝ) ^ 2 + 10 ^ 30 * u ^ 2 ≤ 10 ^ 30) (e4 : (10 : ℝ) ^ 30 ≤ (e.2.2.2 : ℝ) ^ 2 + 10 ^ 30 * l ^ 2) :
    Enc (10 ^ 15) (hh n) 1 e := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have s0 : 0 ≤ Real.sin (Real.pi / n) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self hπ.le (by linarith))
  have sq := Real.sin_sq_add_cos_sq (Real.pi / n)
  have c0 : 0 ≤ Real.cos (Real.pi / n) := l0.trans c1
  have q1 := pow_le_pow_left₀ l0 c1 2
  have q2 := pow_le_pow_left₀ c0 c2 2
  have e : ((1:ℕ):ℝ) * hh n = Real.pi / n := by unfold hh; norm_num
  constructor <;> rw [e] <;> push_cast
  · linarith
  · linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; norm_num at e3 ⊢; linarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]; norm_num at e4 ⊢; linarith

lemma cosList {o : ℕ × ℕ × ℕ × ℕ} (hn : 2 ≤ n) (ho : Enc (10 ^ 15) (hh n) 1 o) {l : List (ℕ × ℕ × ℕ × ℕ)} (hl : 2 * l.length ≤ n)
    (hs : stepsOK (10 ^ 15) o (10 ^ 15, 10 ^ 15, 0, 0) l = true) :
    ∀ i (hi : i < ((10 ^ 15, 10 ^ 15, 0, 0) :: l).length), Enc (10 ^ 15) (hh n) i (((10 ^ 15, 10 ^ 15, 0, 0) :: l)[i]) := by
  intro i hi
  have := steps_sound (P := 10 ^ 15) (by norm_num) ho l (10 ^ 15, 10 ^ 15, 0, 0) 0
    (by constructor <;> norm_num) hs (fun j hj => ?_) i hi
  · rwa [zero_add] at this
  · have hj : (2:ℝ) * j ≤ n := by exact_mod_cast (show 2 * j ≤ n by omega)
    have hπ := Real.pi_pos
    have h0 := hh_pos (n := n) (by omega)
    have := mul_le_mul_of_nonneg_right hj h0.le
    rw [n_hh (by omega)] at this
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have : 0 ≤ (j:ℝ) * hh n := by positivity
                                                         linarith) (by linarith)

/-! ### The penalty -/

/-- `q` is at least `c (cos² - t / 1000)²`. -/
def penOK (P c t : ℕ) (e : ℕ × ℕ × ℕ × ℕ) (q : ℕ) : Bool :=
  Nat.ble (c * (1000 * e.1 ^ 2 - t * P ^ 2) ^ 2) (q * (1000 * P ^ 2) ^ 2) &&
  Nat.ble (c * (t * P ^ 2 - 1000 * e.1 ^ 2) ^ 2) (q * (1000 * P ^ 2) ^ 2) &&
  Nat.ble (c * (1000 * e.2.1 ^ 2 - t * P ^ 2) ^ 2) (q * (1000 * P ^ 2) ^ 2) &&
  Nat.ble (c * (t * P ^ 2 - 1000 * e.2.1 ^ 2) ^ 2) (q * (1000 * P ^ 2) ^ 2)

noncomputable def pen (c t θ : ℝ) : ℝ := c * (Real.cos θ ^ 2 - t / 1000) ^ 2

lemma sq_of_sides {A B : ℕ} {c X : ℕ} (h1 : c * (A - B) ^ 2 ≤ X) (h2 : c * (B - A) ^ 2 ≤ X) : (c:ℝ) * ((A:ℝ) - B) ^ 2 ≤ X := by
  rcases le_total A B with h | h
  · have h2 : (c:ℝ) * ((B - A : ℕ) : ℝ) ^ 2 ≤ X := by exact_mod_cast h2
    rw [Nat.cast_sub h] at h2; linarith [sq_nonneg ((A:ℝ) - B), show ((A:ℝ) - B) ^ 2 = ((B:ℝ) - A) ^ 2 by ring,
      show (c:ℝ) * ((A:ℝ) - B) ^ 2 = c * ((B:ℝ) - A) ^ 2 by ring]
  · have h1 : (c:ℝ) * ((A - B : ℕ) : ℝ) ^ 2 ≤ X := by exact_mod_cast h1
    rwa [Nat.cast_sub h] at h1

lemma pen_sound {P c t : ℕ} (hP : 0 < P) {e : ℕ × ℕ × ℕ × ℕ} {q : ℕ} (h : penOK P c t e q = true) {s : ℝ}
    (c1 : (e.1 : ℝ) ≤ P * Real.cos s) (c2 : P * Real.cos s ≤ e.2.1) : pen c t s ≤ q := by
  simp only [penOK, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have a1 := sq_of_sides h1 h2
  have a2 := sq_of_sides h3 h4
  have P0 : (0:ℝ) < P := by exact_mod_cast hP
  have e0 : (0:ℝ) ≤ e.1 := Nat.cast_nonneg _
  have b1 : (e.1:ℝ) ^ 2 ≤ P ^ 2 * Real.cos s ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ e0 c1 2
  have b2 : (P:ℝ) ^ 2 * Real.cos s ^ 2 ≤ (e.2.1:ℝ) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (e0.trans c1) c2 2
  push_cast at a1 a2
  have P2 : (0:ℝ) < (1000 * P ^ 2) ^ 2 := by positivity
  unfold pen
  refine le_of_mul_le_mul_right ?_ P2
  have e1 : (c:ℝ) * (Real.cos s ^ 2 - t / 1000) ^ 2 * (1000 * P ^ 2) ^ 2 = c * (1000 * (P ^ 2 * Real.cos s ^ 2) - t * P ^ 2) ^ 2 := by ring
  rw [e1]
  generalize (P:ℝ) ^ 2 * Real.cos s ^ 2 = y at *
  have c0 : (0:ℝ) ≤ c := Nat.cast_nonneg _
  rcases le_total (1000 * y) (t * (P:ℝ) ^ 2) with h | h
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) a1
    nlinarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) a2
    nlinarith

/-- The chord error of the penalty. -/
lemma pen_chord {c t : ℝ} (c0 : 0 ≤ c) (t0 : 400 ≤ t) (t1 : t ≤ 600) (a h w : ℝ) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    pen c t (a + w * h) ≤ (1 - w) * pen c t a + w * pen c t (a + h) + c * (44 / 10) / 8 * h ^ 2 := by
  have d1 : ∀ x, HasDerivAt (pen c t) (c * (2 * (Real.cos x ^ 2 - t / 1000) * (-(2 * Real.cos x * Real.sin x)))) x := fun x => by
    refine ((((Real.hasDerivAt_cos x).pow 2).sub_const (t / 1000)).pow 2 |>.const_mul c).congr_deriv ?_
    push_cast; ring_nf; simp; ring
  have d2 : ∀ x, HasDerivAt (fun x => c * (2 * (Real.cos x ^ 2 - t / 1000) * (-(2 * Real.cos x * Real.sin x))))
      (c * (2 * (2 * Real.cos x * Real.sin x) ^ 2 + 2 * (Real.cos x ^ 2 - t / 1000) * (2 * (Real.sin x ^ 2 - Real.cos x ^ 2)))) x := fun x => by
    have a1 := (((Real.hasDerivAt_cos x).pow 2).sub_const (t / 1000)).const_mul 2
    have a2 := (((Real.hasDerivAt_cos x).const_mul 2).mul (Real.hasDerivAt_sin x)).neg
    refine ((a1.mul a2).const_mul c).congr_deriv ?_
    simp; left; ring
  have := interp d1 d2 (C := c * (44 / 10)) (fun x => ?_) a h w w0 w1
  · have := (abs_le.1 this).2; linarith
  · have s := Real.sin_sq_add_cos_sq x
    rw [abs_mul, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    have q0 := sq_nonneg (Real.cos x)
    have q1 := sq_nonneg (Real.sin x)
    have e : (2 * Real.cos x * Real.sin x) ^ 2 = 4 * Real.cos x ^ 2 * Real.sin x ^ 2 := by ring
    rw [e]
    have hs : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith
    rw [hs] at q1 ⊢
    clear s e hs d1 d2
    generalize Real.cos x ^ 2 = y at *
    have p1 := mul_nonneg q0 q1
    have p2 := mul_nonneg q0 (by linarith : 0 ≤ t - 400)
    have p3 := mul_nonneg q0 (by linarith : 0 ≤ 600 - t)
    have p4 := sq_nonneg (y - 1 / 2)
    rw [abs_le]; constructor <;> linarith

/-- `∑ (D (j + s) - L j) + n q ≤ n K` for the shifts `s` from the start of `D` on. -/
def singles (n K : ℕ) (L : List ℕ) : List ℕ → List ℕ → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: l, q :: qs => Nat.ble (ssum (x :: l) L + n * q) (n * K) && singles n K L l qs

lemma singles_sound {n K : ℕ} {L : List ℕ} : ∀ (l qs : List ℕ), singles n K L l qs = true →
    ∀ i (hi : i < qs.length), ssum (l.drop i) L + n * qs[i] ≤ n * K
  | _, [], _, i, hi => by simp at hi
  | [], _ :: _, h, _, _ => by simp [singles] at h
  | x :: l, q :: qs, h, i, hi => by
      simp only [singles, Bool.and_eq_true, Nat.ble_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using singles_sound l qs h.2 i (by simpa using hi)

end PromotedCentres
