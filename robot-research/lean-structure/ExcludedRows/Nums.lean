import ExcludedRows.Ticks
import ExcludedRows.Data

/-!
# The entries of the tables

`Hs R g0 g1`: the sum for a row `R` of the table (one row for each `B`).  `mark_low`: `4·10⁷` times the probability of "mark and `y`" is at least `12028 / 10¹²` times this sum.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)
open TenRequired (cosI cosI_ok)

def lc (k : ℕ) : ℤ := if k ≤ 480 then (CJ.getD k 0 : ℤ) - 300000 else -(2 * 10 ^ 15)
def uc (k : ℕ) : ℤ := if k ≤ 480 then (CJ.getD k 0 : ℤ) + 300000 else 2 * 10 ^ 15

def cjOK (k : ℕ) : Bool := (decide ((CJ.getD k 0 : ℤ) - 300000 ≤ 0) || decide (2 * ((CJ.getD k 0 : ℤ) - 300000) ^ 2 ≤ 10 ^ 30 + 10 ^ 15 * (cosI k - 2000))) &&
  decide (10 ^ 30 + 10 ^ 15 * (cosI k + 2000) ≤ 2 * ((CJ.getD k 0 : ℤ) + 300000) ^ 2)

theorem cj_checked : (∀ k < 480, cjOK k = true) ∧ CJ.getD 480 0 = 0 := by decide +kernel

lemma cj_ok {k : ℕ} (h : k ≤ 480) : ((CJ.getD k 0 : ℕ) : ℝ) - 300000 ≤ 10 ^ 15 * Cc k ∧ 10 ^ 15 * Cc k ≤ ((CJ.getD k 0 : ℕ) : ℝ) + 300000 := by
  rcases Nat.lt_or_ge k 480 with h' | h'
  swap
  · obtain rfl : k = 480 := by omega
    have : Cc 480 = 0 := by unfold Cc; rw [show ((480:ℕ):ℝ) * hE = π / 2 by push_cast; exact hE480, cos_pi_div_two]
    rw [this, cj_checked.2]; norm_num
  have c := cj_checked.1 k h'
  simp only [cjOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at c
  obtain ⟨c1, c2⟩ := c
  have a := abs_le.1 (cosI_ok k)
  have p := hE_pos'
  have p0 : 0 ≤ Cc k := by
    unfold Cc
    refine cos_nonneg_of_mem_Icc ⟨by have : (0:ℝ) ≤ k * hE := by positivity
                                     linarith [pi_pos], ?_⟩
    rw [← hE480]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.le
  have e : cos (k * TenRequired.hD) = 2 * Cc k ^ 2 - 1 := by
    unfold Cc; rw [← cos_two_mul]; congr 1; unfold hE TenRequired.hD; ring
  rw [e] at a
  generalize ((cosI k : ℤ) : ℝ) = Y at a
  have c2 : (10:ℝ) ^ 30 + 10 ^ 15 * ((cosI k : ℤ) + 2000) ≤ 2 * (((CJ.getD k 0 : ℕ) : ℝ) + 300000) ^ 2 := by exact_mod_cast c2
  have a := abs_le.1 (cosI_ok k)
  rw [e] at a
  have X0 : (0:ℝ) ≤ ((CJ.getD k 0 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · rcases c1 with c1 | c1
    · have c1 : ((CJ.getD k 0 : ℕ) : ℝ) - 300000 ≤ 0 := by exact_mod_cast c1
      exact c1.trans (by positivity)
    · have c1 : 2 * (((CJ.getD k 0 : ℕ) : ℝ) - 300000) ^ 2 ≤ (10:ℝ) ^ 30 + 10 ^ 15 * ((cosI k : ℤ) - 2000) := by exact_mod_cast c1
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow]; have := a.1; norm_num at this c1 ⊢; linarith
  · refine le_of_sq_le_sq ?_ (by linarith)
    rw [mul_pow]; have := a.2; norm_num at this c2 ⊢; linarith

lemma Cc_abs (k : ℕ) : -1 ≤ Cc k ∧ Cc k ≤ 1 := ⟨neg_one_le_cos _, cos_le_one _⟩

lemma lc_le (k : ℕ) : (lc k : ℝ) ≤ 10 ^ 15 * Cc k := by
  unfold lc; split_ifs with h
  · push_cast; exact (cj_ok h).1
  · push_cast; have := (Cc_abs k).1; linarith
lemma le_uc (k : ℕ) : 10 ^ 15 * Cc k ≤ (uc k : ℝ) := by
  unfold uc; split_ifs with h
  · push_cast; exact (cj_ok h).2
  · push_cast; have := (Cc_abs k).2; linarith

/-- The number of steps for `β`. -/
abbrev NB : ℕ := 147
theorem BL_checked : ∀ j < NB, BL.getD j 0 < 480 := by decide +kernel
lemma BL_lt {j : ℕ} (hj : j < NB) : BL.getD j 0 < 480 := BL_checked j hj

lemma sin_tick {q : ℕ} (h : q ≤ 480) : sin (q * hE) = Cc (480 - q) := by
  unfold Cc; rw [← cos_pi_div_two_sub, ← hE480, Nat.cast_sub h]; congr 1; push_cast; ring

/-! ### The numbers `τ_i` -/

theorem tau_checked : ((List.range 241).all fun i => decide (0 < lc i) && decide (((TL.getD i 0 : ℕ) : ℤ) ^ 2 * lc i ^ 2 ≤ (3 * lc i ^ 2 - 10 ^ 30) * 10 ^ 24) &&
    decide ((3 * uc i ^ 2 - 10 ^ 30) * 10 ^ 24 ≤ ((TU.getD i 0 : ℕ) : ℤ) ^ 2 * uc i ^ 2)) = true := by decide +kernel

theorem w_checked : ((List.range 240).all fun i => Nat.beq (Wd.getD i 0 + TU.getD (i + 1) 0) (TL.getD i 0)) = true := by decide +kernel

lemma tau_num {i : ℕ} (h : i ≤ 240) : ((TL.getD i 0 : ℕ) : ℝ) ≤ 10 ^ 12 * tau i ∧ 10 ^ 12 * tau i ≤ (TU.getD i 0 : ℕ) ∧ (0:ℝ) < lc i := by
  have k := List.all_eq_true.1 tau_checked i (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨a, b⟩, c⟩ := k
  obtain ⟨c1, c0⟩ := Cc_ge h
  obtain ⟨t1, t2⟩ := tau_sq h
  have l := lc_le i
  have u := le_uc i
  have a : (0:ℝ) < lc i := by exact_mod_cast a
  have b : ((TL.getD i 0 : ℕ) : ℝ) ^ 2 * (lc i : ℝ) ^ 2 ≤ (3 * (lc i : ℝ) ^ 2 - 10 ^ 30) * 10 ^ 24 := by exact_mod_cast b
  have c : (3 * (uc i : ℝ) ^ 2 - 10 ^ 30) * 10 ^ 24 ≤ ((TU.getD i 0 : ℕ) : ℝ) ^ 2 * (uc i : ℝ) ^ 2 := by exact_mod_cast c
  generalize ((TL.getD i 0 : ℕ) : ℝ) = X at *
  have Y0 : (0:ℝ) ≤ (TU.getD i 0 : ℕ) := Nat.cast_nonneg _
  generalize ((TU.getD i 0 : ℕ) : ℝ) = Y at *
  have u0 : (0:ℝ) < uc i := lt_of_lt_of_le (by positivity) u
  generalize (lc i : ℝ) = L at *
  generalize (uc i : ℝ) = U at *
  refine ⟨?_, ?_, a⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, t1]
    have : X ^ 2 ≤ (3 - 10 ^ 30 / L ^ 2) * 10 ^ 24 := by
      have : (3 - 10 ^ 30 / L ^ 2) * 10 ^ 24 = (3 * L ^ 2 - 10 ^ 30) * 10 ^ 24 / L ^ 2 := by field_simp
      rw [this, le_div_iff₀ (by positivity)]; exact b
    have k : 1 / Cc i ^ 2 ≤ 10 ^ 30 / L ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ a.le l 2
      rw [mul_pow] at this; norm_num at this ⊢; linarith
    norm_num at this k ⊢; linarith
  · refine le_of_sq_le_sq ?_ Y0
    rw [mul_pow, t1]
    have : (3 - 10 ^ 30 / U ^ 2) * 10 ^ 24 ≤ Y ^ 2 := by
      have : (3 - 10 ^ 30 / U ^ 2) * 10 ^ 24 = (3 * U ^ 2 - 10 ^ 30) * 10 ^ 24 / U ^ 2 := by field_simp
      rw [this, div_le_iff₀ (by positivity)]; exact c
    have k : 10 ^ 30 / U ^ 2 ≤ 1 / Cc i ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ (by positivity) u 2
      rw [mul_pow] at this; norm_num at this ⊢; linarith
    norm_num at this k ⊢; linarith

lemma w_num {i : ℕ} (h : i < 240) : ((Wd.getD i 0 : ℕ) : ℝ) ≤ 10 ^ 12 * (tau i - tau (i + 1)) := by
  have k := Nat.eq_of_beq_eq_true (List.all_eq_true.1 w_checked i (List.mem_range.2 h))
  have k : ((Wd.getD i 0 : ℕ) : ℝ) + (TU.getD (i + 1) 0 : ℕ) = (TL.getD i 0 : ℕ) := by exact_mod_cast k
  have a := (tau_num (show i ≤ 240 by omega)).1
  have b := (tau_num (show i + 1 ≤ 240 by omega)).2.1
  linarith

/-! ### The rows -/

/-- The check of one entry. -/
def entryOK (B i q q' : ℕ) : Bool :=
  (Nat.ble 480 q || (decide (0 ≤ lc (480 - q) ∨ q = 0) && let L := 10 ^ 27 - (TL.getD (i + 1) 0 : ℤ) * lc B
      decide ((if 0 ≤ L then L * uc i else L * lc i) ≤ lc (480 - q) * lc (480 - B) * 10 ^ 12))) &&
  (Nat.beq q' 0 || (Nat.ble q' 480 && decide (0 ≤ (TL.getD (i + 1) 0 : ℤ) * lc B - 10 ^ 27) &&
      decide (uc (480 - q') * uc (480 - B) * 10 ^ 12 ≤ ((TL.getD (i + 1) 0 : ℤ) * lc B - 10 ^ 27) * lc (i + 1))))

def rowOK (B : ℕ) (R : List (ℕ × ℕ)) : Bool := decide (0 ≤ lc (480 - B)) && decide (0 ≤ lc B) && (List.range 240).all fun i => entryOK B i (R.getD i (480, 0)).1 (R.getD i (480, 0)).2

lemma entry_sound {B i q q' : ℕ} (hB : B < 480) (hi : i < 240) (s1 : 0 ≤ lc (480 - B)) (s2 : 0 ≤ lc B) (h : entryOK B i q q' = true) :
    (480 ≤ q ∨ Row B i q) ∧ (q' = 0 ∨ q' ≤ 480 ∧ Row' B i q') := by
  simp only [entryOK, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := h2.imp Nat.eq_of_beq_eq_true id
  have T1 := (tau_num (show i + 1 ≤ 240 by omega)).1
  have c1 := (Cc_ge (show i ≤ 240 by omega)).2
  have c2 := (Cc_ge (show i + 1 ≤ 240 by omega)).2
  have l1 := (tau_num (show i ≤ 240 by omega)).2.2
  have l2 := (tau_num (show i + 1 ≤ 240 by omega)).2.2
  have s1 : (0:ℝ) ≤ lc (480 - B) := by exact_mod_cast s1
  have s2 : (0:ℝ) ≤ lc B := by exact_mod_cast s2
  have b1 := lc_le (480 - B); have b2 := lc_le B; have b1' := le_uc (480 - B)
  have i1 := lc_le i; have i2 := le_uc i; have i3 := lc_le (i + 1)
  have T0 : (0:ℝ) ≤ (TL.getD (i + 1) 0 : ℕ) := Nat.cast_nonneg _
  have sB := sin_tick hB.le
  have t0 : 0 ≤ tau (i + 1) := sqrt_nonneg _
  have cB : 0 ≤ Cc B := by nlinarith
  have TB : ((TL.getD (i + 1) 0 : ℕ) : ℝ) * lc B ≤ 10 ^ 27 * (tau (i + 1) * Cc B) := by
    have := mul_le_mul T1 b2 s2 (by positivity)
    norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | ⟨q0, h1⟩
    · exact Or.inl h1
    by_cases q2 : 480 ≤ q
    · exact Or.inl q2
    right
    unfold Row
    rw [sin_tick (by omega : q ≤ 480), sB]
    have sq : (lc (480 - q) : ℝ) * lc (480 - B) ≤ 10 ^ 30 * (Cc (480 - q) * Cc (480 - B)) := by
      have p2 : 0 ≤ Cc (480 - B) := by nlinarith
      have b3 := lc_le (480 - q)
      rcases q0 with q0 | q0
      · have q0 : (0:ℝ) ≤ lc (480 - q) := by exact_mod_cast q0
        have := mul_le_mul b3 b1 s1 (by linarith)
        norm_num at this ⊢; linarith
      · subst q0
        have z : Cc 480 = 0 := by unfold Cc; rw [show ((480:ℕ):ℝ) * hE = π / 2 by push_cast; exact hE480, cos_pi_div_two]
        have : lc 480 ≤ 0 := by decide +kernel
        have : (lc 480 : ℝ) ≤ 0 := by exact_mod_cast this
        rw [Nat.sub_zero, z]; nlinarith
    set L : ℤ := 10 ^ 27 - (TL.getD (i + 1) 0 : ℤ) * lc B with hL
    have hL' : (L : ℝ) = 10 ^ 27 - ((TL.getD (i + 1) 0 : ℕ) : ℝ) * lc B := by rw [hL]; push_cast; ring
    have k1 : 10 ^ 27 * (1 - tau (i + 1) * Cc B) ≤ L := by rw [hL']; linarith
    have k2 : (L : ℝ) * (10 ^ 15 * Cc i) ≤ lc (480 - q) * lc (480 - B) * 10 ^ 12 := by
      split_ifs at h1 with g
      · have g : (0:ℝ) ≤ L := by exact_mod_cast g
        have h1 : (L : ℝ) * uc i ≤ lc (480 - q) * lc (480 - B) * 10 ^ 12 := by exact_mod_cast h1
        exact (mul_le_mul_of_nonneg_left i2 g).trans h1
      · have g : (L : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 g).le
        have h1 : (L : ℝ) * lc i ≤ lc (480 - q) * lc (480 - B) * 10 ^ 12 := by exact_mod_cast h1
        exact (mul_le_mul_of_nonpos_left i1 g).trans h1
    have k3 := mul_le_mul_of_nonneg_right k1 (show (0:ℝ) ≤ 10 ^ 15 * Cc i by positivity)
    norm_num at k2 k3 sq ⊢; linarith
  · rcases h2 with h2 | ⟨⟨q1, g⟩, h2⟩
    · exact Or.inl h2
    right
    refine ⟨q1, ?_⟩
    unfold Row'
    rw [sin_tick q1, sB]
    have g : (0:ℝ) ≤ ((TL.getD (i + 1) 0 : ℕ) : ℝ) * lc B - 10 ^ 27 := by exact_mod_cast g
    have h2 : (uc (480 - q') : ℝ) * uc (480 - B) * 10 ^ 12 ≤ (((TL.getD (i + 1) 0 : ℕ) : ℝ) * lc B - 10 ^ 27) * lc (i + 1) := by exact_mod_cast h2
    have p1 : 0 ≤ Cc (480 - q') := by
      rw [← sin_tick q1]
      have p := hE_pos'
      refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      have : (q':ℝ) * hE ≤ 480 * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast q1) p.le
      rw [hE480] at this; linarith [pi_pos]
    have p2 : 0 ≤ Cc (480 - B) := by nlinarith
    have b3 := le_uc (480 - q')
    have k1 := mul_le_mul b3 b1' (by positivity) (le_trans (by positivity) b3)
    have k2 := mul_le_mul_of_nonneg_left i3 g
    have k3 := mul_le_mul_of_nonneg_right TB (show (0:ℝ) ≤ 10 ^ 15 * Cc (i + 1) by positivity)
    norm_num at h2 k1 k2 k3 ⊢; linarith

end ExcludedRows
