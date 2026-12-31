import Mathlib

/-!
# Packed numbers

A natural number read in base `2 ^ w`; sums of digits by one remainder modulo `2 ^ w - 1`.  Used to check sums of costs over all selections at once.
-/

namespace FourLoose

/-- The digit `s` of `n` in base `2 ^ w`. -/
def dig (w n s : ℕ) : ℕ := n / 2 ^ (w * s) % 2 ^ w

lemma dig_eq_sum (w : ℕ) : ∀ (K n : ℕ), n < 2 ^ (w * K) → n = ∑ s ∈ Finset.range K, dig w n s * 2 ^ (w * s) := by
  intro K
  induction K with
  | zero => intro n h; simp at h; simp [h]
  | succ K ih =>
    intro n h
    have h1 : n / 2 ^ (w * K) < 2 ^ w := Nat.div_lt_of_lt_mul (by rw [← pow_add]; convert h using 2 )
    have h2 := ih (n % 2 ^ (w * K)) (Nat.mod_lt _ (by positivity))
    have h3 : ∀ s ∈ Finset.range K, dig w (n % 2 ^ (w * K)) s * 2 ^ (w * s) = dig w n s * 2 ^ (w * s) := fun s hs => by
      have sK : s < K := Finset.mem_range.1 hs
      congr 1
      unfold dig
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i < w
      · have : i + w * s < w * K := by nlinarith
        simp [hi, this]
      · simp [hi]
    rw [Finset.sum_range_succ, ← Finset.sum_congr rfl h3, ← h2]
    unfold dig
    rw [Nat.mod_eq_of_lt h1]
    exact (Nat.mod_add_div' n _).symm

/-- All digits of `a` are `0` or `2 ^ w - 1`; `on a s`: the digit `s` is not `0`. -/
def on (w a s : ℕ) : Bool := a.testBit (w * s)

/-- The digits of `a` are `0` or full. -/
def Flags (w a : ℕ) : Prop := ∀ s i, i < w → a.testBit (w * s + i) = a.testBit (w * s)

lemma dig_and {w a : ℕ} (h : Flags w a) (c s : ℕ) : dig w (a &&& c) s = if on w a s then dig w c s else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold dig on
  by_cases hi : i < w
  · have := h s i hi
    rw [add_comm] at this
    cases e : a.testBit (w * s)
    · simp [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and, this, e]
    · simp [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and, this, e]
  · cases e : a.testBit (w * s) <;> simp [Nat.testBit_mod_two_pow, hi]

lemma and_lt {a c n : ℕ} (h : c < 2 ^ n) : a &&& c < 2 ^ n := lt_of_le_of_lt Nat.and_le_right h

/-- **One remainder for the sum of the digits.** -/
lemma mod_sum {w K : ℕ} (x : ℕ → ℕ) (h : ∑ s ∈ Finset.range K, x s < 2 ^ w - 1) :
    (∑ s ∈ Finset.range K, x s * 2 ^ (w * s)) % (2 ^ w - 1) = ∑ s ∈ Finset.range K, x s := by
  have e : ∑ s ∈ Finset.range K, x s * 2 ^ (w * s) ≡ ∑ s ∈ Finset.range K, x s [MOD 2 ^ w - 1] := by
    have : ∀ s, x s * 2 ^ (w * s) ≡ x s [MOD 2 ^ w - 1] := fun s => by
      have b : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
        have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        exact ((Nat.modEq_iff_dvd' this).2 dvd_rfl).symm
      have := (b.pow s).mul_left (x s)
      rw [one_pow, mul_one, ← pow_mul] at this
      exact this
    induction K with
    | zero => rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      refine Nat.ModEq.add (ih ?_) (this K)
      rw [Finset.sum_range_succ] at h; omega
  exact Eq.trans e (Nat.mod_eq_of_lt h)

/-- Checks `Flags` for a number below `2 ^ (w * K)`. -/
def flagsB (w a : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 => (Nat.beq (dig w a s) 0 || Nat.beq (dig w a s) (2 ^ w - 1)) && flagsB w a s

lemma flags_of {w a K : ℕ} (hw : 0 < w) (h : a < 2 ^ (w * K)) (b : flagsB w a K = true) : Flags w a := by
  have key : ∀ K s, s < K → flagsB w a K = true → dig w a s = 0 ∨ dig w a s = 2 ^ w - 1 := by
    intro K
    induction K with
    | zero => intro s hs; omega
    | succ K ih =>
      intro s hs h
      simp only [flagsB, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq_true_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h' | rfl
      · exact ih s h' h.2
      · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  intro s i hi
  by_cases hs : s < K
  · have t : ∀ i, i < w → a.testBit (w * s + i) = (dig w a s).testBit i := fun i hi => by
      unfold dig; rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hi, add_comm]
    have t0 := t 0 hw
    rw [add_zero] at t0
    rw [t i hi, t0]
    rcases key K s hs b with e | e
    · rw [e]; simp
    · rw [e, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]; simp [hi, hw]
  · have : ∀ j, w * K ≤ j → a.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj))
    have g : w * K ≤ w * s := Nat.mul_le_mul_left _ (not_lt.1 hs)
    rw [this _ (g.trans (Nat.le_add_right _ _)), this _ g]

lemma Flags.and {w a b : ℕ} (ha : Flags w a) (hb : Flags w b) : Flags w (a &&& b) := fun s i hi => by
  rw [Nat.testBit_and, Nat.testBit_and, ha s i hi, hb s i hi]
lemma Flags.or {w a b : ℕ} (ha : Flags w a) (hb : Flags w b) : Flags w (a ||| b) := fun s i hi => by
  rw [Nat.testBit_or, Nat.testBit_or, ha s i hi, hb s i hi]
lemma Flags.xor {w a b : ℕ} (ha : Flags w a) (hb : Flags w b) : Flags w (a ^^^ b) := fun s i hi => by
  rw [Nat.testBit_xor, Nat.testBit_xor, ha s i hi, hb s i hi]
lemma flags_zero (w : ℕ) : Flags w 0 := fun s i _ => by simp

lemma on_and (w a b s : ℕ) : on w (a &&& b) s = (on w a s && on w b s) := Nat.testBit_and ..
lemma on_or (w a b s : ℕ) : on w (a ||| b) s = (on w a s || on w b s) := Nat.testBit_or ..
lemma on_xor (w a b s : ℕ) : on w (a ^^^ b) s = (on w a s ^^ on w b s) := Nat.testBit_xor ..

/-- If `f &&& a = f`, every flag of `f` is one of `a`. -/
lemma on_of_sub {w f a s : ℕ} (h : f &&& a = f) (hf : on w f s = true) : on w a s = true := by
  rw [← h, on_and, Bool.and_eq_true] at hf; exact hf.2

lemma sub_of_on {w f a : ℕ} (hw : 0 < w) (hf : Flags w f) (ha : Flags w a) (h : ∀ s, on w f s = true → on w a s = true) : f &&& a = f := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : i = w * (i / w) + i % w := (Nat.div_add_mod i w).symm
  have hi := Nat.mod_lt i hw
  rw [Nat.testBit_and, e, hf _ _ hi, ha _ _ hi]
  have := h (i / w)
  unfold on at this
  cases h1 : f.testBit (w * (i / w))
  · rfl
  · rw [this h1]; rfl

end FourLoose
