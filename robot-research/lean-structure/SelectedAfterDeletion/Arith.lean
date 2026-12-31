import Mathlib

/-!
# The finite check (068b, section 4)

`ck N k dmin h`: for all numbers `q` of active rays and `b` of touched bases, one of the two tables gives less than two events, if there are at most `N` rays, `k` bases avoid `u`, `u` has at
least `dmin` neighbours and `H(u)` at most `h` members.
-/

namespace SelectedAfterDeletion

/-- `S(n, t) ≤ R`, written without subtraction; `S(n, t) = (2 a + 1) t - n a (a + 1)` with `a = t / n` is the least sum of `n` squares of whole numbers with sum `t`. -/
def sq' (n t R : ℕ) : Bool := Nat.ble ((2 * (t / n) + 1) * t) (R + n * ((t / n) * (t / n + 1)))

/-- The first `e` from the start with `S(n, 2 (e + 1)) > R`. -/
def lim (n R : ℕ) : ℕ → ℕ → ℕ
  | 0, e => e
  | m + 1, e => cond (sq' n (2 * (e + 1)) R) (lim n R m (e + 1)) e

/-- The first `t` such that `t + 1, …, k` bases do not fit on `h` rays. -/
def tOK (h k t₀ : ℕ) : Bool := (List.range (k + 1)).all fun t => Nat.ble t t₀ || (Nat.blt (h * h) (6 * t + h) || Nat.blt (t ^ 3) (4 * (3 * t - h) ^ 2 + t ^ 2))

/-- One row `(q, b)`. -/
def one (N k t₀ l₀ q b : ℕ) : Bool :=
  let f := k - b
  let D := N - 1 - q
  let a := 2 * b / D
  let R := min (q * q + 6 * f - q) (q * q + 6 * f + 2 * b + D * (a * (a + 1)) - (q + 4 * a * b))
  let e := lim q R 400 0
  let p := 2 * q - 3 * f - 2 * b
  !sq' q (2 * (e + 1)) R &&
    (Nat.blt (116520 * f + 115365 * b + 4948 * (e - 3 * f - b) + 111635 * t₀ + 4948 * l₀) (2000000 + 1865 * p) ||
      Nat.blt (135392 * f + 110980 * b + 3148 * (e - 3 * f - b) + 125950 * t₀ + 3148 * l₀) (2000000 + 1573 * p))

/-- The whole check; `t₀`, `l₀`: bases and right angles inside `H(u)`. -/
def ck (N k dmin h t₀ l₀ : ℕ) : Bool :=
  tOK h k t₀ && (!sq' h (2 * (l₀ + 1)) (h * h - h + 6 * t₀) && ((List.range (N - dmin)).all fun q => (List.range (k + 1)).all fun b =>
    Nat.beq q 0 || (Nat.blt q (2 * b) || (Nat.blt (3 * (k - b) + 2 * b) q || one N k t₀ l₀ q b))))

/-- `S` grows: from `2 (e₀ + 1)` on the sum of squares is too large. -/
lemma le_of_sq {n e₀ e R Z : ℕ} (h : sq' n (2 * (e₀ + 1)) R = false) (hZ : Z ≤ R) (ht : ∀ a, (2 * a + 1) * (2 * e) ≤ Z + n * (a * (a + 1))) : e ≤ e₀ := by
  by_contra c
  unfold sq' at h
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le] at h
  have := ht (2 * (e₀ + 1) / n)
  have k := Nat.mul_le_mul_left (2 * (2 * (e₀ + 1) / n) + 1) (show 2 * (e₀ + 1) ≤ 2 * e by omega)
  omega

/-- **What the check proves.**  `Z`, `M`, `m`: sums of squared active degrees, of squared and of plain horizontal degrees; `e`, `l`: right angles between active rays and inside `H(u)`; `s`: private
slots; `X`: twice the contacts outside bases; `t`: bases inside `H(u)`. -/
theorem no_numbers {N k dmin h t₀ l₀ : ℕ} (hc : ck N k dmin h t₀ l₀ = true) {n q d f b Z M m e s X t l h' Y : ℕ} (hn : n ≤ N) (hq : q + d + 1 = n) (hd : dmin ≤ d) (hd0 : 1 ≤ d) (hk : f + b = k) (hq0 : 1 ≤ q)
    (c1 : Z + M + q ≤ q ^ 2 + 6 * f + m + 2 * b) (c2 : Z + q ≤ q ^ 2 + 6 * f) (c3 : 2 * b ≤ m) (c4 : m ≤ q) (tZ : ∀ a, (2 * a + 1) * (2 * e) ≤ Z + q * (a * (a + 1)))
    (tM : ∀ a, (2 * a + 1) * m ≤ M + d * (a * (a + 1))) (p1 : 2 * q ≤ s + 3 * f + 2 * b) (p2 : q ≤ 3 * f + 2 * b) (x1 : X + 6 * f + 2 * b ≤ 2 * e) (hh : h' ≤ h) (h1 : 1 ≤ h)
    (i1 : Y + h' ≤ h' ^ 2 + 6 * t) (i2 : 6 * t + h' ≤ h' ^ 2) (i3 : 4 * (3 * t - h') ^ 2 + t ^ 2 ≤ t ^ 3) (tY : ∀ a, (2 * a + 1) * (2 * l) ≤ Y + h' * (a * (a + 1))) (tk : t ≤ k)
    (A : (2000000 : ℝ) ≤ 116520 * f + 115365 * b - 1865 * s + 4948 * X / 2 + 111635 * t + 4948 * (2 * l : ℕ) / 2)
    (B : (2000000 : ℝ) ≤ 135392 * f + 110980 * b - 1573 * s + 3148 * X / 2 + 125950 * t + 3148 * (2 * l : ℕ) / 2) : False := by
  unfold ck at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hc
  obtain ⟨hT, hL, hR⟩ := hc
  -- inside `H(u)`
  have mono : h' ^ 2 + h ≤ h ^ 2 + h' := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hh
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp
    · nlinarith
  have ht : t ≤ t₀ := by
    unfold tOK at hT
    rw [List.all_eq_true] at hT
    have := hT t (List.mem_range.2 (by omega))
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at this
    rcases this with g | g | g
    · exact g
    · rw [← sq] at g; omega
    · have : (3 * t - h) ^ 2 ≤ (3 * t - h') ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have hl : l ≤ l₀ := le_of_sq hL (Z := h * h - h + 6 * t₀) le_rfl fun a => by
    have := tY a
    have k := Nat.mul_le_mul_right (a * (a + 1)) hh
    have : h ≤ h * h := Nat.le_mul_self h
    rw [← sq] at this ⊢
    omega
  -- the row
  have row := hR q (by omega) b (by omega)
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at row
  have row : one N k t₀ l₀ q b = true := by
    rcases row with h | h | h | h
    exacts [by omega, by omega, by omega, h]
  unfold one at row
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.blt_eq] at row
  obtain ⟨r1, r2⟩ := row
  have fe : k - b = f := by omega
  rw [fe] at r1 r2
  have he := le_of_sq r1 (Z := Z) (by
    refine le_min (by rw [← sq]; omega) ?_
    set a := 2 * b / (N - 1 - q)
    have k1 := tM a
    have k2 := Nat.mul_le_mul_right (a * (a + 1)) (show d ≤ N - 1 - q by omega)
    have k3 := Nat.mul_le_mul_left (2 * a) c3
    have k4 : 2 * a * (2 * b) = 4 * a * b := by ring
    have k5 : (2 * a + 1) * m = 2 * a * m + m := by ring
    rw [← sq]
    omega) tZ
  generalize lim q _ 400 0 = e₀ at r1 r2 he
  have x2 : (X : ℝ) / 2 ≤ ((e₀ - 3 * f - b : ℕ) : ℝ) := by
    have : X ≤ 2 * (e₀ - 3 * f - b) := by omega
    have : (X : ℝ) ≤ 2 * ((e₀ - 3 * f - b : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have s2 : ((2 * q - 3 * f - 2 * b : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : 2 * q - 3 * f - 2 * b ≤ s)
  have t2 : (t : ℝ) ≤ t₀ := by exact_mod_cast ht
  have l2 : (l : ℝ) ≤ l₀ := by exact_mod_cast hl
  push_cast at A B
  rcases r2 with r2 | r2
  · have r2 := (Nat.cast_lt (α := ℝ)).2 r2
    push_cast [-Nat.cast_sub] at r2
    linarith
  · have r2 := (Nat.cast_lt (α := ℝ)).2 r2
    push_cast [-Nat.cast_sub] at r2
    linarith

theorem ck_31_9 : ck 31 9 3 12 6 22 = true := by decide +kernel
theorem ck_31_10 : ck 31 10 3 11 5 19 = true := by decide +kernel
theorem ck_31_11 : ck 31 11 3 9 4 14 = true := by decide +kernel
theorem ck_31_12 : ck 31 12 3 8 3 12 = true := by decide +kernel
theorem ck_31_13 : ck 31 13 3 6 2 7 = true := by decide +kernel
theorem ck_31_14 : ck 31 14 3 4 1 4 = true := by decide +kernel
theorem ck_31_15 : ck 31 15 3 2 0 1 = true := by decide +kernel
theorem ck_30_16 : ck 30 16 3 2 0 1 = true := by decide +kernel
theorem ck_31_16_4 : ck 31 16 4 1 0 0 = true := by decide +kernel
theorem ck_31_16_5 : ck 31 16 5 2 0 1 = true := by decide +kernel

end SelectedAfterDeletion
