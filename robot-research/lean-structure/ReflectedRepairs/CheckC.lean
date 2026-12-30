import ReflectedRepairs.Data2
import ReflectedRepairs.Pack

/-! # The kernel's check of all positions on the grid, for the two centre bounds -/

namespace ReflectedRepairs

/-! ### The checker -/

/-- Evaluates `n` before the rest. -/
def frc (n : ℕ) (k : ℕ → Bool) : Bool := match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma frc_eq (n : ℕ) (k : ℕ → Bool) : frc n k = k n := by cases n <;> rfl

/-- All rotations `e < m` of the packed table `TP` against the packed list `w`: at most `R`. -/
def rot (w F R : ℕ) : ℕ → Bool
  | 0 => true
  | e + 1 => Nat.ble (F + ps MP ((TP >>> (40 * e)) % 2 ^ 9600) w) R && rot w F R e

/-- The base at the distance `d`; `X` the table of the blocker that moves with it. -/
def rowC (X : List ℕ) (R d : ℕ) : Bool :=
  (fun fx wn => frc (pk (List.zipWith max fx wn)) fun w => frc (List.zipWith gg fx wn).sum fun F => rot w F R 240)
    (List.zipWith max (TL.take 240) ((X.drop d).take 240)) (List.zipWith min (LL.take 240) ((LL.drop d).take 240))

/-- The distances `a, …, a + m - 1`. -/
def rowsC (X : List ℕ) (R a : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => rowC X R (a + d) && rowsC X R a d

lemma rowsC_sound {X : List ℕ} {R a : ℕ} : ∀ {m : ℕ}, rowsC X R a m = true → ∀ d, a ≤ d → d < a + m → rowC X R d = true
  | 0, _, d, h1, h2 => by omega
  | m + 1, h, d, h1, h2 => by
      simp only [rowsC, Bool.and_eq_true] at h
      rcases Nat.lt_or_ge d (a + m) with h' | h'
      · exact rowsC_sound h.2 d h1 h'
      · obtain rfl : d = a + m := by omega
        exact h.1

lemma rot_sound {w F R : ℕ} : ∀ {m : ℕ}, rot w F R m = true → ∀ e < m, F + ps MP ((TP >>> (40 * e)) % 2 ^ 9600) w ≤ R
  | 0, _, d, hd => by omega
  | m + 1, h, d, hd => by
      simp only [rot, Bool.and_eq_true, Nat.ble_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h' | rfl
      exacts [rot_sound h.2 d h', h.1]

/-- Zeros: no blocker moves with the second base. -/
def ZL : List ℕ := List.replicate 480 0

theorem ten0 : rowsC ZL (240 * 382500) 0 40 = true := by decide +kernel
theorem ten1 : rowsC ZL (240 * 382500) 40 40 = true := by decide +kernel
theorem ten2 : rowsC ZL (240 * 382500) 80 40 = true := by decide +kernel
theorem ten3 : rowsC ZL (240 * 382500) 120 40 = true := by decide +kernel
theorem ten4 : rowsC ZL (240 * 382500) 160 40 = true := by decide +kernel
theorem ten5 : rowsC ZL (240 * 382500) 200 40 = true := by decide +kernel

theorem ten_checked : ∀ d < 240, rowC ZL (240 * 382500) d = true := by
  intro d hd
  have : d / 40 < 6 := by omega
  interval_cases h : d / 40
  · exact rowsC_sound ten0 d (by omega) (by omega)
  · exact rowsC_sound ten1 d (by omega) (by omega)
  · exact rowsC_sound ten2 d (by omega) (by omega)
  · exact rowsC_sound ten3 d (by omega) (by omega)
  · exact rowsC_sound ten4 d (by omega) (by omega)
  · exact rowsC_sound ten5 d (by omega) (by omega)

theorem eleven0 : rowsC TL (240 * 535000) 0 40 = true := by decide +kernel
theorem eleven1 : rowsC TL (240 * 535000) 40 40 = true := by decide +kernel
theorem eleven2 : rowsC TL (240 * 535000) 80 40 = true := by decide +kernel
theorem eleven3 : rowsC TL (240 * 535000) 120 40 = true := by decide +kernel
theorem eleven4 : rowsC TL (240 * 535000) 160 40 = true := by decide +kernel
theorem eleven5 : rowsC TL (240 * 535000) 200 40 = true := by decide +kernel

theorem eleven_checked : ∀ d < 240, rowC TL (240 * 535000) d = true := by
  intro d hd
  have : d / 40 < 6 := by omega
  interval_cases h : d / 40
  · exact rowsC_sound eleven0 d (by omega) (by omega)
  · exact rowsC_sound eleven1 d (by omega) (by omega)
  · exact rowsC_sound eleven2 d (by omega) (by omega)
  · exact rowsC_sound eleven3 d (by omega) (by omega)
  · exact rowsC_sound eleven4 d (by omega) (by omega)
  · exact rowsC_sound eleven5 d (by omega) (by omega)

end ReflectedRepairs
