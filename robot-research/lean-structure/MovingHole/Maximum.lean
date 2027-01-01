import MovingHole.Savings

namespace MovingHole

/-! ### The maximum over the integer counts -/

/-- The sum of the three bounds, in units of `10⁻¹²`; `s = 2m - 4n`. -/
def tot (n s h p d₀ X : ℤ) (u u' : ℤ) : ℤ :=
  2 * (2 * n * 48044674420 + s * 6801083177) - 100000 * (14730 * (n - (h + p)) + 18170 * p + 6390 * h + 60000 * d₀ + 1070 * max 0 (4 * p + 6 * h + X - u) + 5340 * max 0 (6 * h + X - u'))
    - 2 * 54845757597 * h - 6801083177 * X - 16150000000 * d₀ + (6 * h + X) * 25093855000

theorem tot_step (n s h p d₀ X u u' : ℤ) {t : ℤ} (ht : 0 ≤ t) : tot n s h p (d₀ + t) (X + t) u u' ≤ tot n s h p d₀ X u u' := by
  have a : max 0 (4 * p + 6 * h + X - u) ≤ max 0 (4 * p + 6 * h + (X + t) - u) := max_le_max le_rfl (by linarith)
  have b : max 0 (6 * h + X - u') ≤ max 0 (6 * h + (X + t) - u') := max_le_max le_rfl (by linarith)
  unfold tot; linarith

/-- One more right angle at the cost of `d₀`, or with more `X`, increases the sum. -/
theorem tot_up (n s h p d₀ X u u' : ℤ) {t : ℤ} (ht : 0 ≤ t) : tot n s h p (d₀ + t) X u u' ≤ tot n (s + t) h p d₀ X u u' ∧ tot n s h p d₀ X u u' ≤ tot n (s + t) h p d₀ (X + t) u u' := by
  have a : max 0 (4 * p + 6 * h + (X + t) - u) ≤ max 0 (4 * p + 6 * h + X - u) + t := by
    rcases le_total 0 (4 * p + 6 * h + (X + t) - u) with k | k
    · rw [max_eq_right k]; linarith [le_max_right 0 (4 * p + 6 * h + X - u)]
    · rw [max_eq_left k]; linarith [le_max_left 0 (4 * p + 6 * h + X - u)]
  have b : max 0 (6 * h + (X + t) - u') ≤ max 0 (6 * h + X - u') + t := by
    rcases le_total 0 (6 * h + (X + t) - u') with k | k
    · rw [max_eq_right k]; linarith [le_max_right 0 (6 * h + X - u')]
    · rw [max_eq_left k]; linarith [le_max_left 0 (6 * h + X - u')]
  unfold tot; constructor <;> linarith

/-- The value at the largest number of right angles, `s = S`, with `d₀ = 0` or `X = 0`. -/
def top (n S h p : ℕ) : ℤ := tot n S h p (max 0 (-((S : ℤ) - p - 2 * h))) (max 0 ((S : ℤ) - p - 2 * h)) (Uc (h + p) (h + p)) (Uc h (h + p))

theorem top29 : ∀ h < 30, ∀ p < 30, 29 < h + p ∨ top 29 14 h p < 6000000000000 := by decide +kernel
theorem top30 : ∀ h < 31, ∀ p < 31, 30 < h + p ∨ top 30 8 h p < 6000000000000 := by decide +kernel

theorem tot_top {n S h p : ℕ} {s d₀ X : ℤ} (d0 : 0 ≤ d₀) (X0 : 0 ≤ X) (hs : s ≤ S) (e : (p : ℤ) + 2 * h + X - d₀ = s) :
    tot n s h p d₀ X (Uc (h + p) (h + p)) (Uc h (h + p)) ≤ top n S h p := by
  unfold top
  generalize (Uc (h + p) (h + p) : ℤ) = u
  generalize (Uc h (h + p) : ℤ) = u'
  obtain ⟨t, t0, et⟩ : ∃ t : ℤ, 0 ≤ t ∧ (S : ℤ) = s + t := ⟨S - s, by linarith, by ring⟩
  rw [et, show s + t - p - 2 * h = X - d₀ + t by linarith]
  rcases le_total d₀ X with k | k
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    have a := tot_step n s h p 0 (X - d₀) u u' d0
    rw [zero_add, sub_add_cancel] at a
    exact a.trans (tot_up n s h p 0 (X - d₀) u u' t0).2
  · have a := tot_step n s h p (d₀ - X) 0 u u' X0
    rw [zero_add, sub_add_cancel] at a
    refine a.trans ?_
    rcases le_total t (d₀ - X) with q | q
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      have b := (tot_up n s h p (d₀ - X - t) 0 u u' t0).1
      rw [sub_add_cancel] at b
      rwa [show -(X - d₀ + t) = d₀ - X - t by ring]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      have b := (tot_up n s h p 0 0 u u' (t := d₀ - X) (by linarith)).1
      have c := (tot_up n (s + (d₀ - X)) h p 0 0 u u' (t := t - (d₀ - X)) (by linarith)).2
      rw [zero_add] at b c
      rw [show s + (d₀ - X) + (t - (d₀ - X)) = s + t by ring, show t - (d₀ - X) = X - d₀ + t by ring] at c
      exact b.trans c

theorem tot_lt {n m h p : ℕ} {d₀ X : ℤ} (hn : n = 29 ∧ m ≤ 65 ∨ n = 30 ∧ m ≤ 64) (hp : h + p ≤ n) (d0 : 0 ≤ d₀) (X0 : 0 ≤ X) (e : (p : ℤ) + 2 * h + X - d₀ = 2 * m - 4 * n) :
    tot n (2 * m - 4 * n) h p d₀ X (Uc (h + p) (h + p)) (Uc h (h + p)) < 6000000000000 := by
  rcases hn with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · exact (tot_top (S := 14) d0 X0 (by push_cast; omega) e).trans_lt ((top29 h (by omega) p (by omega)).resolve_left (by omega))
  · exact (tot_top (S := 8) d0 X0 (by push_cast; omega) e).trans_lt ((top30 h (by omega) p (by omega)).resolve_left (by omega))

end MovingHole
