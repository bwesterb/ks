import FourSignPaths.Repeat

/-! # Two interiors of one path with equal absolute ratios (math-model 107s, section 1) -/

namespace MissingSignPaths

section
variable {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
include hp hq

/-- If the neighbours of a number are equal, the sequence is symmetric about it and all others are greater than one. -/
theorem U_mid {e : ℕ} (e1 : 1 ≤ e) (h : U p q (e + 1) = U p q (e - 1)) : ∀ n, n ≠ e → 1 < U p q n := by
  obtain ⟨c, c2, lin⟩ := U_lin hp hq
  have pos := fun n => (U_pos hp hq n).1
  have all : ∀ d, d + 1 ≤ e → U p q (e + d) = U p q (e - d) ∧ U p q (e + (d + 1)) = U p q (e - (d + 1)) := fun d => by
    induction d with
    | zero => intro _; exact ⟨rfl, h⟩
    | succ d ih =>
      intro hd
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h1 := lin (e + d); have h2 := lin (e - (d + 2))
      rw [show e - (d + 2) + 2 = e - d by omega, show e - (d + 2) + 1 = e - (d + 1) by omega] at h2
      refine ⟨i2, ?_⟩
      rw [show e + d + 2 = e + (d + 1 + 1) from rfl, show e + d + 1 = e + (d + 1) from rfl] at h1
      rw [show e - (d + 1 + 1) = e - (d + 2) from rfl]
      rw [i1, i2] at h1; linarith
  have r := U_rec hp hq (e - 1)
  rw [show e - 1 + 2 = e + 1 by omega, show e - 1 + 1 = e by omega, ← h] at r
  have q1 := pos (e + 1); have q0 := pos e
  have one : 1 < U p q (e + 1) := by nlinarith
  have inc : U p q e < U p q (e + 1) := by nlinarith
  have up : ∀ j, U p q (e + j) < U p q (e + j + 1) := fun j => by
    induction j with
    | zero => exact inc
    | succ j ih =>
      have := lin (e + j); have := pos (e + j + 1)
      rw [show e + (j + 1) = e + j + 1 from rfl, show e + j + 1 + 1 = e + j + 2 from rfl]; nlinarith
  have up1 : ∀ j, 1 < U p q (e + (j + 1)) := fun j => by
    induction j with
    | zero => exact one
    | succ j ih => exact ih.trans (up (j + 1))
  intro n hn
  rcases Nat.lt_or_gt_of_ne hn with l | l
  · have := (all (e - n - 1) (by omega)).2
    rw [show e - n - 1 + 1 = e - n by omega, show e - (e - n) = n by omega] at this
    have h := up1 (e - n - 1)
    rw [show e - n - 1 + 1 = e - n by omega] at h
    linarith
  · have h := up1 (n - e - 1)
    rwa [show e + (n - e - 1 + 1) = n by omega] at h

/-- Equal ratios of neighbours in opposite directions: the sequence is symmetric about the middle. -/
theorem U_opp {i j : ℕ} (ij : i < j) (o : (i + j) % 2 = 1) (h : U p q i * U p q j = U p q (i + 1) * U p q (j + 1)) : ∀ n, 2 * n ≠ i + j + 1 → 1 < U p q n := by
  obtain ⟨c, c2, lin⟩ := U_lin hp hq
  obtain ⟨e, he⟩ : ∃ e, 2 * e = i + j + 1 := ⟨(i + j + 1) / 2, by omega⟩
  have pos := fun n => (U_pos hp hq n).1
  have cas : ∀ d, d + 1 ≤ e → U p q (e + (d + 1)) * U p q (e - d) - U p q (e + d) * U p q (e - (d + 1)) = U p q (e + 1) * U p q e - U p q e * U p q (e - 1) := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have i1 := ih (by omega)
      have h1 := lin (e + d); have h2 := lin (e - (d + 2))
      rw [show e - (d + 2) + 2 = e - d by omega, show e - (d + 2) + 1 = e - (d + 1) by omega] at h2
      rw [show e + d + 2 = e + (d + 1 + 1) from rfl, show e + d + 1 = e + (d + 1) from rfl] at h1
      rw [← i1, show e - (d + 1 + 1) = e - (d + 2) from rfl]
      linear_combination (U p q (e - (d + 1))) * h1 - (U p q (e + (d + 1))) * h2
  have k := cas (e - i - 1) (by omega)
  rw [show e + (e - i - 1 + 1) = j + 1 by omega, show e - (e - i - 1) = i + 1 by omega, show e + (e - i - 1) = j by omega, show e - (e - i - 1 + 1) = i by omega] at k
  have z : U p q e * (U p q (e + 1) - U p q (e - 1)) = 0 := by linear_combination -h - k
  have s : U p q (e + 1) = U p q (e - 1) := by rcases mul_eq_zero.1 z with z | z; exacts [absurd z (pos e).ne', by linarith]
  exact fun n hn => U_mid hp hq (by omega) s n (by omega)

theorem U_strict {i j : ℕ} (ij : i < j) : U p q (i + 1) * U p q j < U p q i * U p q (j + 1) := by
  have h0 := (U_dif hp hq i (j - i - 1)).1; have h1 := (U_dif hp hq i (j - i - 1)).2
  rw [show i + (j - i - 1 + 1) = j by omega] at h1
  linarith

end

section
variable {X Y : ℕ → ℝ} {L : ℕ} (A : Alt X Y L)
include A

/-- **Equal absolute ratios at different places**: a slot with a number of size at most one is in the middle, and the two places have the same coordinate there. -/
theorem Alt.mid {i j n : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hn : n ≤ L) (ij : i < j) (h : |X i| * |Y j| = |X j| * |Y i|) : (|X n| ≤ 1 → 0 < X i * X j) ∧ (|Y n| ≤ 1 → 0 < Y i * Y j) := by
  have pi := A.abs i hi; have pj := A.abs j hj; have pn := A.abs n hn
  have P := A.pos
  have st := U_strict P.1 P.2 ij
  have opp := U_opp P.1 P.2 ij
  have sx := And.intro (Alt.sgnX A i hi) (Alt.sgnX A j hj); have sy := And.intro (Alt.sgnY A i hi) (Alt.sgnY A j hj)
  have pp : ∀ x y z : ℝ, 0 < x * y → 0 < x * z → 0 < y * z := fun x y z h1 h2 => by
    have h3 := mul_pos h1 h2
    have : x * y * (x * z) = x ^ 2 * (y * z) := by ring
    rw [this] at h3; by_contra k; exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 k)))
  have nn : ∀ x y z : ℝ, x * y < 0 → x * z < 0 → 0 < y * z := fun x y z h1 h2 => by
    have h3 := mul_pos_of_neg_of_neg h1 h2
    have : x * y * (x * z) = x ^ 2 * (y * z) := by ring
    rw [this] at h3; by_contra k; exact absurd h3 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 k)))
  rw [pi.1, pi.2, pj.1, pj.2] at h
  have sq : ∀ {s t : ℕ}, s % 4 = t % 4 → s % 2 = 0 → (s % 4 = 0 ∧ t % 4 = 0) ∨ (s % 4 = 2 ∧ t % 4 = 2) := by intro s t _ _; omega
  have sq' : ∀ {s t : ℕ}, s % 4 = t % 4 → s % 2 = 1 → (s % 4 = 1 ∧ t % 4 = 1) ∨ (s % 4 = 3 ∧ t % 4 = 3) := by intro s t _ _; omega
  have mx : xs i % 2 = 0 := by unfold xs; split_ifs <;> omega
  have my : ys i % 2 = 1 := by unfold ys; split_ifs <;> omega
  by_cases o : (i + j) % 2 = 1
  · have op : U |X 0| |Y 0| i * U |X 0| |Y 0| j = U |X 0| |Y 0| (i + 1) * U |X 0| |Y 0| (j + 1) := by
      rcases Nat.mod_two_eq_zero_or_one i with a | a
      · have b : j % 2 = 1 := by omega
        simp only [xs, ys, a, b, if_true, one_ne_zero, if_false] at h; linarith
      · have b : j % 2 = 0 := by omega
        simp only [xs, ys, a, b, if_true, one_ne_zero, if_false] at h; linarith
    have mid := opp o op
    constructor
    · intro le
      rw [pn.1] at le
      have e : 2 * xs n = i + j + 1 := by by_contra k; exact absurd le (not_le.2 (mid _ k))
      have en : xs n % 2 = 0 := by unfold xs; split_ifs <;> omega
      have : xs i % 4 = xs j % 4 := by
        generalize xs n = w at e en
        unfold xs; split_ifs <;> omega
      rcases sq this mx with ⟨a, b⟩ | ⟨a, b⟩
      · exact pp _ _ _ (sx.1.1 a) (sx.2.1 b)
      · exact nn _ _ _ (sx.1.2 a) (sx.2.2 b)
    · intro le
      rw [pn.2] at le
      have e : 2 * ys n = i + j + 1 := by by_contra k; exact absurd le (not_le.2 (mid _ k))
      have en : ys n % 2 = 1 := by unfold ys; split_ifs <;> omega
      have : ys i % 4 = ys j % 4 := by
        generalize ys n = w at e en
        unfold ys; split_ifs <;> omega
      rcases sq' this my with ⟨a, b⟩ | ⟨a, b⟩
      · exact pp _ _ _ (sy.1.1 a) (sy.2.1 b)
      · exact nn _ _ _ (sy.1.2 a) (sy.2.2 b)
  · exfalso
    rcases Nat.mod_two_eq_zero_or_one i with a | a
    · have b : j % 2 = 0 := by omega
      simp only [xs, ys, a, b, if_true] at h; linarith
    · have b : j % 2 = 1 := by omega
      simp only [xs, ys, a, b, one_ne_zero, if_false] at h; linarith

end

end MissingSignPaths
