import TwoMoreLines.HighRuns
import AngleTables.Private
import ManyMates.Main

/-!
# The table for the private rays of 040d

`ManyMates` left `PrivateRest` open: the rows of 042c for private rays, with the new term `2625 cos² 2β` for every extra neighbour that is a
centre with `k = 4`.  Without such a neighbour the row is that of 042c (`AngleTables.private_rows`).  With one, the ray has two extra
neighbours, one of them private; that row is proved here, in 13 windows for the angle `β` of the centre.  So 040d has no hypothesis left:
`extraPairs`.
-/

open Classical TriangleRules

namespace TwoMoreLines

open AngleTables WeightedWinners
open TurnsHarmonic (F2 jc)
open MarkedComparisons (Nbr cnum lratio lres lmult lmove capP)

theorem F2_turn {ε q : ℤ} (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    F2 ((ε * (θ / hh 768) + 384 * q) * hh 768) = F2 θ := by
  have h0 := (hh_pos (n := 768) (by norm_num)).ne'
  have h1 : 2 * ((ε * (θ / hh 768) + 384 * q) * hh 768) = ε * (2 * θ) + q * Real.pi := by
    field_simp
    unfold hh; push_cast; ring
  unfold F2
  rw [h1, Real.cos_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm q, zpow_mul]
  norm_num
  rcases hε with rfl | rfl <;> simp

/-- In a window, the new term is at most `red`. -/
theorem Win.F2_le {o : Lab} {lo hi red : ℕ} {t : Task} (w : Win o lo hi red t) {y : ℝ} (h0 : (lo : ℝ) ≤ y) (h1 : y ≤ hi) :
    2625 * F2 (y * hh 768) ≤ red := by
  have h2 := u_J y
  have h4 : ∀ k : ℤ, lo ≤ k → k ≤ hi + 1 → 4 * (tab 384 tJ k : ℝ) ≤ 15 * red := fun k k0 k1 => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have := w.J (n - lo) (List.mem_range.2 (by omega))
    rw [show lo + (n - lo) = n by omega] at this
    exact_mod_cast this
  have f0 : (lo : ℤ) ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast h0)
  have f1 : ⌊y⌋ ≤ hi := by have := (Int.floor_le y).trans h1; exact_mod_cast this
  have a0 := h4 ⌊y⌋ f0 (by omega)
  have a1 := h4 (⌊y⌋ + 1) (by omega) (by omega)
  have t0 := Int.fract_nonneg y
  have t1 := (Int.fract_lt_one y).le
  have h3 : 4 * lin (fun k => (tab 384 tJ k : ℝ)) y ≤ 15 * red := by
    unfold lin
    nlinarith [mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 t1), mul_le_mul_of_nonneg_left a1 t0]
  have h5 : 0 ≤ F2 (y * hh 768) := by unfold F2; positivity
  unfold jc at h2
  nlinarith [sq_nonneg (F2 (y * hh 768))]

/-- A window that contains the position of the centre. -/
theorem exists_win (o : Lab) (ho : o = .n ∨ o = .r) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 192) :
    ∃ lo hi red t, Win o lo hi red t ∧ (lo : ℝ) ≤ y ∧ y ≤ hi := by
  rcases ho with rfl | rfl
  · rcases le_total y 96 with h | h
    · exact ⟨_, _, _, _, hn0_win, by simpa using h0, by exact_mod_cast h⟩
    rcases le_total y 120 with h' | h'
    · exact ⟨_, _, _, _, hn1_win, by exact_mod_cast h, by exact_mod_cast h'⟩
    rcases le_total y 128 with h | h
    · exact ⟨_, _, _, _, hn2_win, by exact_mod_cast h', by exact_mod_cast h⟩
    rcases le_total y 134 with h' | h'
    · exact ⟨_, _, _, _, hn3_win, by exact_mod_cast h, by exact_mod_cast h'⟩
    rcases le_total y 137 with h | h
    · exact ⟨_, _, _, _, hn4_win, by exact_mod_cast h', by exact_mod_cast h⟩
    rcases le_total y 153 with h' | h'
    · exact ⟨_, _, _, _, hn5_win, by exact_mod_cast h, by exact_mod_cast h'⟩
    rcases le_total y 159 with h | h
    · exact ⟨_, _, _, _, hn6_win, by exact_mod_cast h', by exact_mod_cast h⟩
    rcases le_total y 162 with h' | h'
    · exact ⟨_, _, _, _, hn7_win, by exact_mod_cast h, by exact_mod_cast h'⟩
    rcases le_total y 186 with h | h
    · exact ⟨_, _, _, _, hn8_win, by exact_mod_cast h', by exact_mod_cast h⟩
    · exact ⟨_, _, _, _, hn9_win, by exact_mod_cast h, by exact_mod_cast h1⟩
  · rcases le_total y 96 with h | h
    · exact ⟨_, _, _, _, hr0_win, by simpa using h0, by exact_mod_cast h⟩
    rcases le_total y 160 with h' | h'
    · exact ⟨_, _, _, _, hr1_win, by exact_mod_cast h, by exact_mod_cast h'⟩
    · exact ⟨_, _, _, _, hr2_win, by exact_mod_cast h', by exact_mod_cast h1⟩

/-- **The row with a centre of `k = 4`** and a private ray. -/
theorem high_row (k : Fin 2 → Nbr) {i j : Fin 2} (hij : i ≠ j) (hi : k i = .high) (hj : k j = .priv) : ManyMates.PrivateBound k 289060 := by
  intro a b c hF θ
  refine ⟨fun _ => false, by simp, fun R hR => ?_⟩
  have Ri : R i = false := by
    by_contra hn
    have := (hR i (by simpa using hn)).1
    rw [hi] at this; cases this
  have li : labOf (k i) false (R i) = .a := by rw [hi]; rfl
  obtain ⟨o, ho, lj⟩ : ∃ o : Lab, (o = .n ∨ o = .r) ∧ labOf (k j) false (R j) = o := by
    rw [hj]; cases R j
    exacts [⟨.n, Or.inl rfl, rfl⟩, ⟨.r, Or.inr rfl, rfl⟩]
  have cov : ∀ l, l = i ∨ l = j := fun l => by omega
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (θ i / hh 768)
  obtain ⟨lo, hi', red, t, w, y0, y1⟩ := exists_win o ho q0 q1
  have hp : (List.ofFn fun l => labOf (k l) false (R l)).Perm t.sl := by
    rw [w.sl]
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [List.ofFn_succ, li, lj]
    · simpa [List.ofFn_succ, li, lj] using List.Perm.swap _ _ _
  obtain ⟨M, hM, hb⟩ := priv_row (m := 2) le_rfl w.row (S := fun _ => false) (R := R) hp hF θ hε q fun l => by
    rcases cov l with rfl | rfl
    · obtain ⟨u, hu⟩ := w.wa
      exact ⟨0, by rw [li, hu]; push_cast; linarith, by rw [li, hu]; push_cast; linarith⟩
    · obtain ⟨z, z1, z2⟩ := norm_theta (ε * (θ l / hh 768) + 384 * q)
      exact ⟨z, by rw [lj, w.wo]; push_cast; linarith, by rw [lj, w.wo]; push_cast; linarith⟩
  refine ⟨M, hM, ?_⟩
  have h1 := w.F2_le y0 y1
  rw [F2_turn hε] at h1
  have h2 : ∑ l, (if k l = .high then 2625 * F2 (θ l) else 0) = 2625 * F2 (θ i) := by
    rw [Finset.sum_eq_single i, ite_eq_left hi]
    · intro l _ hl
      rcases cov l with rfl | rfl
      · exact absurd rfl hl
      · rw [hj, ite_eq_right (by simp)]
    · simp
  rw [h2]
  push_cast at hb
  linarith

/-- **The rows that `ManyMates` left open.** -/
theorem privateRest : ManyMates.PrivateRest := by
  intro m k hm h hh'
  by_cases hk : ∃ i, k i = .high
  · obtain ⟨i, hi⟩ := hk
    have h3 := hh' i hi
    have h1 : 1 ≤ cnum k := Finset.card_pos.2 ⟨i, by simp [hi]⟩
    obtain rfl : m = 2 := by omega
    have hc : cnum k = 1 := by omega
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by omega⟩
    have hj : k j = .priv := by
      by_contra hn
      have : ({i, j} : Finset (Fin 2)) ⊆ Finset.univ.filter fun i => k i ≠ .priv := by
        intro l hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> simp [hi, hn]
      have := Finset.card_le_card this
      rw [Finset.card_pair hij] at this
      unfold cnum at hc
      omega
    rw [show capP 2 (cnum k) = 289060 from rfl]
    exact high_row k hij hi hj
  · push Not at hk
    intro a b c hF θ
    obtain ⟨S, h1, h2⟩ := private_rows m k hm h (fun i hi => absurd hi (hk i)) a b c hF θ
    refine ⟨S, h1, fun R hR => ?_⟩
    obtain ⟨M, h3, h4⟩ := h2 R hR
    refine ⟨M, h3, ?_⟩
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i => if k i = .high then 2625 * F2 (θ i) else 0) fun i _ => ite_eq_right (hk i), add_zero]
    exact h4

/-- **The theorem of 040d, without a hypothesis**: at least 31, 34, 33, 34 right angles in no base for the four types with a centre that has
two centre mates on 29 rays, 32 and 34 on 30 rays. -/
theorem extraPairs : ManyMates.ExtraPairs := ManyMates.extraPairs_rest privateRest

end TwoMoreLines
