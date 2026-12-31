import HigherCounts.HighRuns

/-!
# The two rows of 066e, section 2: `HighRows` is a theorem
-/

open Classical TriangleRules

namespace HigherCounts

open AngleTables WeightedWinners
open TurnsHarmonic (F2 jc Pairing)
open MarkedComparisons (Nbr lratio lres lmult pen rew)

/-- The kind of the second neighbour, as a label. -/
def second : Nbr → Lab
  | .low => .b
  | _ => .q

theorem high_pair (k : Fin 2 → Nbr) {i j : Fin 2} (hij : i ≠ j) (hi : k i = .high) (hj : k j ≠ .priv) (hc : Cov (second (k j)) 0 192 0 768) : PrivatePrice k 289060 := by
  intro a b c hF θ
  have cov : ∀ l, l = i ∨ l = j := fun l => by omega
  let lab : Fin 2 → Lab := fun l => if l = i then .a else second (k j)
  have li : lab i = .a := by simp [lab]
  have lj : lab j = second (k j) := by simp [lab, hij.symm]
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (θ i / hh 768)
  obtain ⟨z, z1, z2⟩ := norm_theta (ε * (θ j / hh 768) + 384 * q)
  obtain ⟨C, lo, hi', red, lo', hi'', red', t, w, hC, y0, y1, y2, y3⟩ := hc _ _ (by simpa using q0) (by exact_mod_cast q1) (by simpa using z1) (by exact_mod_cast z2.le)
  have two : ∀ f : Fin 2 → ℝ, ∑ l, f l = f i + f j := fun f => by
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Fin.sum_univ_two f
    · rw [Fin.sum_univ_two, add_comm]
  have hp : (List.ofFn lab).Perm t.sl := by
    rw [w.sl]
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [List.ofFn_succ, li, lj]
    · simpa [List.ofFn_succ, li, lj] using List.Perm.swap _ _ _
  have hcap : (t.cap : ℝ) = 768 * ((C : ℝ) - 3100 - ((second (k j)).mv : ℝ)) + 2772000 * ∑ l, ((lab l).mu : ℝ) := by
    have : (t.cap : ℝ) = ((t.cap : ℤ) : ℝ) := by norm_cast
    rw [this, w.row.cap, w.sl, two, li, lj]
    simp [Lab.mv]; ring
  obtain ⟨M, hM, hb⟩ := private_task w.row.good w.row.cen w.row.z w.row.ok hp hcap hF θ hε q fun l => by
    rcases cov l with rfl | rfl
    · obtain ⟨u, hu⟩ := w.wa
      exact ⟨0, by rw [li, hu]; push_cast; linarith, by rw [li, hu]; push_cast; linarith⟩
    · obtain ⟨u, hu⟩ := w.wo
      exact ⟨z, by rw [lj, hu]; push_cast; linarith, by rw [lj, hu]; push_cast; linarith⟩
  refine ⟨M, hM, ?_⟩
  -- the labels have the data of the kinds
  have ks : k j = .low ∨ k j = .high := by cases h : k j <;> simp_all
  have r1 : ∀ l, (lab l).ratio = lratio (k l) false false ∧ ((lab l).res : ℝ) = 0 ∧ ((lab l).mu : ℝ) = lmult (k l) := fun l => by
    rcases cov l with rfl | rfl
    · rw [li, hi]; simp [Lab.ratio, Lab.res, Lab.mu, lratio, lmult]
    · rw [lj]; rcases ks with h | h <;> rw [h] <;> simp [second, Lab.ratio, Lab.res, Lab.mu, lratio, lmult]
  simp only [fun l => (r1 l).1, fun l => (r1 l).2.1, fun l => (r1 l).2.2, sub_zero] at hb
  have e1 : ∀ l, max 0 (18000 * pen (θ l)) = 18000 * pen (θ l) := fun l => max_eq_right (mul_nonneg (by norm_num) (le_max_left _ _))
  have e2 : ∀ p : Fin 2 × Fin 2, max 0 (18000 * rew (θ p.1) (θ p.2)) = 18000 * rew (θ p.1) (θ p.2) := fun p =>
    max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))
  simp only [e1, e2, ← Finset.mul_sum] at hb
  have f1 := F2_window w.J y0 y1
  rw [TwoMoreLines.F2_turn hε] at f1
  rw [two fun l => mv (k l), two fun l => if k l = .high then 2625 * F2 (θ l) else 0, hi]
  rcases ks with h | h
  · rw [h] at hb hC ⊢
    have hC' : (C : ℝ) + red = 289060 := by
      have : C + red = 289060 := by simpa [second, goal] using hC
      exact_mod_cast this
    simp only [second, Lab.mv, mv, ite_true, reduceCtorEq, ite_false] at hb ⊢
    push_cast at hb
    linarith
  · have f2 : 2625 * F2 (θ j) ≤ red' := by
      have J' := w.J'.resolve_left (by rw [h]; decide)
      have := F2_window J' y2 y3
      rwa [show ε * (θ j / hh 768) + 384 * q + 768 * (z : ℝ) = ε * (θ j / hh 768) + 384 * ((q + 2 * z : ℤ) : ℝ) by push_cast; ring, TwoMoreLines.F2_turn hε] at this
    rw [h] at hb hC ⊢
    have hC' : (C : ℝ) + red + red' = 285960 := by
      have : C + red + red' = 285960 := by simpa [second, goal] using hC
      exact_mod_cast this
    simp only [second, Lab.mv, mv, ite_true] at hb ⊢
    push_cast at hb
    linarith

/-- **066e, section 2**, the labels aa and ab with `m = 2`. -/
theorem highRows : HighRows := by
  intro k ⟨i, hi⟩ hn
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by omega⟩
  refine high_pair k hij hi (hn j) ?_
  rcases h : k j with _ | _ | _
  · exact absurd h (hn j)
  all_goals first | exact cab | exact caa

end HigherCounts
