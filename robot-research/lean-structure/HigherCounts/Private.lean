import HigherCounts.Prices
import TwoMoreLines.High
import TangentTurns.Table

/-!
# The prices of the private rays

`price_one`: 152100 + 3100.  `price_two`: 289060, except for two shared neighbours of which one is `high`; these two rows are `HighRows`
(066e, section 2), proved in `High.lean`.  `price_three`: 366900 = 339700 + 2 · 13600, by the replacement of 066h, section 2.
-/

open Classical TriangleRules

namespace HigherCounts

open AngleTables WeightedWinners
open TurnsHarmonic (F2 jc Pairing)
open MarkedComparisons (Nbr cnum lratio lres lmult lmove capP pen rew)
open TwoMoreLines (F2_turn exists_win)

theorem lres_none (k : Nbr) : lres k false false = 0 := by cases k <;> rfl

/-- From a bound with marks, if there are none. -/
theorem of_bound {m : ℕ} {k : Fin m → Nbr} {cap cap' : ℝ} (a b c : E) (θ : Fin m → ℝ) {M : Finset (Fin m × Fin m)}
    (h : 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)
        + ∑ i, max 0 (18000 * pen (θ i) - lres (k i) false false)
        + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i))
        - ∑ p ∈ M, max 0 (18000 * rew (θ p.1) (θ p.2) - lres (k p.1) false false - lres (k p.2) false false) ≤ cap)
    (h' : cap + ∑ i, mv (k i) + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ cap') :
    10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, lmult (k i) * jc (F2 (θ i)) - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2)
      + ∑ i, mv (k i) + ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0) ≤ cap' := by
  simp only [lres_none, sub_zero] at h
  have e1 : ∀ i, max 0 (18000 * pen (θ i)) = 18000 * pen (θ i) := fun i => max_eq_right (mul_nonneg (by norm_num) (le_max_left _ _))
  have e2 : ∀ p : Fin m × Fin m, max 0 (18000 * rew (θ p.1) (θ p.2)) = 18000 * rew (θ p.1) (θ p.2) := fun p =>
    max_eq_right (mul_nonneg (by norm_num) (show (0 : ℝ) ≤ rew _ _ from le_max_left _ _))
  simp only [e1, e2, ← Finset.mul_sum] at h
  linarith

theorem lmove_mv {m : ℕ} (hm : 2 ≤ m) (k : Nbr) : lmove m k false false = mv k := by cases k <;> simp [lmove, mv, hm]

/-- One extra neighbour. -/
theorem price_one (k : Fin 1 → Nbr) : PrivatePrice k 155200 := by
  intro a b c hF θ
  have hc : cnum k ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨S, h1, h2⟩ := (ManyMates.localBounds' TwoMoreLines.privateRest).priv 1 k (by omega) (fun _ _ => by omega) a b c hF θ
  have hS : S = fun _ => false := funext fun i => by
    rcases e : S i with _ | _
    · rfl
    · have := (h1 i e).2; omega
  subst hS
  obtain ⟨M, h3, h4⟩ := h2 (fun _ => false) (by simp)
  refine ⟨M, h3, ?_⟩
  refine of_bound a b c θ (cap := 152100 - ∑ i, lmove 1 (k i) false false - ∑ i, (if k i = .high then 2625 * F2 (θ i) else 0)) ?_ ?_
  · have : capP 1 (cnum k) = 152100 := rfl
    rw [this] at h4; linarith
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    have : mv (k default) ≤ lmove 1 (k default) false false + 3100 := by cases k default <;> norm_num [mv, lmove]
    linarith

/-- A `high` shared neighbour and a private one: the ten windows of `TwoMoreLines.HighRuns`. -/
theorem price_high (k : Fin 2 → Nbr) {i j : Fin 2} (hij : i ≠ j) (hi : k i = .high) (hj : k j = .priv) : PrivatePrice k 289060 := by
  intro a b c hF θ
  have li : labOf (k i) false false = .a := by rw [hi]; rfl
  have lj : labOf (k j) false false = .n := by rw [hj]; rfl
  have cov : ∀ l, l = i ∨ l = j := fun l => by omega
  obtain ⟨ε, q, hε, q0, q1⟩ := norm_alpha (θ i / hh 768)
  obtain ⟨lo, hi', red, t, w, y0, y1⟩ := exists_win .n (Or.inl rfl) q0 q1
  have hp : (List.ofFn fun l => labOf (k l) false false).Perm t.sl := by
    rw [w.sl]
    have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [List.ofFn_succ, li, lj]
    · simpa [List.ofFn_succ, li, lj] using List.Perm.swap _ _ _
  obtain ⟨M, hM, hb⟩ := priv_row (m := 2) le_rfl w.row (S := fun _ => false) (R := fun _ => false) hp hF θ hε q fun l => by
    rcases cov l with rfl | rfl
    · obtain ⟨u, hu⟩ := w.wa
      exact ⟨0, by rw [li, hu]; push_cast; linarith, by rw [li, hu]; push_cast; linarith⟩
    · obtain ⟨z, z1, z2⟩ := norm_theta (ε * (θ l / hh 768) + 384 * q)
      exact ⟨z, by rw [lj, w.wo]; push_cast; linarith, by rw [lj, w.wo]; push_cast; linarith⟩
  refine ⟨M, hM, of_bound a b c θ (cap := ((289060 - red : ℤ) : ℝ) - ∑ i, mv (k i)) ?_ ?_⟩
  · simp only [lmove_mv le_rfl] at hb; push_cast at hb ⊢; linarith
  · have h1 := w.F2_le y0 y1
    rw [F2_turn hε] at h1
    have h2 : ∑ l, (if k l = .high then 2625 * F2 (θ l) else 0) = 2625 * F2 (θ i) := by
      rw [Finset.sum_eq_single i, ite_eq_left hi]
      · intro l _ hl
        rcases cov l with rfl | rfl
        · exact absurd rfl hl
        · rw [hj, ite_eq_right (by simp)]
      · simp
    rw [h2]; push_cast; linarith

/-- No `high` neighbour. -/
theorem price_low (k : Fin 2 → Nbr) (h : ∀ i, k i ≠ .high) : PrivatePrice k 289060 := by
  intro a b c hF θ
  obtain ⟨t, ht, h1, h2, h3⟩ := dec2 _ (mem_allN (k 0)) _ (mem_allN (k 1)) _ (mem_bool false) _ (mem_bool false)
    (by simp) (by simp) (fun h' => h'.elim (fun e => absurd e (h 0)) (fun e => absurd e (h 1)))
  obtain ⟨M, hM, hb⟩ := priv_row le_rfl (done2 t ht) (S := fun _ => false) (R := fun _ => false) (by simpa [List.ofFn_succ] using h1) hF θ (Or.inl rfl) 0
    (full θ fun i => by fin_cases i; exacts [h2, h3])
  refine ⟨M, hM, of_bound a b c θ (cap := ((289060 : ℤ) : ℝ) - ∑ i, mv (k i)) ?_ ?_⟩
  · simp only [lmove_mv le_rfl] at hb; linarith
  · rw [Finset.sum_eq_zero (f := fun i => if k i = .high then 2625 * F2 (θ i) else 0) fun i _ => ite_eq_right (h i)]
    push_cast; linarith

/-- Two extra neighbours. -/
theorem price_two (H : HighRows) (k : Fin 2 → Nbr) : PrivatePrice k 289060 := by
  by_cases h : ∃ i, k i = .high
  · by_cases h' : ∀ i, k i ≠ .priv
    · exact H k h h'
    · push Not at h'
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := h'
      exact price_high k (by rintro rfl; rw [hi] at hj; cases hj) hi hj
  · push Not at h
    exact price_low k h

/-- The replacement of a `high` neighbour by a private one. -/
def ord : Nbr → TangentTurns.Nbr
  | .low => .low
  | _ => .priv

theorem F2_le (t : ℝ) : 0 ≤ F2 t ∧ F2 t ≤ 1 := by
  unfold F2; exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩

/-- One neighbour: the extra harmonic term, the correction and the transfer are at most 13600. -/
theorem ord_le (k : Nbr) (t : ℝ) : 3000 * (lmult k * jc (F2 t)) + mv k + (if k = .high then 2625 * F2 t else 0) ≤
    3000 * (TangentTurns.nMult (ord k) * jc (F2 t)) - TangentTurns.nSur (ord k) + 13600 * (if k = .high then 1 else 0) := by
  obtain ⟨h0, h1⟩ := F2_le t
  have hj : jc (F2 t) ≤ 21 / 8 := by unfold jc; nlinarith
  cases k <;> simp [lmult, mv, ord, TangentTurns.nMult, TangentTurns.nSur] <;> linarith

/-- **066h, section 2**: three extra neighbours, at most two of them shared, of any kinds. -/
theorem price_three (k : Fin 3 → Nbr) (hq : cnum k ≤ 2) : PrivatePrice k 366900 := by
  intro a b c hF θ
  have hc : TangentTurns.cntN (fun i => ord (k i)) ≤ cnum k := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro h; rw [h] at hi; exact hi rfl
  obtain ⟨M, hM, hb⟩ := TangentTurns.privateTable 3 (fun i => ord (k i)) (by omega) (fun i hi => by
    cases h : k i <;> rw [h] at hi <;> cases hi) a b c hF θ
  refine ⟨M, hM, ?_⟩
  have e1 : (fun i => TangentTurns.nRatio (ord (k i))) = fun i => lratio (k i) false false := by
    funext i; cases k i <;> rfl
  have e2 : TangentTurns.capP 3 = 339700 := rfl
  rw [e1, e2] at hb
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ord_le (k i) (θ i)
  have h2 : ∑ i, (if k i = .high then (1 : ℝ) else 0) ≤ 2 := by
    rw [Finset.sum_boole]
    have : (Finset.univ.filter fun i => k i = .high).card ≤ cnum k := Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hi]; simp
    exact_mod_cast this.trans hq
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have hb' : 10 ^ 7 * PatternRule.dir.real (WeightedWinners.WLoss a b c (fun _ : Fin 1 => 0) θ fun i => lratio (k i) false false)
      + 18000 * ∑ i, pen (θ i) + 3000 * ∑ i, TangentTurns.nMult (ord (k i)) * jc (F2 (θ i)) - 18000 * ∑ p ∈ M, rew (θ p.1) (θ p.2) ≤
      339700 + ∑ i, TangentTurns.nSur (ord (k i)) := hb
  linarith

end HigherCounts
