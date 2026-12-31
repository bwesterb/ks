import AngularRecords.Share

/-!
# The bounds of the text that the main proof does not use

Section 3 of 056ak bounds the number of common records in another way: by the bounds (3) for the single records (`Arm.upper`, `Records.lower`) and a scan along the arm of the leader.  These are the tests of
`angular_records.cpp`.  They are proved here, so that every test of that program is known to be necessary; the search over its 10,464 boxes is not repeated in Lean.
-/

open scoped InnerProductSpace
open Real OneFullTriple

set_option linter.unusedSectionVars false

namespace AngularRecords

/-- **Section 3, `R < 2.76`** if the three squared overlaps are below `.424`. -/
theorem text_R {a b c : ℂ} (t : Triple a b c) (ha : overlap a < 0.424) (hb : overlap b < 0.424) (hc : overlap c < 0.424) : ‖a‖ * ‖b‖ < 2.76 := by
  have a0 := overlap_pos a
  have b0 := overlap_pos b
  have s := t.sum
  have m : 0.424 * 0.152 < overlap a * overlap b := by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
  have e : (‖a‖ * ‖b‖) ^ 2 = 1 + overlap c / (overlap a * overlap b) := by
    rw [mul_pow, sq_eq, sq_eq]; field_simp; linarith
  have : overlap c / (overlap a * overlap b) < 6.6 := by rw [div_lt_iff₀ (by positivity)]; linarith
  by_contra hh
  have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hh) 2
  rw [e] at this
  norm_num at this
  linarith

/-- **Section 3, no extra revolution**: at most thirty turns with product of cosines at least `1/R` have a sum below `5π/2`. -/
theorem no_revolution {n : ℕ} {R σ : ℝ} (hR : R < 2.76) (hn : n ≤ 30) (hσ : 5 * π / 2 ≤ σ) : ¬Fits n R σ := by
  rintro ⟨n0, h1, h2⟩
  have p0 := pi_pos
  have nr : (0 : ℝ) < n := by exact_mod_cast n0
  have n3 : (n : ℝ) ≤ 30 := by exact_mod_cast hn
  have s0 : 0 < σ := by linarith
  have h30 := prod_cos_le (Finset.range n) (fun _ => σ / n) (n := 30) (σ := 5 * π / 2) (by norm_num) (by simpa using hn) (fun _ _ => by positivity) (fun _ _ => h1.le) (by positivity)
    (by push_cast; linarith) (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ nr.ne']; exact hσ)
  rw [Finset.prod_const, Finset.card_range] at h30
  push_cast at h30
  rw [show 5 * π / 2 / 30 = π / 12 by ring] at h30
  have c2 : cos (π / 12) ^ 2 ≤ 0.93302 := by
    have := cos_sq (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at this
    have q : √3 < 1.73206 := by rw [sqrt_lt' (by norm_num)]; norm_num
    rw [this]; linarith
  have c30 : cos (π / 12) ^ 30 ≤ 0.93302 ^ 15 := by
    rw [show 30 = 2 * 15 by norm_num, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) c2 15
  have : R * cos (σ / n) ^ n ≤ 2.76 * 0.93302 ^ 15 := mul_le_mul hR.le (h30.trans c30) (pow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [div_pos s0 nr], h1.le⟩) _) (by norm_num)
  norm_num at this
  linarith

/-- **The scan of the text**: go through the records of the leader; count one more if the test `T` allows the current record to be the next record of the follower. -/
def scan (T : ℕ → ℕ → Prop) [DecidableRel T] (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if scan T q i < q ∧ T (i + 1) (scan T q i + 1) then scan T q i + 1 else scan T q i

theorem scan_succ (T : ℕ → ℕ → Prop) [DecidableRel T] (q i : ℕ) :
    scan T q (i + 1) = if scan T q i < q ∧ T (i + 1) (scan T q i + 1) then scan T q i + 1 else scan T q i := rfl

/-- **The scan bounds the number of matches**: `f w`, `f' w` are the places of the common record `w` on the two arms; both orders agree. -/
theorem card_le_scan {ι : Type*} (K : Finset ι) (f f' : ι → ℕ) {T : ℕ → ℕ → Prop} [DecidableRel T] {p q : ℕ} (hT : ∀ i j j', j' ≤ j → T i j → T i j')
    (h1 : ∀ w ∈ K, 0 < f w ∧ f w ≤ p) (h2 : ∀ w ∈ K, 0 < f' w ∧ f' w ≤ q) (inj : ∀ w ∈ K, ∀ w' ∈ K, f w = f w' → w = w')
    (mono : ∀ w ∈ K, ∀ w' ∈ K, f w < f w' → f' w < f' w') (h : ∀ w ∈ K, T (f w) (f' w)) : K.card ≤ scan T q p := by
  classical
  have key : ∀ i, (K.filter fun w => f w ≤ i).card ≤ scan T q i := by
    intro i
    induction i with
    | zero =>
      rw [Finset.card_eq_zero.2]
      · exact Nat.zero_le _
      · exact Finset.filter_eq_empty_iff.2 fun w hw => by have := (h1 w hw).1; omega
    | succ i ih =>
      have up : scan T q i ≤ scan T q (i + 1) := by rw [scan_succ]; split <;> omega
      by_cases ex : ∃ w ∈ K, f w = i + 1
      · obtain ⟨w, hw, e⟩ := ex
        have sub : (K.filter fun w => f w ≤ i + 1) = insert w (K.filter fun w => f w ≤ i) := by
          ext w'
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨a, b⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le b) with h | h
            · exact Or.inr ⟨a, by omega⟩
            · exact Or.inl (inj w' a w hw (h.trans e.symm))
          · rintro (rfl | ⟨a, b⟩)
            exacts [⟨hw, by omega⟩, ⟨a, by omega⟩]
        have c := Finset.card_insert_le w (K.filter fun w => f w ≤ i)
        rw [← sub] at c
        by_cases lt : (K.filter fun w => f w ≤ i).card < scan T q i
        · omega
        · -- the earlier matches occupy different earlier places of the follower
          have big : (K.filter fun w => f w ≤ i).card ≤ f' w - 1 := by
            have := Finset.card_le_card_of_injOn (s := K.filter fun w => f w ≤ i) (t := Finset.Icc 1 (f' w - 1)) f' (fun w' hw' => by
              obtain ⟨a, b⟩ := Finset.mem_filter.1 hw'
              have := mono w' a w hw (by omega)
              have := (h2 w' a).1
              exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (fun w' hw' w'' hw'' e' => by
              obtain ⟨a, -⟩ := Finset.mem_filter.1 hw'
              obtain ⟨a', -⟩ := Finset.mem_filter.1 hw''
              rcases lt_trichotomy (f w') (f w'') with h | h | h
              · have := mono _ a _ a' h; omega
              · exact inj _ a _ a' h
              · have := mono _ a' _ a h; omega)
            rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
          have b := h2 w hw
          have t := hT _ _ (scan T q i + 1) (by omega) (h w hw)
          rw [e] at t
          have : scan T q (i + 1) = scan T q i + 1 := by rw [scan_succ, ite_eq_left ⟨by omega, t⟩]
          omega
      · push Not at ex
        refine le_trans (le_of_eq ?_) (ih.trans up)
        congr 1
        exact Finset.filter_congr fun w hw => by have := ex w hw; omega
  refine le_trans (le_of_eq ?_) (key p)
  rw [Finset.filter_true_of_mem fun w hw => (h1 w hw).2]

open Classical in
/-- **Equal signs, as in the text**: `U i` upper bounds for the angles of the leader, `L j` lower bounds, increasing in `j`, for those of the follower, `g` the gap. -/
theorem equal_scan {A : Finset ℂ} {a b : ℂ} {s s' g : ℝ} {p q : ℕ} {T T' : ℕ → ℂ} {d d' : ℕ → ℝ} (hA : Long A) (a0 : a ≠ 0) (b0 : b ≠ 0) (X : Arm A a s p T d) (Y : Arm A b s' q T' d')
    {U L : ℕ → ℝ} (hU : ∀ i, 0 < i → i ≤ p → d i ≤ U i) (hL : ∀ j, 0 < j → j ≤ q → L j ≤ d' j) (mL : Monotone L) (K : Finset ℂ)
    (hK : ∀ w ∈ K, ∃ i j, (0 < i ∧ i ≤ p ∧ T i = w) ∧ (0 < j ∧ j ≤ q ∧ T' j = w) ∧ g + d' j ≤ d i) : K.card ≤ scan (fun i j => g + L j ≤ U i) q p := by
  choose! f f' h1 h2 h3 using hK
  refine card_le_scan K f f' (fun i j j' h h' => (add_le_add_right (mL h) g).trans h') (fun w hw => ⟨(h1 w hw).1, (h1 w hw).2.1⟩) (fun w hw => ⟨(h2 w hw).1, (h2 w hw).2.1⟩)
    (fun w hw w' hw' e => by rw [← (h1 w hw).2.2, e, (h1 w' hw').2.2]) (fun w hw w' hw' lt => ?_) fun w hw => ?_
  · have n1 := X.norm_lt hA a0 lt (h1 w' hw').2.1
    rw [(h1 w hw).2.2, (h1 w' hw').2.2] at n1
    by_contra hh
    rcases (not_lt.1 hh).eq_or_lt with h | h
    · rw [← (h2 w hw).2.2, ← h, (h2 w' hw').2.2] at n1; exact lt_irrefl _ n1
    · have := Y.norm_lt hA b0 h (h2 w hw).2.1
      rw [(h2 w hw).2.2, (h2 w' hw').2.2] at this; linarith
  · have := hU _ (h1 w hw).1 (h1 w hw).2.1
    have := hL _ (h2 w hw).1 (h2 w hw).2.1
    have := h3 w hw
    linarith

end AngularRecords
