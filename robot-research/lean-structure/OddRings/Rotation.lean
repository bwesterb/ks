import OddRings.Main

/-!
# A quarter-turn about the unused axis (math-model 060d, section 3)

An odd number of turns, alternately about the first two current axes, whose product is a turn by 90 or -90 degrees about the third axis,
costs at least 270 degrees.  Any real angles.  Derived from the ring theorem (the text goes the other way).
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real Finset Matrix

namespace OddRings

lemma rot_zero (b : Bool) : rot b 0 = 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_add (b : Bool) (x y : ℝ) : rot b x * rot b y = rot b (x + y) := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three, cos_add, sin_add] <;> ring

lemma rot_orth (b : Bool) (x : ℝ) : (rot b x)ᵀ * rot b x = 1 := by
  have := sin_sq_add_cos_sq x
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith

lemma word_orth (b : Bool) (a : ℕ → ℝ) (n : ℕ) : (word b a n)ᵀ * word b a n = 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (word b a n), ih, Matrix.one_mul, rot_orth]

/-- A column as a vector. -/
noncomputable def col (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : E := !₂[M 0 j, M 1 j, M 2 j]

lemma col_inner (M N : Matrix (Fin 3) (Fin 3) ℝ) (j k : Fin 3) : ⟪col M j, col N k⟫_ℝ = (Mᵀ * N) j k := by
  rw [BowTies.inner_coord]; simp [col, Matrix.mul_apply, Fin.sum_univ_three]

/-- The index of an axis. -/
def ix (b : Bool) : Fin 3 := if b then 1 else 0

lemma axis_succ (b : Bool) (i : ℕ) : axis b (i + 1) = !axis b i := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> cases b <;> simp [axis, Nat.add_mod, h]

lemma rot_col (b : Bool) (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) : col (M * rot b x) (ix b) = col M (ix b) := by
  cases b <;> ext i <;> fin_cases i <;> simp [col, rot, ix, Matrix.mul_apply, Fin.sum_univ_three]

/-- The axis of the turn number `i`, in space. -/
noncomputable def ax (b : Bool) (a : ℕ → ℝ) (i : ℕ) : E := col (word b a i) (ix (axis b i))

variable {b : Bool} {a : ℕ → ℝ}

lemma ax_next (i : ℕ) : ax b a i = col (word b a (i + 1)) (ix (axis b i)) := by rw [word, rot_col]; rfl

lemma ax_unit (i : ℕ) : ‖ax b a i‖ = 1 := by
  have : ‖ax b a i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ax, col_inner, word_orth]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma ax_orth (i : ℕ) : ⟪ax b a i, ax b a (i + 1)⟫_ℝ = 0 := by
  rw [ax_next, ax, col_inner, word_orth, axis_succ]; cases axis b i <;> simp [ix]

lemma ax_diag (i : ℕ) : ⟪ax b a i, ax b a (i + 2)⟫_ℝ = cos (a (i + 1)) := by
  rw [ax_next, ax, show i + 2 = i + 1 + 1 by ring, axis_succ, axis_succ, Bool.not_not, col_inner,
    show word b a (i + 1 + 1) = word b a (i + 1) * rot (axis b (i + 1)) (a (i + 1)) from rfl, ← Matrix.mul_assoc, word_orth, Matrix.one_mul, axis_succ]
  cases axis b i <;> simp [ix, rot]

lemma axis_odd {m : ℕ} (hm : Odd m) (b : Bool) : axis b m = !b := by
  have := Nat.odd_iff.1 hm
  cases b <;> simp [axis, this]

lemma arccos_abs_cos (x : ℝ) : arccos |cos x| ≤ |x| := by
  rcases le_total |x| (π / 2) with h | h
  · rw [← cos_abs x, abs_of_nonneg (cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg x, pi_pos]) h), arccos_cos (abs_nonneg x) (by linarith [pi_pos])]
  · exact (arccos_le_pi_div_two.2 (abs_nonneg _)).trans h

/-- The case in which the product of the cosines is not negative. -/
lemma quarter_of_cos {m : ℕ} (hm : Odd m) {e : ℝ} (he : e = 1 ∨ e = -1) (h : word b a m = quarter e) (hc : 0 ≤ ∏ i ∈ range m, cos (a i)) :
    3 * π / 2 ≤ ∑ i ∈ range m, |a i| := by
  have m1 : m ≠ 1 := by
    rintro rfl
    simp only [word, Matrix.one_mul] at h
    cases b
    · have := congrFun (congrFun h 0) 0; simp [axis, rot, quarter] at this
    · have := congrFun (congrFun h 1) 1; simp [axis, rot, quarter] at this
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by have := hm.pos; omega⟩
  -- the sign with which the first axis comes back
  obtain ⟨c, hc1, c0, cl⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ax b a (k + 2) = c • ax b a 0 ∧ ⟪ax b a (k + 1), ax b a 1⟫_ℝ = -c * cos (a 0) := by
    have l : ax b a (k + 1) = col (quarter e) (ix b) := by
      rw [ax_next, show k + 1 + 1 = k + 2 by ring, h]
      have := axis_succ b (k + 1)
      rw [show k + 1 + 1 = k + 2 by ring, axis_odd hm] at this
      rw [Bool.not_inj this.symm]
    have f : ax b a 1 = col (rot b (a 0)) (ix (!b)) := by simp [ax, word, axis]
    have g : ax b a (k + 2) = col (quarter e) (ix (!b)) := by rw [ax, h, axis_odd hm]
    have z : ax b a 0 = col 1 (ix b) := by simp [ax, word, axis]
    rw [l, f, g, z, col_inner]
    cases b
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [col, quarter, ix, Matrix.one_apply]
      · simp [quarter, rot, ix, Matrix.mul_apply, Fin.sum_univ_three]
    · refine ⟨e, he, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [col, quarter, ix, Matrix.one_apply]
      · simp [quarter, rot, ix, Matrix.mul_apply, Fin.sum_univ_three]
  have cc : c * c = 1 := by rcases hc1 with rfl | rfl <;> norm_num
  have z : ax b a 0 = c • ax b a (k + 2) := by rw [c0, smul_smul, cc, one_smul]
  let r : ℕ → E := fun i => ax b a (i % (k + 2))
  have rr : ∀ i, i < k + 2 → r i = ax b a i := fun i hi => by simp only [r]; rw [Nat.mod_eq_of_lt hi]
  have r0 : r (k + 2) = ax b a 0 := by simp only [r]; rw [Nat.mod_self]
  have r1 : r (k + 3) = ax b a 1 := by simp only [r]; rw [show k + 3 = 1 + (k + 2) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hs : Seq (k + 2) r := by
    refine ⟨fun i => by simp only [r, Nat.add_mod_right], fun i => ax_unit _, fun i => ?_⟩
    have lt := Nat.mod_lt i (show 0 < k + 2 by omega)
    have e1 : (i + 1) % (k + 2) = (i % (k + 2) + 1) % (k + 2) := by rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k + 2 by omega)]
    simp only [r]; rw [e1]
    generalize i % (k + 2) = j at *
    rcases Nat.lt_or_ge (j + 1) (k + 2) with q | q
    · rw [Nat.mod_eq_of_lt q]; exact ax_orth j
    · rw [show j = k + 1 by omega, Nat.mod_self, z, real_inner_smul_right, ax_orth]; ring
  have d : ∀ i ∈ range k, D r i = cos (a (i + 1)) := fun i hi => by
    have := mem_range.1 hi
    rw [D, rr i (by omega), rr (i + 2) (by omega), ax_diag]
  have d1 : D r k = c * cos (a (k + 1)) := by rw [D, rr k (by omega), r0, z, real_inner_smul_right, ax_diag]
  have d2 : D r (k + 1) = -c * cos (a 0) := by rw [D, rr (k + 1) (by omega), show k + 1 + 2 = k + 3 by ring, r1, cl]
  have ac : ∀ x, |c * x| = |x| := fun x => by rcases hc1 with rfl | rfl <;> simp
  have B := negative_bound (s := r) ((k + 1) / 2) (by have := Nat.odd_iff.1 hm; rw [show 2 * ((k + 1) / 2) + 1 = k + 2 by omega]; exact hs)
  rw [show 2 * ((k + 1) / 2) + 1 = k + 2 by have := Nat.odd_iff.1 hm; omega] at B
  refine (B ?_).trans ?_
  · rw [prod_range_succ, prod_range_succ, prod_congr rfl d, d1, d2]
    rw [prod_range_succ', prod_range_succ] at hc
    linear_combination hc - (∏ i ∈ range k, cos (a (i + 1))) * cos (a (k + 1)) * cos (a 0) * cc
  · rw [sum_range_succ, sum_range_succ, sum_range_succ' _ (k + 1), sum_range_succ _ k]
    simp only [W_eq]
    rw [d1, d2, ac, neg_mul, abs_neg, ac]
    refine add_le_add (add_le_add (sum_le_sum fun i hi => ?_) (arccos_abs_cos _)) (arccos_abs_cos _)
    rw [d i hi]; exact arccos_abs_cos _

/-! ### Large turns are cut into halves -/

/-- Each turn `x` replaced by the turns `x/2, 0, x/2`. -/
noncomputable def halves (a : ℕ → ℝ) (i : ℕ) : ℝ := if i % 3 = 1 then 0 else a (i / 3) / 2

lemma halves_eq (a : ℕ → ℝ) (n : ℕ) : halves a (3 * n) = a n / 2 ∧ halves a (3 * n + 1) = 0 ∧ halves a (3 * n + 2) = a n / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold halves
  · rw [ite_eq_right (by omega), show 3 * n / 3 = n by omega]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), show (3 * n + 2) / 3 = n by omega]

lemma word_halves (n : ℕ) : word b (halves a) (3 * n) = word b a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, y, z⟩ := halves_eq a n
    have p : axis b (3 * n) = axis b n := by simp only [axis]; rw [show 3 * n % 2 = n % 2 by omega]
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, word, word, word, ih, x, y, show 3 * n + 1 + 1 = 3 * n + 2 by ring, z, rot_zero, Matrix.mul_one,
      show axis b (3 * n + 2) = axis b (3 * n) by rw [show 3 * n + 2 = 3 * n + 1 + 1 by ring, axis_succ, axis_succ, Bool.not_not], p, Matrix.mul_assoc, rot_add, word]
    congr 2; ring

lemma sum_halves (n : ℕ) : ∑ i ∈ range (3 * n), |halves a i| = ∑ i ∈ range n, |a i| := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, y, z⟩ := halves_eq a n
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, x, y, show 3 * n + 1 + 1 = 3 * n + 2 by ring, z, sum_range_succ, abs_zero, abs_div, abs_two]
    ring

/-- **Section 3.**  An odd number of turns by any angles, alternately about the first two current axes (either one first), with product a
turn by ±90 degrees about the third axis: the absolute angles add up to at least 270 degrees. -/
theorem quarter_turn {m : ℕ} (hm : Odd m) (b : Bool) (a : ℕ → ℝ) (h : word b a m = quarter 1 ∨ word b a m = quarter (-1)) :
    3 * π / 2 ≤ ∑ i ∈ range m, |a i| := by
  have key : ∀ (k m : ℕ) (a : ℕ → ℝ), Odd m → (word b a m = quarter 1 ∨ word b a m = quarter (-1)) → (∀ i < m, |a i| ≤ 2 ^ k * (π / 2)) →
      3 * π / 2 ≤ ∑ i ∈ range m, |a i| := by
    intro k
    induction k with
    | zero =>
      intro m a hm h small
      have c : 0 ≤ ∏ i ∈ range m, cos (a i) := prod_nonneg fun i hi => by
        have := small i (mem_range.1 hi)
        rw [pow_zero, one_mul] at this
        exact cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [neg_abs_le (a i)]) ((le_abs_self _).trans this)
      rcases h with h | h
      · exact quarter_of_cos hm (.inl rfl) h c
      · exact quarter_of_cos hm (.inr rfl) h c
    | succ k ih =>
      intro m a hm h small
      rw [← sum_halves]
      refine ih (3 * m) (halves a) (Odd.mul (by decide) hm) (by rwa [word_halves]) fun i hi => ?_
      unfold halves; split_ifs
      · rw [abs_zero]; positivity
      · have := small (i / 3) (by omega)
        rw [abs_div, abs_two]; rw [pow_succ] at this; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i ∈ range m, |a i|) (one_lt_two : (1:ℝ) < 2)
  refine key k m a hm h fun i hi => ?_
  have l := single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg (a i)) (mem_range.2 hi)
  have p : (0:ℝ) < 2 ^ k := by positivity
  have := Real.two_le_pi
  nlinarith

/-- The same for any number of turns, odd or even: a turn 0 can be added at the end. -/
theorem quarter_turn_any (m : ℕ) (b : Bool) (a : ℕ → ℝ) (h : word b a m = quarter 1 ∨ word b a m = quarter (-1)) :
    3 * π / 2 ≤ ∑ i ∈ range m, |a i| := by
  rcases Nat.even_or_odd m with hm | hm
  · let a' : ℕ → ℝ := fun i => if i < m then a i else 0
    have e : ∀ n ≤ m, word b a' n = word b a n := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => intro k; rw [word, word, ih (by omega)]; simp only [a']; rw [ite_eq_left (by omega)]
    have z : a' m = 0 := by simp [a']
    have w : word b a' (m + 1) = word b a m := by rw [word, z, rot_zero, Matrix.mul_one, e m le_rfl]
    have := quarter_turn hm.add_one b a' (by rwa [w])
    rw [sum_range_succ, z, abs_zero, add_zero] at this
    refine this.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
    simp only [a']; rw [ite_eq_left (mem_range.1 hi)]
  · exact quarter_turn hm b a h

end OddRings
