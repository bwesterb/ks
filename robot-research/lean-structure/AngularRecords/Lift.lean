import AngularRecords.Statement

/-! Sections 1 and 2: lifted angles, the tree of forced long options, the records of a root. -/

open scoped InnerProductSpace
open Real OneFullTriple

set_option linter.unusedSectionVars false

namespace AngularRecords

variable {A : Finset ℂ} {r u w a b T P Q : ℂ} {φ ψ δ β s : ℝ}

/-! ### Lifted angles -/

theorem At.re (h : At r φ w) : w.re = ‖w‖ / ‖r‖ * (cos φ * r.re - sin φ * r.im) := by
  unfold At at h
  have := congrArg Complex.re h
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
  exact this

theorem At.im (h : At r φ w) : w.im = ‖w‖ / ‖r‖ * (cos φ * r.im + sin φ * r.re) := by
  unfold At at h
  have := congrArg Complex.im h
  rw [mul_assoc, Complex.im_ofReal_mul, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at this
  exact this

theorem inner_eq (u w : ℂ) : ⟪u, w⟫_ℝ = u.re * w.re + u.im * w.im := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

theorem norm_sq_eq (r : ℂ) : ‖r‖ ^ 2 = r.re * r.re + r.im * r.im := by rw [Complex.sq_norm, Complex.normSq_apply]

/-- The inner product of two slopes in terms of their lifted angles. -/
theorem At.inner (r0 : r ≠ 0) (h : At r φ u) (h' : At r ψ w) : ⟪u, w⟫_ℝ = ‖u‖ * ‖w‖ * cos (ψ - φ) := by
  have n := norm_pos_iff.2 r0
  have q := norm_sq_eq r
  rw [inner_eq, h.re, h.im, h'.re, h'.im, cos_sub]
  field_simp
  linear_combination ‖u‖ * ‖w‖ * (cos φ * cos ψ + sin φ * sin ψ) * -q

theorem At.self (r0 : r ≠ 0) : At r 0 r := by
  have n := (norm_pos_iff.2 r0).ne'
  unfold At
  rw [div_self n]; simp

/-- The angle in `(-π, π]` from `u` to `w`. -/
theorem at_arg (u0 : u ≠ 0) : At u (Complex.arg (w / u)) w := by
  have h := Complex.norm_mul_exp_arg_mul_I (w / u)
  unfold At
  rw [← norm_div, h, div_mul_cancel₀ _ u0]

theorem At.trans (u0 : u ≠ 0) (h : At r φ u) (h' : At u δ w) : At r (φ + δ) w := by
  have n : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 u0).ne'
  unfold At at *
  calc w = ((‖w‖ / ‖u‖ : ℝ) : ℂ) * Complex.exp (δ * Complex.I) * (((‖u‖ / ‖r‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) * r) := by rw [← h]; exact h'
    _ = _ := by
      push_cast
      rw [add_mul, Complex.exp_add]
      field_simp

/-- The lifted angle is determined up to full turns. -/
theorem At.unique (r0 : r ≠ 0) (w0 : w ≠ 0) (h : At r φ w) (h' : At r ψ w) : ∃ n : ℤ, φ = ψ + n * (2 * π) := by
  have k : ((‖w‖ / ‖r‖ : ℝ) : ℂ) ≠ 0 := by
    have := norm_pos_iff.2 r0
    have := norm_pos_iff.2 w0
    exact_mod_cast (div_pos ‹0 < ‖w‖› ‹0 < ‖r‖›).ne'
  unfold At at h h'
  have e := mul_left_cancel₀ k (mul_right_cancel₀ r0 (h.symm.trans h'))
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- A projection step is a turn by less than a right angle; the length is multiplied by its cosine. -/
theorem step_turn (u0 : u ≠ 0) (w0 : w ≠ 0) (h : Step u w) :
    |Complex.arg (w / u)| < π / 2 ∧ ‖w‖ = ‖u‖ * cos (Complex.arg (w / u)) := by
  have nw := norm_pos_iff.2 w0
  have nu := norm_pos_iff.2 u0
  have e := (At.self u0).inner u0 (at_arg (w := w) u0)
  rw [sub_zero, h] at e
  have e2 : ‖w‖ = ‖u‖ * cos (Complex.arg (w / u)) := mul_left_cancel₀ nw.ne' (by linear_combination e)
  refine ⟨?_, e2⟩
  by_contra hh
  have c := cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hh) (by linarith [Complex.abs_arg_le_pi (w / u), pi_pos])
  rw [cos_abs] at c
  nlinarith

/-! ### The tree of forced long options -/

/-- The long options reached from the root `r` by `n` projections (all of them onto long options). -/
def Lay (A : Finset ℂ) (r : ℂ) : ℕ → ℂ → Prop
  | 0, w => w = r
  | n + 1, w => w ∈ A ∧ ∃ u, Lay A r n u ∧ Step u w

/-- **Completion**: if no two reached slopes conflict, they and the short options of the remaining pairs give a selection. -/
theorem exists_conflict (hA : Long A) (h : Blocks A r) : ∃ P Q n m, Lay A r n P ∧ Lay A r m Q ∧ Conflict P Q := by
  by_contra hh
  push Not at hh
  have T0 : ∀ T ∈ A, T ≠ 0 := fun T hT e => hA.zero (e ▸ hT)
  have mix : ∀ u n, Lay A r n u → ∀ T ∈ A, (∀ m, ¬Lay A r m T) → ¬Conflict u (opp T) := fun u n hu T hT hn hc =>
    hn (n + 1) ⟨hT, u, hu, (step_iff (T0 T hT)).2 hc⟩
  obtain ⟨T, hT, h1, h2⟩ := h ({w | ∃ n, Lay A r n w} ∪ {w | ∃ T ∈ A, (∀ m, ¬Lay A r m T) ∧ w = opp T}) (by
    rintro u (⟨n, hu⟩ | ⟨T, hT, hn, rfl⟩) w (⟨m, hw⟩ | ⟨T', hT', hn', rfl⟩) hc
    · exact hh u w n m hu hw hc
    · exact mix u n hu T' hT' hn' hc
    · exact mix w m hw T hT hn hc.symm
    · have e := hc.eq_opp (by
        rw [norm_opp, norm_opp, ← mul_inv]
        exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (hA _ hT).1 (hA _ hT').1))
      rw [opp_opp] at e
      exact (hA T' hT').2 (e ▸ hT)) (Or.inl ⟨0, rfl⟩)
  rw [Set.mem_union, not_or] at h1 h2
  exact h2.2 ⟨T, hT, fun m hm => h1.1 ⟨m, hm⟩, rfl⟩

/-- **One lifted angle for every reached long option**: a tree with root `r`, given by a rank and a parent for every reached vertex. -/
theorem exists_tree (hA : Long A) (r0 : r ≠ 0) : ∃ (φ : ℂ → ℝ) (rk : ℂ → ℕ) (par : ℂ → ℂ), φ r = 0 ∧
    ∀ w n, Lay A r n w → w = r ∨ (w ∈ A ∧ (∃ m, Lay A r m (par w)) ∧ rk (par w) < rk w ∧ par w ≠ 0 ∧ Step (par w) w ∧
      φ w = φ (par w) + Complex.arg (w / par w)) := by
  classical
  let rk : ℂ → ℕ := fun w => if h : ∃ n, Lay A r n w then Nat.find h else 0
  have rkr : rk r = 0 := by
    have h : ∃ n, Lay A r n r := ⟨0, rfl⟩
    simp only [rk, h, dite_true]
    exact (Nat.find_eq_zero h).2 rfl
  have rs : ∀ w n, Lay A r n w → Lay A r (rk w) w ∧ rk w ≤ n := fun w n h => by
    have h' : ∃ n, Lay A r n w := ⟨n, h⟩
    simp only [rk, h', dite_true]
    exact ⟨Nat.find_spec h', Nat.find_min' h' h⟩
  have ex : ∀ w, (∃ n, Lay A r n w) → w ≠ r → ∃ u, w ∈ A ∧ (∃ m, Lay A r m u) ∧ rk w = rk u + 1 ∧ Step u w := by
    rintro w ⟨n, h⟩ ne
    obtain ⟨h1, -⟩ := rs w n h
    rcases e : rk w with _ | k
    · rw [e] at h1; exact absurd h1 ne
    · rw [e] at h1
      obtain ⟨hw, u, hu, st⟩ := h1
      refine ⟨u, hw, ⟨k, hu⟩, ?_, st⟩
      have h2 := rs u k hu
      have h3 := (rs w (rk u + 1) ⟨hw, u, h2.1, st⟩).2
      omega
  choose! par h1 h2 h3 h4 using ex
  refine ⟨fun w => ∑ i ∈ Finset.range (rk w), Complex.arg (par^[i] w / par^[i + 1] w), rk, par, by simp [rkr], fun w n h => ?_⟩
  by_cases ne : w = r
  · exact Or.inl ne
  right
  have hw : ∃ n, Lay A r n w := ⟨n, h⟩
  refine ⟨h1 w hw ne, h2 w hw ne, by rw [h3 w hw ne]; omega, ?_, h4 w hw ne, ?_⟩
  · obtain ⟨m, hm⟩ := h2 w hw ne
    cases m with
    | zero => rw [show par w = r from hm]; exact r0
    | succ m => exact fun e => hA.zero (e ▸ hm.1)
  · beta_reduce
    rw [h3 w hw ne, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]

/-- **The records on the way to a reached vertex**, of the sign `s = 1` or `s = -1`. -/
theorem exists_arm (hA : Long A) (r0 : r ≠ 0) {φ : ℂ → ℝ} {rk : ℂ → ℕ} {par : ℂ → ℂ} (f0 : φ r = 0)
    (ht : ∀ w n, Lay A r n w → w = r ∨ (w ∈ A ∧ (∃ m, Lay A r m (par w)) ∧ rk (par w) < rk w ∧ par w ≠ 0 ∧ Step (par w) w ∧
      φ w = φ (par w) + Complex.arg (w / par w))) (hs : s = 1 ∨ s = -1) :
    ∀ N w, rk w ≤ N → (∃ n, Lay A r n w) → At r (φ w) w ∧ ∃ m T d, Arm A r s m T d ∧ s * φ w ≤ d m ∧ ‖w‖ ≤ ‖T m‖ ∧
      ∀ j, 0 < j → j ≤ m → φ (T j) = s * d j := by
  have base : At r (φ r) r ∧ ∃ m T d, Arm A r s m T d ∧ s * φ r ≤ d m ∧ ‖r‖ ≤ ‖T m‖ ∧ ∀ j, 0 < j → j ≤ m → φ (T j) = s * d j := by
    refine ⟨f0 ▸ At.self r0, 0, fun _ => r, fun _ => 0, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩, by simp [f0], le_rfl, fun j h h' => absurd h (by omega)⟩
    · exact fun j h => absurd h (by omega)
    · exact fun j h => absurd h (by omega)
    · exact fun j h => absurd h (by omega)
    · exact fun j h h' => absurd h (by omega)
    · intro j _; rw [mul_zero]; exact At.self r0
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  intro N
  induction N with
  | zero =>
    rintro w hw ⟨n, h⟩
    rcases ht w n h with rfl | ⟨-, -, h, -⟩
    · exact base
    · omega
  | succ N ih =>
    rintro w hw ⟨n, h⟩
    rcases ht w n h with rfl | ⟨wA, hp, hk, p0, st, hf⟩
    · exact base
    obtain ⟨ap, m, T, d, X, x1, x2, x3⟩ := ih (par w) (by omega) hp
    have w0 : w ≠ 0 := fun e => hA.zero (e ▸ wA)
    obtain ⟨t1, t2⟩ := step_turn p0 w0 st
    have aw : At r (φ w) w := by rw [hf]; exact ap.trans p0 (at_arg p0)
    refine ⟨aw, ?_⟩
    set τ := Complex.arg (w / par w) with hτ
    have st1 : |s * τ| < π / 2 := by
      rcases hs with rfl | rfl
      · rwa [one_mul]
      · rwa [neg_one_mul, abs_neg]
    have cs : cos (s * τ) = cos τ := by
      rcases hs with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, cos_neg]
    have sf : s * φ w = s * φ (par w) + s * τ := by rw [hf]; ring
    have b1 := abs_lt.1 st1
    by_cases new : d m < s * φ w
    · -- a new record
      have inc : s * φ w - d m ≤ s * τ := by linarith
      refine ⟨m + 1, fun j => if j ≤ m then T j else w, fun j => if j ≤ m then d j else s * φ w, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [X.root]
      · simp [X.zero]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
        · simp only [show j ≤ m by omega, show j + 1 ≤ m by omega, ite_true]; exact X.lt j h'
        · simpa using new
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
        · simp only [show j ≤ m by omega, show j + 1 ≤ m by omega, ite_true]; exact X.turn j h'
        · simp only [le_refl, ite_true, show ¬(j + 1 ≤ j) by omega, ite_false]; linarith
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
        · simp only [show j ≤ m by omega, show j + 1 ≤ m by omega, ite_true]; exact X.proj j h'
        · simp only [le_refl, ite_true, show ¬(j + 1 ≤ j) by omega, ite_false]
          have c1 : cos (s * τ) ≤ cos (s * φ w - d j) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) inc
          have c0 : 0 ≤ cos (s * τ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          rw [t2, ← cs]
          exact mul_le_mul x2 c1 c0 (norm_nonneg _)
      · intro j h1 h2
        by_cases h' : j ≤ m
        · simp only [h', ite_true]; exact X.mem j h1 h'
        · simp only [h', ite_false]; exact wA
      · intro j h2
        by_cases h' : j ≤ m
        · simp only [h', ite_true]; exact X.at_angle j h'
        · simp only [h', ite_false]; rw [← mul_assoc, ss, one_mul]; exact aw
      · simp
      · simp
      · intro j h1 h2
        by_cases h' : j ≤ m
        · simp only [h', ite_true]; exact x3 j h1 h'
        · simp only [h', ite_false]; rw [← mul_assoc, ss, one_mul]
    · exact ⟨m, T, d, X, not_lt.1 new, (Step.norm_le st).trans x2, x3⟩

/-- **Sections 1 and 2**: every root that the pairs prevent has records on two arms, no option on both, which with one further angle `θ`
turn by at least `π`. -/
theorem exists_records (hA : Long A) (h : Blocks A r) : ∃ p q T S d e θ, Records A r p q T S d e θ := by
  have r0 := h.ne_zero hA.zero
  obtain ⟨φ, rk, par, f0, ht⟩ := exists_tree hA r0
  suffices ∀ P Q, (∃ n, Lay A r n P) → (∃ n, Lay A r n Q) → Conflict P Q → φ Q ≤ φ P → ∃ p q T S d e θ, Records A r p q T S d e θ by
    obtain ⟨P, Q, n, m, hP, hQ, hc⟩ := exists_conflict hA h
    rcases le_total (φ Q) (φ P) with h | h
    · exact this P Q ⟨n, hP⟩ ⟨m, hQ⟩ hc h
    · exact this Q P ⟨m, hQ⟩ ⟨n, hP⟩ hc.symm h
  intro P Q hP hQ hc le
  obtain ⟨aP, p, T, d, X, x1, x2, x3⟩ := exists_arm hA r0 f0 ht (s := 1) (Or.inl rfl) _ P le_rfl hP
  obtain ⟨aQ, q, S, e, Y, y1, y2, y3⟩ := exists_arm hA r0 f0 ht (s := -1) (Or.inr rfl) _ Q le_rfl hQ
  have pq := hc.one_le
  have pq0 : 0 < ‖P‖ * ‖Q‖ := by linarith
  have i1 : (‖P‖ * ‖Q‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pq
  have i0 : 0 < (‖P‖ * ‖Q‖)⁻¹ := inv_pos.2 pq0
  have cθ : cos (arccos (‖P‖ * ‖Q‖)⁻¹) = (‖P‖ * ‖Q‖)⁻¹ := cos_arccos (by linarith) i1
  have dl : ∀ {s : ℝ} {m : ℕ} {T : ℕ → ℂ} {d : ℕ → ℝ}, Arm A r s m T d → ∀ j, 0 < j → j ≤ m → 0 < d j := by
    intro s m T d X j j0
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      have := X.lt j (by omega)
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rwa [X.zero] at this
      · exact (ih h (by omega)).trans this
  refine ⟨p, q, T, S, d, e, arccos (‖P‖ * ‖Q‖)⁻¹, X, Y, fun i j i0 hi j0 hj eq => ?_, arccos_nonneg _, arccos_lt_pi_div_two.2 i0, ?_, ?_⟩
  · have h1 := x3 i i0 hi
    have h2 := y3 j j0 hj
    rw [eq, h2] at h1
    linarith [dl X i i0 hi, dl Y j j0 hj]
  · have hi : ⟪P, Q⟫_ℝ = -1 := hc
    have := aQ.inner r0 aP
    rw [real_inner_comm, hi] at this
    have cx : cos (φ P - φ Q) = cos (π - arccos (‖P‖ * ‖Q‖)⁻¹) := by
      rw [cos_pi_sub, cθ]
      have h1 : (‖P‖ * ‖Q‖) * cos (φ P - φ Q) = -1 := by linear_combination -this
      exact mul_left_cancel₀ pq0.ne' (by rw [h1, mul_neg, mul_inv_cancel₀ pq0.ne'])
    have : π - arccos (‖P‖ * ‖Q‖)⁻¹ ≤ φ P - φ Q := by
      by_contra hh
      have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [arccos_nonneg (‖P‖ * ‖Q‖)⁻¹]) (not_le.1 hh)
      linarith
    linarith
  · rw [cθ]
    calc 1 = ‖P‖ * ‖Q‖ * (‖P‖ * ‖Q‖)⁻¹ := (mul_inv_cancel₀ pq0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul x2 y2 (norm_nonneg _) (norm_nonneg _)) i0.le

end AngularRecords
