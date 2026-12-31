import AngularRecords.Share

/-!
# Paths of projections and their marks (056an, section 2; section 3, last paragraph)

`Path A r n f`: projections `r = f 0 → f 1 → … → f n` onto long options, each strictly shorter than the one before.  `lift f k` is the real angle of `f k`
along the path, and `recs s f n` are the places of the new strict maxima (`s = 1`) or minima (`s = -1`) of that angle: the marks of the text.
-/

open scoped InnerProductSpace
open Real OneFullTriple AngularRecords

set_option linter.unusedSectionVars false

namespace OddFive

/-- A path of projections from `r` onto options of `A`, with strictly decreasing lengths. -/
structure Path (A : Finset ℂ) (r : ℂ) (n : ℕ) (f : ℕ → ℂ) : Prop where
  root : f 0 = r
  step : ∀ k < n, Step (f k) (f (k + 1))
  mem : ∀ k, 0 < k → k ≤ n → f k ∈ A
  lt : ∀ k < n, ‖f (k + 1)‖ < ‖f k‖

/-- The turn at the place `k`. -/
noncomputable def turn (f : ℕ → ℂ) (k : ℕ) : ℝ := Complex.arg (f (k + 1) / f k)

/-- The lifted angle. -/
noncomputable def lift (f : ℕ → ℂ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, turn f i

open Classical in
/-- **The marks** of sign `s`. -/
noncomputable def recs (s : ℝ) (f : ℕ → ℂ) (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun k => ∀ j < k, s * lift f j < s * lift f k

variable {A A' : Finset ℂ} {r w y B : ℂ} {n m i b k : ℕ} {f g : ℕ → ℂ} {s : ℝ}

theorem step_lt (h : Step y w) (ne : w ≠ y) : ‖w‖ < ‖y‖ := by
  refine lt_of_le_of_ne h.norm_le fun e => ne ?_
  have : ‖w - y‖ ^ 2 = 0 := by rw [norm_sub_sq_real, real_inner_comm, h, e]; ring
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this

theorem Path.anti (h : Path A r n f) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : ‖f j‖ < ‖f i‖ := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := h.lt j (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
    · exact this.trans (ih h' (by omega))
    · exact this

theorem Path.inj (h : Path A r n f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (e : f i = f j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · have := h.anti h' hj; rw [e] at this; exact absurd this (lt_irrefl _)
  · exact h'
  · have := h.anti h' hi; rw [e] at this; exact absurd this (lt_irrefl _)

theorem Path.nil (A : Finset ℂ) (r : ℂ) : Path A r 0 fun _ => r :=
  ⟨rfl, fun k h => absurd h (by omega), fun k h h' => absurd h (by omega), fun k h => absurd h (by omega)⟩

theorem Path.take (h : Path A r n f) (hm : m ≤ n) : Path A r m f :=
  ⟨h.root, fun k hk => h.step k (by omega), fun k h1 h2 => h.mem k h1 (by omega), fun k hk => h.lt k (by omega)⟩

theorem Path.sub (h : Path A r n f) (hs : ∀ k, 0 < k → k ≤ n → f k ∈ A') : Path A' r n f := ⟨h.root, h.step, hs, h.lt⟩

/-- The rest of a path does not return to its first vertex. -/
theorem Path.drop (h : Path A r n f) (hi : i ≤ n) : Path (A.erase (f i)) (f i) (n - i) fun k => f (i + k) :=
  ⟨rfl, fun k hk => h.step (i + k) (by omega), fun k h1 h2 => Finset.mem_erase.2
    ⟨fun e => by have := h.inj (by omega) hi e; omega, h.mem _ (by omega) (by omega)⟩, fun k hk => h.lt (i + k) (by omega)⟩

theorem Path.snoc (h : Path A r n f) (hw : w ∈ A) (st : Step (f n) w) (ne : w ≠ f n) : Path A r (n + 1) fun k => if k ≤ n then f k else w := by
  refine ⟨by simp [h.root], fun k hk => ?_, fun k h1 h2 => ?_, fun k hk => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · simp only [show k ≤ n by omega, show k + 1 ≤ n by omega, ite_true]; exact h.step k h'
    · simpa using st
  · by_cases h' : k ≤ n
    · simp only [h', ite_true]; exact h.mem k h1 h'
    · simp only [h', ite_false]; exact hw
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
    · simp only [show k ≤ n by omega, show k + 1 ≤ n by omega, ite_true]; exact h.lt k h'
    · simpa using step_lt st ne

theorem Path.len_le (h : Path A r n f) : n ≤ A.card := by
  have := Finset.card_le_card_of_injOn (s := Finset.Icc 1 n) (t := A) f (fun k hk => h.mem k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
    fun i hi j hj e => h.inj (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hj).2 e
  rwa [Nat.card_Icc, Nat.add_sub_cancel] at this

theorem Path.ne_zero (h : Path A r n f) (hA : Long A) (r0 : r ≠ 0) (hk : k ≤ n) : f k ≠ 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · rw [h.root]; exact r0
  · exact fun e => hA.zero (e ▸ h.mem k k0 hk)

theorem path_of_lay : ∀ n w, Lay A r n w → ∃ m f, Path A r m f ∧ f m = w := by
  intro n
  induction n with
  | zero => rintro w rfl; exact ⟨0, _, Path.nil A _, rfl⟩
  | succ n ih =>
    rintro w ⟨hw, u, hu, st⟩
    obtain ⟨m, f, h, rfl⟩ := ih u hu
    by_cases e : w = f m
    · exact ⟨m, f, h, e.symm⟩
    · exact ⟨m + 1, _, h.snoc hw st e, by simp⟩

/-- **A prevented slope has two paths to a conflict.** -/
theorem exists_paths (hA : Long A) (h : Blocks A r) : ∃ n f m g, Path A r n f ∧ Path A r m g ∧ Conflict (f n) (g m) := by
  obtain ⟨P, Q, n, m, hP, hQ, hc⟩ := exists_conflict hA h
  obtain ⟨n', f, h1, rfl⟩ := path_of_lay _ _ hP
  obtain ⟨m', g, h2, rfl⟩ := path_of_lay _ _ hQ
  exact ⟨n', f, m', g, h1, h2, hc⟩

/-- The converse. -/
theorem blocks_of_paths (hA : Long A) (h : Path A r n f) (h' : Path A r m g) (hc : Conflict (f n) (g m)) : Blocks A r := by
  intro c cf cr
  by_contra hh
  push Not at hh
  have key : ∀ {n f}, Path A r n f → ∀ k ≤ n, f k ∈ c := by
    intro n f h k
    induction k with
    | zero => intro _; rw [h.root]; exact cr
    | succ k ih =>
      intro hk
      by_contra hn
      have m := h.mem (k + 1) (by omega) hk
      exact cf _ (ih (by omega)) _ (hh _ m hn) ((step_iff fun e => hA.zero (e ▸ m)).1 (h.step k (by omega)))
  exact cf _ (key h n le_rfl) _ (key h' m le_rfl) hc

/-- **The direct way**: if `B` is projected directly from the root, every path can be changed so that `B`, if it occurs, comes first. -/
theorem Path.shortcut (h : Path A r n f) (hB : Step r B) :
    ∃ m g, Path A r m g ∧ g m = f n ∧ ∀ k, 0 < k → k ≤ m → g k = B → k = 1 := by
  by_cases ex : ∃ k, 0 < k ∧ k ≤ n ∧ f k = B
  · obtain ⟨k, k0, kn, rfl⟩ := ex
    have P : Path A r (n - k + 1) fun i => if i = 0 then r else f (k + (i - 1)) := by
      refine ⟨by simp, fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
      · rcases Nat.eq_zero_or_pos i with rfl | i0
        · simpa using hB
        · simp only [show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, ite_false]
          rw [show k + (i + 1 - 1) = k + (i - 1) + 1 by omega]; exact h.step _ (by omega)
      · simp only [show i ≠ 0 by omega, ite_false]; exact h.mem _ (by omega) (by omega)
      · rcases Nat.eq_zero_or_pos i with rfl | i0
        · have := h.anti k0 kn; rw [h.root] at this; simpa using this
        · simp only [show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, ite_false]
          rw [show k + (i + 1 - 1) = k + (i - 1) + 1 by omega]; exact h.lt _ (by omega)
    refine ⟨_, _, P, ?_, fun i i0 hi e => ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; congr 1; omega
    · simp only [show i ≠ 0 by omega, ite_false] at e
      have := h.inj (by omega) kn e; omega
  · exact ⟨n, f, h, rfl, fun k h1 h2 e => absurd ⟨k, h1, h2, e⟩ ex⟩

/-! ### Angles -/

theorem lift_succ (f : ℕ → ℂ) (k : ℕ) : lift f (k + 1) = lift f k + turn f k := Finset.sum_range_succ _ _

theorem Path.at_lift (h : Path A r n f) (hA : Long A) (r0 : r ≠ 0) : ∀ k ≤ n, At r (lift f k) (f k) := by
  intro k
  induction k with
  | zero => intro _; rw [h.root, lift, Finset.sum_range_zero]; exact At.self r0
  | succ k ih =>
    intro hk
    rw [lift_succ]
    exact (ih (by omega)).trans (h.ne_zero hA r0 (by omega)) (at_arg (h.ne_zero hA r0 (by omega)))

theorem recs_succ (s : ℝ) (f : ℕ → ℂ) (n : ℕ) : recs s f n ⊆ recs s f (n + 1) := by
  classical
  intro k hk
  simp only [recs, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
  exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩

/-- **The records of a path**: their improvements are turns below a right angle; they add up to at least the largest lifted angle, and the product of
their cosines is at least the quotient of the lengths. -/
theorem Path.turns (h : Path A r n f) (hA : Long A) (r0 : r ≠ 0) (hs : s = 1 ∨ s = -1) :
    ∃ σ, (∀ j ≤ n, s * lift f j ≤ σ) ∧ (∃ j ≤ n, s * lift f j = σ) ∧ Turns (recs s f n).card σ (‖f n‖ / ‖r‖) := by
  classical
  have nr := norm_pos_iff.2 r0
  suffices ∀ k ≤ n, ∃ σ, (∀ j ≤ k, s * lift f j ≤ σ) ∧ (∃ j ≤ k, s * lift f j = σ) ∧ Turns (recs s f k).card σ (‖f k‖ / ‖r‖) from this n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, fun j hj => ?_, ⟨0, le_rfl, by simp [lift]⟩, ⟨[], by simp, by simp, by simp, ?_⟩⟩
    · obtain rfl : j = 0 := by omega
      simp [lift]
    · rw [h.root, div_self nr.ne']; simp
  | succ k ih =>
    intro hk
    obtain ⟨σ, h1, ⟨j0, hj0, e0⟩, h3⟩ := ih (by omega)
    have n0 := h.ne_zero hA r0 (k := k) (by omega)
    have n1 := h.ne_zero hA r0 (k := k + 1) hk
    obtain ⟨t1, t2⟩ := step_turn n0 n1 (h.step k (by omega))
    change |turn f k| < π / 2 at t1
    change ‖f (k + 1)‖ = ‖f k‖ * cos (turn f k) at t2
    have st1 : |s * turn f k| < π / 2 := by
      rcases hs with rfl | rfl
      · rwa [one_mul]
      · rwa [neg_one_mul, abs_neg]
    have cs : cos (s * turn f k) = cos (turn f k) := by
      rcases hs with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, cos_neg]
    have b1 := abs_lt.1 st1
    have sf : s * lift f (k + 1) = s * lift f k + s * turn f k := by rw [lift_succ]; ring
    have hk' := h1 k le_rfl
    by_cases new : σ < s * lift f (k + 1)
    · refine ⟨s * lift f (k + 1), fun j hj => ?_, ⟨k + 1, le_rfl, rfl⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h' | rfl
        · exact (h1 j (by omega)).trans new.le
        · exact le_rfl
      · have c1 : (recs s f k).card + 1 ≤ (recs s f (k + 1)).card := by
          have a : k + 1 ∉ recs s f k := fun h => by simp [recs] at h
          rw [← Finset.card_insert_of_notMem a]
          refine Finset.card_le_card (Finset.insert_subset ?_ (recs_succ s f k))
          simp only [recs, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, le_rfl⟩, fun j hj => (h1 j (by omega)).trans_lt new⟩
        have d0 : 0 ≤ s * lift f (k + 1) - σ := by linarith
        have d1 : s * lift f (k + 1) - σ ≤ s * turn f k := by linarith
        have d2 : s * lift f (k + 1) - σ < π / 2 := by linarith
        have c0 : 0 ≤ cos (s * lift f (k + 1) - σ) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], d2.le⟩
        refine (h3.add (Turns.one d0 d2) c0).mono c1 (by linarith) ?_
        have cc : cos (turn f k) ≤ cos (s * lift f (k + 1) - σ) := by
          rw [← cs]; exact cos_le_cos_of_nonneg_of_le_pi d0 (by linarith [pi_pos]) d1
        rw [t2, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left cc (by positivity)
    · refine ⟨σ, fun j hj => ?_, ⟨j0, by omega, e0⟩, h3.mono (Finset.card_le_card (recs_succ s f k)) le_rfl ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hj) with h' | rfl
        · exact h1 j (by omega)
        · exact not_lt.1 new
      · exact div_le_div_of_nonneg_right (h.lt k (by omega)).le nr.le

/-- **One path** (the text's (3)): the ordinary angle `θ` between the root and the end is covered by the marks of one sign. -/
theorem Path.angle (h : Path A r n f) (hA : Long A) (r0 : r ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ θ, 0 ≤ θ ∧ θ ≤ π ∧ ⟪r, f n⟫_ℝ = ‖r‖ * ‖f n‖ * cos θ ∧ Turns (recs s f n).card θ (‖f n‖ / ‖r‖) := by
  have hi := (At.self r0).inner r0 (h.at_lift hA r0 n le_rfl)
  rw [sub_zero] at hi
  have le : arccos (cos (lift f n)) ≤ |lift f n| := by
    rcases le_total |lift f n| π with h | h
    · rw [← cos_abs, arccos_cos (abs_nonneg _) h]
    · exact (arccos_le_pi _).trans h
  have ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |lift f n| = s * lift f n := by
    rcases le_total 0 (lift f n) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, neg_one_mul]⟩
  obtain ⟨s, hs, e⟩ := ex
  obtain ⟨σ, h1, -, h3⟩ := h.turns hA r0 hs
  refine ⟨s, hs, arccos (cos (lift f n)), arccos_nonneg _, arccos_le_pi _, ?_, h3.mono le_rfl ((le.trans e.le).trans (h1 n le_rfl)) le_rfl⟩
  rw [cos_arccos (neg_one_le_cos _) (cos_le_one _)]; exact hi

/-- **Two paths to a conflict** (the text's (2)): `m` marks, of the two signs on the two paths, give `h(r) ≤ z_m`; here for every `b ≥ m`. -/
theorem overlap_le_marks (hA : Long A) (r0 : r ≠ 0) (h : Path A r n f) (h' : Path A r m g) (hc : Conflict (f n) (g m)) (hl : lift g m ≤ lift f n)
    (hb : (recs 1 f n).card + (recs (-1) g m).card ≤ b) : 2 ≤ b ∧ overlap r ≤ bound b := by
  obtain ⟨σ, h1, -, h3⟩ := h.turns hA r0 (Or.inl rfl)
  obtain ⟨σ', h1', -, h3'⟩ := h'.turns hA r0 (Or.inr rfl)
  have x1 := h1 n le_rfl
  have x2 := h1' m le_rfl
  have nr := norm_pos_iff.2 r0
  have nP := norm_pos_iff.2 (h.ne_zero hA r0 le_rfl)
  have nQ := norm_pos_iff.2 (h'.ne_zero hA r0 le_rfl)
  have pq := hc.one_le
  have pq0 : 0 < ‖f n‖ * ‖g m‖ := by positivity
  have i1 : (‖f n‖ * ‖g m‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pq
  have i0 : 0 < (‖f n‖ * ‖g m‖)⁻¹ := inv_pos.2 pq0
  have cθ : cos (arccos (‖f n‖ * ‖g m‖)⁻¹) = (‖f n‖ * ‖g m‖)⁻¹ := cos_arccos (by linarith) i1
  have sum : π - arccos (‖f n‖ * ‖g m‖)⁻¹ ≤ lift f n - lift g m := by
    have hi : ⟪f n, g m⟫_ℝ = -1 := hc
    have := (h'.at_lift hA r0 m le_rfl).inner r0 (h.at_lift hA r0 n le_rfl)
    rw [real_inner_comm, hi] at this
    have cx : cos (lift f n - lift g m) = cos (π - arccos (‖f n‖ * ‖g m‖)⁻¹) := by
      rw [cos_pi_sub, cθ]
      have h1 : (‖f n‖ * ‖g m‖) * cos (lift f n - lift g m) = -1 := by linear_combination -this
      exact mul_left_cancel₀ pq0.ne' (by rw [h1, mul_neg, mul_inv_cancel₀ pq0.ne'])
    by_contra hh
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [arccos_nonneg (‖f n‖ * ‖g m‖)⁻¹]) (not_le.1 hh)
    linarith
  have T := ((h3.add h3' (by positivity)).add (Turns.one (arccos_nonneg _) (arccos_lt_pi_div_two.2 i0)) (by rw [cθ]; exact i0.le)).mono
    (n' := b + 1) (σ' := π) (ρ' := (‖r‖ ^ 2)⁻¹) (by omega) (by linarith) (by rw [cθ]; exact le_of_eq (by field_simp))
  have q0 := sq_pos r0
  obtain ⟨-, h1, h2⟩ := T.fits (M := ‖r‖ ^ 2) pi_pos (inv_pos.2 q0) (mul_inv_cancel₀ q0.ne').ge
  have m2 : 2 ≤ b := by
    by_contra hh
    have : ((b + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : b + 1 ≤ 2)
    exact absurd h1 (not_lt.2 (div_le_div_of_nonneg_left pi_pos.le (by positivity) this))
  refine ⟨m2, (overlap_le_iff (p_pos m2) r r0).2 ?_⟩
  rw [inv_le_iff_one_le_mul₀ q0, mul_comm]
  have e : OneFullTriple.p b = cos (π / ((b + 1 : ℕ) : ℝ)) ^ (b + 1) := by unfold OneFullTriple.p; push_cast; rfl
  rw [e]; exact h2

/-! ### Everything is marked -/

/-- The determinant of two slopes: positive if the turn from `u` to `w` is positive. -/
def cr (u w : ℂ) : ℝ := u.re * w.im - u.im * w.re

theorem cr_turn (u0 : r ≠ 0) (h : 0 < s * Complex.arg (w / r)) (hs : s = 1 ∨ s = -1) (w0 : w ≠ 0) (st : Step r w) : 0 < s * cr r w := by
  have a := at_arg (w := w) u0
  obtain ⟨t1, -⟩ := step_turn u0 w0 st
  have q := norm_sq_eq r
  have nr := norm_pos_iff.2 u0
  have nw := norm_pos_iff.2 w0
  have e : cr r w = ‖r‖ * ‖w‖ * sin (Complex.arg (w / r)) := by
    unfold cr
    rw [a.re, a.im]
    field_simp
    linear_combination -(sin (Complex.arg (w / r))) * q
  have b := abs_lt.1 t1
  have p := pi_pos
  rw [e]
  rcases hs with rfl | rfl
  · rw [one_mul] at h ⊢
    exact mul_pos (mul_pos nr nw) (sin_pos_of_pos_of_lt_pi h (by linarith))
  · have : sin (Complex.arg (w / r)) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg (mul_pos nr nw) this
    linarith

/-- If every vertex of a path is marked with the sign `s`, every step turns strictly in that direction. -/
theorem Path.all_turn (h : Path A r n f) (hA : Long A) (r0 : r ≠ 0) (hs : s = 1 ∨ s = -1) (hn : n ≤ (recs s f n).card) (hk : k < n) :
    0 < s * cr (f k) (f (k + 1)) := by
  classical
  have e : recs s f n = Finset.Icc 1 n := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [Nat.card_Icc]; simpa using hn)
  have m : k + 1 ∈ recs s f n := by rw [e]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have := (Finset.mem_filter.1 m).2 k (by omega)
  rw [lift_succ, mul_add] at this
  exact cr_turn (h.ne_zero hA r0 (by omega)) (show 0 < s * turn f k by linarith) hs (h.ne_zero hA r0 (by omega)) (h.step k hk)

/-- **What is left of the paths**: every option `T ∈ A` is projected from the root or from another option of the same arm (`σ` is the direction of the arm),
and this step turns strictly in the direction of the arm.  `B` is projected from the root. -/
def Swept (A : Finset ℂ) (r B : ℂ) : Prop := ∃ σ : ℂ → ℝ, ∀ T ∈ A, ∃ y, (y = r ∨ (y ∈ A ∧ σ y = σ T)) ∧ Step y T ∧ 0 < σ T * cr y T ∧ (T = B → y = r)

/-- **All options are needed** (section 3, last paragraph): `A` has at most `b + 1` options, and `b` pairs are not enough for the root.  Then on any two paths to a conflict every option of
`A` is marked, no option is on both, and every step turns strictly in the direction of its arm. -/
theorem swept_of_conflict (hA : Long A) (r0 : r ≠ 0) (cA : A.card ≤ b + 1) (hb : bound b < overlap r) (h : Path A r n f) (h' : Path A r m g) (hc : Conflict (f n) (g m))
    (fB : ∀ k, 0 < k → k ≤ n → f k = B → k = 1) (gB : ∀ k, 0 < k → k ≤ m → g k = B → k = 1) : A.card = b + 1 ∧ Swept A r B := by
  classical
  wlog hl : lift g m ≤ lift f n generalizing n m f g with H
  · exact H h' h hc.symm gB fB (le_of_not_ge hl)
  -- no common vertex
  have dis : ∀ i j, 0 < i → i ≤ n → 0 < j → j ≤ m → f i ≠ g j := by
    intro i j i0 hi j0 hj e
    have p1 := h.drop hi
    have p2 := h'.drop hj
    rw [← e] at p2
    have bl := blocks_of_paths (hA.mono (Finset.erase_subset _ _)) p1 p2 (by simpa [show i + (n - i) = n by omega, show j + (m - j) = m by omega] using hc)
    have le := OneFullTriple.overlap_le (hA.mono (Finset.erase_subset _ _)).zero bl (b := b) (by rw [Finset.card_erase_of_mem (h.mem i i0 hi)]; omega)
    have lt := h.anti i0 hi
    rw [h.root] at lt
    have : overlap r ≤ overlap (f i) := by
      unfold overlap
      exact inv_anti₀ (by positivity) (by nlinarith [norm_nonneg (f i)])
    linarith
  -- counting
  set F := (Finset.Icc 1 n).image f
  set G := (Finset.Icc 1 m).image g
  have cF : F.card = n := by
    rw [Finset.card_image_of_injOn fun i hi j hj e => h.inj (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hj).2 e, Nat.card_Icc]; omega
  have cG : G.card = m := by
    rw [Finset.card_image_of_injOn fun i hi j hj e => h'.inj (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hj).2 e, Nat.card_Icc]; omega
  have mF : ∀ w, w ∈ F ↔ ∃ k, 0 < k ∧ k ≤ n ∧ f k = w := fun w => by simp [F, Nat.succ_le_iff, and_assoc]
  have mG : ∀ w, w ∈ G ↔ ∃ k, 0 < k ∧ k ≤ m ∧ g k = w := fun w => by simp [G, Nat.succ_le_iff, and_assoc]
  have dFG : Disjoint F G := Finset.disjoint_left.2 fun w hF hG => by
    obtain ⟨i, i0, hi, e⟩ := (mF w).1 hF
    obtain ⟨j, j0, hj, e'⟩ := (mG w).1 hG
    exact dis i j i0 hi j0 hj (e.trans e'.symm)
  have sub : F ∪ G ⊆ A := by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨i, i0, hi, rfl⟩ := (mF w).1 hw; exact h.mem i i0 hi
    · obtain ⟨i, i0, hi, rfl⟩ := (mG w).1 hw; exact h'.mem i i0 hi
  have c1 := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dFG, cF, cG] at c1
  have r1 : (recs 1 f n).card ≤ n := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have r2 : (recs (-1) g m).card ≤ m := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have big : b + 1 ≤ (recs 1 f n).card + (recs (-1) g m).card := by
    by_contra hh
    have := (overlap_le_marks hA r0 h h' hc hl (b := b) (by omega)).2
    linarith
  have eq : F ∪ G = A := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_union_of_disjoint dFG, cF, cG]; omega)
  refine ⟨by omega, fun T => if T ∈ F then 1 else -1, fun T hT => ?_⟩
  rcases Finset.mem_union.1 (eq ▸ hT) with hw | hw
  · obtain ⟨i, i0, hi, rfl⟩ := (mF T).1 hw
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine ⟨f k, ?_, h.step k (by omega), ?_, fun e => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | k0
      · exact Or.inl h.root
      · right
        have : f k ∈ F := (mF _).2 ⟨k, k0, by omega, rfl⟩
        exact ⟨sub (Finset.mem_union_left _ this), by simp only [this, hw, ite_true]⟩
    · simp only [hw, ite_true]; exact h.all_turn hA r0 (Or.inl rfl) (by omega) (by omega)
    · obtain rfl : k = 0 := by have := fB _ i0 hi e; omega
      exact h.root
  · have hw' : T ∉ F := fun h => Finset.disjoint_left.1 dFG h hw
    obtain ⟨i, i0, hi, rfl⟩ := (mG T).1 hw
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    refine ⟨g k, ?_, h'.step k (by omega), ?_, fun e => ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | k0
      · exact Or.inl h'.root
      · right
        have a : g k ∈ G := (mG _).2 ⟨k, k0, by omega, rfl⟩
        have : g k ∉ F := fun h => Finset.disjoint_left.1 dFG h a
        exact ⟨sub (Finset.mem_union_right _ a), by simp only [this, hw', ite_false]⟩
    · simp only [hw', ite_false]; exact h'.all_turn hA r0 (Or.inr rfl) (by omega) (by omega)
    · obtain rfl : k = 0 := by have := gB _ i0 hi e; omega
      exact h'.root

/-- The same for one path all of whose vertices are marked with one sign and which ends outside `A`, after all options of `A`. -/
theorem swept_of_path {Z : ℂ} (hA : Long (insert Z A)) (ZA : Z ∉ A) (r0 : r ≠ 0) (h : Path (insert Z A) r n f) (hZ : f n = Z) (n0 : 0 < n) (hs : s = 1 ∨ s = -1)
    (hc : A.card + 1 ≤ (recs s f n).card) (BA : B ∉ A) : Swept A r B := by
  classical
  have r1 : (recs s f n).card ≤ n := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  have ln := h.len_le
  rw [Finset.card_insert_of_notMem ZA] at ln
  have im : (Finset.Icc 1 n).image f = insert Z A := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      exact h.mem i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
    · rw [Finset.card_image_of_injOn fun i hi j hj e => h.inj (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hj).2 e, Nat.card_Icc, Finset.card_insert_of_notMem ZA]; omega
  refine ⟨fun _ => s, fun T hT => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (im ▸ Finset.mem_insert_of_mem hT : T ∈ (Finset.Icc 1 n).image f)
  obtain ⟨i0, hi⟩ := Finset.mem_Icc.1 hi
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  refine ⟨f k, ?_, h.step k (by omega), h.all_turn (s := s) hA r0 hs (by omega) (by omega), fun e => absurd (e ▸ hT) BA⟩
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · exact Or.inl h.root
  · refine Or.inr ⟨(Finset.mem_insert.1 (h.mem k k0 (by omega))).resolve_left fun e => ?_, rfl⟩
    have := h.inj (i := k) (j := n) (by omega) le_rfl (e.trans hZ.symm); omega

end OddFive
