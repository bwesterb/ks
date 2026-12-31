import ExcludedRows.Box
import ExcludedRows.Sum
import BlockedCandidates.Turn

/-!
# What the check on the square proves
-/

open MeasureTheory Set Real
open scoped InnerProductSpace ENNReal

namespace ExcludedRows

set_option maxRecDepth 100000

open TriangleRules (E)
open TwoAverages Polygon Mates SharedWinner BlockedCandidates TwentyFiveExtra
open PatternRule (dir)

/-- `t` in the interval `b`, in units of `2^-20`. -/
def InB (b : ℕ × ℕ) (t : ℝ) : Prop := (b.1 : ℝ) ≤ t * Sc ∧ t * Sc ≤ b.2

lemma Sc_val : (Sc : ℝ) = 2 ^ 20 := by unfold Sc; norm_num
lemma Sc_pos : (0:ℝ) < Sc := by rw [Sc_val]; norm_num

lemma cdiv_ge (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : a ≤ cdiv a b * b := by
    unfold cdiv
    have := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast this

lemma fdiv_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

/-- The five squared cosines of a ring of five rays, by the first two. -/
structure Ring5 (t : ℕ → ℝ) : Prop where
  mem : ∀ i < 5, 0 ≤ t i ∧ t i ≤ 1
  t2 : t 2 * (t 1 * (1 - t 0) + t 0) = t 1 * (1 - t 0)
  t3 : t 3 = (1 - t 0) * (1 - t 1)
  t4 : t 4 * (t 0 * (1 - t 1) + t 1) = t 0 * (1 - t 1)

lemma ratio_lo {a b X Y t : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) (t1 : t ≤ 1) (t0 : 0 ≤ t) (ha : X ≤ a) (hb : b ≤ Y) (b0 : 0 ≤ b) (h : t * (a + b) = a) : X / (X + Y) ≤ t := by
  rw [div_le_iff₀ (by linarith)]
  have : t * b = a * (1 - t) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb t0
  have h2 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 t1)
  linarith

lemma ratio_hi {a b X Y t : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (t1 : t ≤ 1) (t0 : 0 ≤ t) (ha : a ≤ X) (hb : Y ≤ b) (h : t * (a + b) = a) : t ≤ X / (X + Y) := by
  rw [le_div_iff₀ (by linarith)]
  have : t * b = a * (1 - t) := by linarith
  have h1 := mul_le_mul_of_nonneg_left hb t0
  have h2 := mul_le_mul_of_nonneg_right ha (sub_nonneg.2 t1)
  linarith

lemma bounds_ok {t : ℕ → ℝ} (h : Ring5 t) {d u v : ℕ} (hu : u < 2 ^ d) (hv : v < 2 ^ d) (u0 : (u : ℝ) ≤ t 0 * 2 ^ d) (u1 : t 0 * 2 ^ d ≤ u + 1)
    (v0 : (v : ℝ) ≤ t 1 * 2 ^ d) (v1 : t 1 * 2 ^ d ≤ v + 1) : ∀ i < 5, InB ((bounds d u v).getD i (0, 0)) (t i) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ d := ⟨_, rfl⟩
  have hn' : ((2:ℝ) ^ d) = n := by rw [hn]; push_cast; rfl
  rw [hn'] at u0 u1 v0 v1
  rw [← hn] at hu hv
  have n0 : 0 < n := by omega
  have N0 : (0:ℝ) < n := by exact_mod_cast n0
  have S0 := Sc_pos
  have a1 : ((n - (u + 1) : ℕ) : ℝ) = n - (u + 1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have a2 : ((n - (v + 1) : ℕ) : ℝ) = n - (v + 1) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have a3 : ((n - u : ℕ) : ℝ) = n - u := Nat.cast_sub hu.le
  have a4 : ((n - v : ℕ) : ℝ) = n - v := Nat.cast_sub hv.le
  have p1 : (0:ℝ) ≤ n - (u + 1) := by rw [← a1]; exact Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ n - (v + 1) := by rw [← a2]; exact Nat.cast_nonneg _
  have p3 : (0:ℝ) < n - u := by have : (u:ℝ) < n := by exact_mod_cast hu
                                linarith
  have p4 : (0:ℝ) < n - v := by have : (v:ℝ) < n := by exact_mod_cast hv
                                linarith
  have U0 : (0:ℝ) ≤ u := Nat.cast_nonneg u
  have V0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
  obtain ⟨m0, m0'⟩ := h.mem 0 (by norm_num)
  obtain ⟨m1, m1'⟩ := h.mem 1 (by norm_num)
  obtain ⟨m2, m2'⟩ := h.mem 2 (by norm_num)
  obtain ⟨m4, m4'⟩ := h.mem 4 (by norm_num)
  have lo : ∀ {a b : ℕ} {t : ℝ}, 0 < b → (a : ℝ) / b ≤ t → ((a * Sc / b : ℕ) : ℝ) ≤ t * Sc := fun {a b t} _ h => by
    refine (fdiv_le _ _).trans ?_
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h S0.le
  have hi : ∀ {a b : ℕ} {t : ℝ}, 0 < b → t ≤ (a : ℝ) / b → t * Sc ≤ (cdiv (a * Sc) b : ℕ) := fun {a b t} hb h => by
    refine le_trans ?_ (cdiv_ge _ hb)
    push_cast; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h S0.le
  have x0 : (n:ℝ) - (u + 1) ≤ n * (1 - t 0) := by linarith
  have x1 : (n:ℝ) * (1 - t 0) ≤ n - u := by linarith
  have y0 : (n:ℝ) - (v + 1) ≤ n * (1 - t 1) := by linarith
  have y1 : (n:ℝ) * (1 - t 1) ≤ n - v := by linarith
  have c0 : 0 ≤ 1 - t 0 := by linarith
  have c1 : 0 ≤ 1 - t 1 := by linarith
  intro i hi5
  unfold bounds InB
  simp only [← hn]
  interval_cases i
  · refine ⟨lo n0 ?_, hi n0 ?_⟩
    · rw [div_le_iff₀ N0]; exact u0
    · rw [le_div_iff₀ N0]; push_cast; exact u1
  · refine ⟨lo n0 ?_, hi n0 ?_⟩
    · rw [div_le_iff₀ N0]; exact v0
    · rw [le_div_iff₀ N0]; push_cast; exact v1
  · refine ⟨lo (by positivity) ?_, hi (by have := Nat.sub_pos_of_lt hu; positivity) ?_⟩
    · push_cast; rw [a1]
      refine ratio_lo (a := n ^ 2 * (t 1 * (1 - t 0))) (b := n ^ 2 * t 0) (by positivity) (by positivity) m2' m2 ?_ ?_ (by positivity) (by linear_combination (n:ℝ) ^ 2 * h.t2)
      · have := mul_le_mul v0 x0 p1 (by positivity); linarith
      · have := mul_le_mul_of_nonneg_right u1 N0.le; linarith
    · push_cast; rw [a3]
      refine ratio_hi (a := n ^ 2 * (t 1 * (1 - t 0))) (b := n ^ 2 * t 0) (by positivity) (by positivity) m2' m2 ?_ ?_ (by linear_combination (n:ℝ) ^ 2 * h.t2)
      · have := mul_le_mul v1 x1 (by positivity) (by positivity); linarith
      · have := mul_le_mul_of_nonneg_right u0 N0.le; linarith
  · refine ⟨lo (by positivity) ?_, hi (by positivity) ?_⟩ <;> rw [h.t3]
    · push_cast; rw [a1, a2, div_le_iff₀ (by positivity)]
      have := mul_le_mul x0 y0 p2 (by positivity); linarith
    · push_cast; rw [a3, a4, le_div_iff₀ (by positivity)]
      have := mul_le_mul x1 y1 (by positivity) (by positivity); linarith
  · refine ⟨lo (by positivity) ?_, hi (by have := Nat.sub_pos_of_lt hv; positivity) ?_⟩
    · push_cast; rw [a2]
      refine ratio_lo (a := n ^ 2 * (t 0 * (1 - t 1))) (b := n ^ 2 * t 1) (by positivity) (by positivity) m4' m4 ?_ ?_ (by positivity) (by linear_combination (n:ℝ) ^ 2 * h.t4)
      · have := mul_le_mul u0 y0 p2 (by positivity); linarith
      · have := mul_le_mul_of_nonneg_right v1 N0.le; linarith
    · push_cast; rw [a4]
      refine ratio_hi (a := n ^ 2 * (t 0 * (1 - t 1))) (b := n ^ 2 * t 1) (by positivity) (by positivity) m4' m4 ?_ ?_ (by linear_combination (n:ℝ) ^ 2 * h.t4)
      · have := mul_le_mul u1 y1 (by positivity) (by positivity); linarith
      · have := mul_le_mul_of_nonneg_right v0 N0.le; linarith

/-! ### `|1 - 2 t|` and `G` -/

lemma mlo_le {b : ℕ × ℕ} {t : ℝ} (h : InB b t) : (mlo b : ℝ) ≤ |1 - 2 * t| * Sc := by
  have S0 := Sc_pos
  obtain ⟨h1, h2⟩ := h
  unfold mlo
  rw [Nat.cast_max]
  have e : |1 - 2 * t| * Sc = |(1 - 2 * t) * Sc| := by rw [abs_mul, abs_of_pos S0]
  have s1 := le_abs_self ((1 - 2 * t) * Sc)
  have s2 := neg_le_abs ((1 - 2 * t) * Sc)
  have s3 := abs_nonneg ((1 - 2 * t) * Sc)
  have k : ∀ a b : ℕ, ((a - b : ℕ) : ℝ) = max 0 ((a:ℝ) - b) := fun a b => by
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, max_eq_left (by have : (a:ℝ) ≤ b := by exact_mod_cast h
                                                   linarith)]; simp
    · rw [Nat.cast_sub h, max_eq_right (by have : (b:ℝ) ≤ a := by exact_mod_cast h
                                           linarith)]
  rw [e, k, k]; push_cast
  refine max_le (max_le s3 ?_) (max_le s3 ?_) <;> linarith

lemma le_mhi {b : ℕ × ℕ} {t : ℝ} (h : InB b t) : |1 - 2 * t| * Sc ≤ mhi b := by
  have S0 := Sc_pos
  obtain ⟨h1, h2⟩ := h
  unfold mhi
  have k : ∀ a b : ℕ, (a:ℝ) - b ≤ ((a - b : ℕ) : ℝ) := fun a b => by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : a ≤ a - b + b)
  have k1 := k Sc (2 * b.1)
  have k2 := k (2 * b.2) Sc
  rw [Nat.cast_max, Nat.cast_max, Nat.cast_max]
  push_cast at k1 k2
  rcases abs_cases (1 - 2 * t) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · exact le_trans (by linarith) (le_max_of_le_left (le_max_left _ _))
  · exact le_trans (by linarith) (le_max_of_le_right (le_max_right _ _))

/-- `G` for the squared cosine `t`. -/
noncomputable def GG (t : ℝ) : ℝ := gF ((1 - 2 * t) ^ 2)

lemma Gl_le {b : ℕ × ℕ} {t : ℝ} (h : InB b t) : (Gl b : ℝ) ≤ GG t * Sc := by
  have S0 := Sc_pos
  have m := mlo_le h
  unfold Gl GG gF
  refine (fdiv_le _ _).trans ?_
  push_cast
  have m0 : (0:ℝ) ≤ mlo b := Nat.cast_nonneg _
  have e : ((1 - 2 * t) ^ 2 + ((1 - 2 * t) ^ 2) ^ 2 / 3) * Sc = (3 * (|1 - 2 * t| * Sc) ^ 2 * Sc ^ 2 + (|1 - 2 * t| * Sc) ^ 4) / (3 * Sc ^ 3) := by
    rw [mul_pow, mul_pow, sq_abs, show |1 - 2 * t| ^ 4 = (|1 - 2 * t| ^ 2) ^ 2 by ring, sq_abs]; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have q2 := pow_le_pow_left₀ m0 m 2
  have q4 := pow_le_pow_left₀ m0 m 4
  have := mul_le_mul_of_nonneg_right q2 (show (0:ℝ) ≤ 3 * Sc ^ 2 by positivity)
  linarith

lemma GG_nonneg (t : ℝ) : 0 ≤ GG t := by unfold GG gF; positivity

noncomputable def WW (r : Rw) (t : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range 5, max 0 ((r.sl.getD i (0, 0)).1 * GG (t i) - (r.sl.getD i (0, 0)).2)

lemma winL_le (r : Rw) {b : List (ℕ × ℕ)} {t : ℕ → ℝ} (h : ∀ i < 5, InB (b.getD i (0, 0)) (t i)) : (winL r b : ℝ) ≤ WW r t := by
  unfold winL WW
  have S0 := Sc_pos
  have e : ∀ f : ℕ → ℕ, ((List.range 5).map f).sum = ∑ i ∈ Finset.range 5, f i := fun f => by
    simp [List.range_succ, Finset.sum_range_succ, add_assoc]
  rw [e]; push_cast
  refine Finset.sum_le_sum fun i hi => ?_
  have g := Gl_le (h i (Finset.mem_range.1 hi))
  generalize r.sl.getD i (0, 0) = q
  have k : ((q.1 * Gl (b.getD i (0, 0)) / Sc : ℕ) : ℝ) ≤ q.1 * GG (t i) := by
    refine (fdiv_le _ _).trans ?_
    rw [div_le_iff₀ S0]; push_cast
    have := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg q.1 : (0:ℝ) ≤ _); linarith
  rcases le_total (q.1 * Gl (b.getD i (0, 0)) / Sc) q.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · rw [Nat.cast_sub h]; exact le_max_of_le_right (by linarith)

/-! ### The chain savings -/

lemma tk_one (A Z q : ℕ) (hA : 0 < A) : ((Z - A - (min Z (480 + q) - max A (480 - q)) : ℕ) : ℤ) = max 0 (outer ((A:ℤ) - 480) ((Z:ℤ) - 480) q) := by
  unfold outer
  rcases le_total Z (480 + q) with h1 | h1 <;> rcases le_total A (480 - q) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2]; omega
  · rw [min_eq_left h1, max_eq_left h2]; omega
  · rw [min_eq_right h1, max_eq_right h2]; omega
  · rw [min_eq_right h1, max_eq_left h2]; omega

lemma tk_two (A Z q : ℕ) (hA : 0 < A) : ((min Z (480 + q) - max A (480 - q) : ℕ) : ℤ) = max 0 (inner' ((A:ℤ) - 480) ((Z:ℤ) - 480) q) := by
  unfold inner'; omega

lemma tk_eq {g0 g1 i q q' : ℕ} (hi : i < 240) : ((tk g0 g1 i q q' : ℕ) : ℤ) = ticks g0 g1 i q q' := by
  unfold tk ticks
  have eA : endA g1 i = ((max (480 - i) (g1 + 1 + i) : ℕ) : ℤ) - 480 := by unfold endA; omega
  have eZ : endZ g0 i = ((min (480 + i) (479 + g0 - i) : ℕ) : ℤ) - 480 := by unfold endZ; omega
  have A0 : 0 < max (480 - i) (g1 + 1 + i) := by omega
  rw [eA, eZ]
  simp only
  generalize max (480 - i) (g1 + 1 + i) = A at *
  generalize min (480 + i) (479 + g0 - i) = Z at *
  rw [← tk_one A Z q A0, ← tk_two A Z q' A0]
  by_cases h : q' = 0
  · subst h; simp
  · have : Nat.beq q' 0 = false := by
      rw [Bool.eq_false_iff]; exact fun e => h (Nat.eq_of_beq_eq_true e)
    rw [this, cond_false, if_neg h]; push_cast; rfl

lemma goN_eq (g0 g1 : ℕ) : ∀ (ws : List ℕ) (rs : List (ℕ × ℕ)) (i : ℕ), i + ws.length ≤ 240 → ((goN g0 g1 i ws rs : ℕ) : ℤ) = go g0 g1 i ws rs
  | [], rs, i, _ => by simp [go, goN]
  | w :: ws, [], i, _ => by simp [go, goN]
  | w :: ws, r :: rs, i, h => by
    rw [List.length_cons] at h
    rw [go, goN]; push_cast
    rw [goN_eq g0 g1 ws rs (i + 1) (by omega), tk_eq (by omega)]

theorem lists_checked : (∀ k < 241, CL.getD k 0 ≤ lc (2 * k) ∧ uc (2 * k) ≤ CU.getD k 0) ∧ ∀ j < NB, SB.getD j 0 ≤ lc (480 - BL.getD j 0) ∧ 0 ≤ SB.getD j 0 := by decide +kernel

/-- `8 H`. -/
noncomputable def H8 (s β : ℝ) : ℝ := 4 * 10 ^ 7 * dir.real (Mark s ∩ {p | Cand p (at' (ax 1) (ax 2) β)})

lemma H8_nonneg (s β : ℝ) : 0 ≤ H8 s β := by unfold H8; positivity

/-- The step of the table for `β`. -/
lemma beta_step {j : ℕ} {n : ℤ} (hj : j < NB) {t' β : ℝ} (ht : t' * Sc ≤ n) (b1 : β ≤ π / 2) (hβ : sin β ^ 2 = t') (c3 : n * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc) :
    β ≤ ((BL.getD j 0 : ℕ) : ℝ) * hE := by
  have S0 := Sc_pos
  have hπ := pi_pos
  have p := hE_pos'
  have d := hE480
  obtain ⟨-, l2⟩ := lists_checked
  obtain ⟨q1, q2⟩ := l2 j hj
  have c3 := c3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q2 q1 2) (Int.natCast_nonneg Sc))
  have q2 := q2.trans q1
  have c3 : (n : ℝ) * 10 ^ 30 ≤ (lc (480 - BL.getD j 0) : ℝ) ^ 2 * Sc := by exact_mod_cast c3
  have q2 : (0:ℝ) ≤ lc (480 - BL.getD j 0) := by exact_mod_cast q2
  have a := lc_le (480 - BL.getD j 0)
  have a2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q2 a 2) S0.le
  rw [← sin_tick ((BL_lt hj).le : BL.getD j 0 ≤ 480)] at a2
  have k2 : ((BL.getD j 0 : ℕ) : ℝ) * hE ≤ 480 * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast ((BL_lt hj).le : BL.getD j 0 ≤ 480)) p.le
  have s0 : 0 ≤ sin (((BL.getD j 0 : ℕ) : ℝ) * hE) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have : sin β ^ 2 ≤ sin (((BL.getD j 0 : ℕ) : ℝ) * hE) ^ 2 := by
    rw [hβ]
    refine le_of_mul_le_mul_right ?_ S0
    have := ht
    rw [mul_pow] at a2
    norm_num at c3 a2 this ⊢; linarith
  have := le_of_sq_le_sq this s0
  by_contra n
  exact absurd (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [show (0:ℝ) ≤ ((BL.getD j 0 : ℕ) : ℝ) * hE by positivity]) b1 (not_le.1 n)) (not_lt.2 this)

theorem chainLow_le {y b : ℕ × ℕ} {t t' g s ε β : ℝ} (hy : InB y t) (hb : InB b t') (hf : Fold s g ε) (g0 : 0 ≤ g) (g1 : g ≤ π / 4) (hg : cos (2 * g) = |1 - 2 * t|)
    (b0 : 0 ≤ β) (b1 : β ≤ π / 2) (hβ : sin β ^ 2 = t') : (chainLow y b : ℝ) ≤ H8 s β := by
  have S0 := Sc_pos
  have hπ := pi_pos
  have p := hE_pos'
  have d := hE480
  obtain ⟨l1, -⟩ := lists_checked
  unfold chainLow
  simp only
  generalize cnt _ CL - 1 = k0
  generalize cnt _ CU = k1
  generalize cnt _ SB = j
  cases hc : ((Nat.beq k0 0 || (Nat.ble k0 240 && decide ((mhi y : ℤ) * 10 ^ 15 ≤ CL.getD k0 0 * Sc))) &&
    (Nat.ble 240 k1 || decide (CU.getD k1 0 * Sc ≤ (mlo y : ℤ) * 10 ^ 15)) && Nat.blt j 147 && decide ((b.2 : ℤ) * 10 ^ 30 ≤ SB.getD j 0 ^ 2 * Sc))
  · simpa using H8_nonneg s β
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, decide_eq_true_eq, Nat.blt_eq] at hc
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := hc
  have c0 := c0.imp Nat.eq_of_beq_eq_true id
  have k0' : k0 ≤ 240 := by rcases c0 with h | h <;> omega
  have e0 : k0 * hE ≤ g := by
    rcases c0 with h | ⟨h, c0⟩
    · rw [h]; simpa using g0
    have c0 := c0.trans (mul_le_mul_of_nonneg_right (l1 k0 (by omega)).1 (Int.natCast_nonneg Sc))
    have c0 : (mhi y : ℝ) * 10 ^ 15 ≤ lc (2 * k0) * Sc := by exact_mod_cast c0
    have a := lc_le (2 * k0)
    have a' := mul_le_mul_of_nonneg_right a S0.le
    have m := le_mhi hy
    have : cos (2 * g) ≤ cos (2 * (k0 * hE)) := by
      rw [hg]
      have e : Cc (2 * k0) = cos (2 * (k0 * hE)) := by unfold Cc; push_cast; congr 1; ring
      rw [← e]
      refine le_of_mul_le_mul_right ?_ S0
      norm_num at c0 a' m ⊢; linarith
    by_contra n
    have n := not_le.1 n
    have k2 : (k0:ℝ) * hE ≤ 240 * hE := mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.le
    exact absurd (cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith : 2 * g < 2 * (k0 * hE))) (not_lt.2 this)
  have e1 : g ≤ ((min k1 240 : ℕ) : ℝ) * hE := by
    rcases Nat.lt_or_ge k1 240 with h | h
    swap
    · rw [min_eq_right h]; push_cast; linarith
    rw [min_eq_left h.le]
    rcases c1 with c1 | c1
    · omega
    have c1 := (mul_le_mul_of_nonneg_right (l1 k1 (by omega)).2 (Int.natCast_nonneg Sc)).trans c1
    have c1 : (uc (2 * k1) : ℝ) * Sc ≤ (mlo y : ℝ) * 10 ^ 15 := by exact_mod_cast c1
    have a := le_uc (2 * k1)
    have a' := mul_le_mul_of_nonneg_right a S0.le
    have m := mlo_le hy
    have : cos (2 * (k1 * hE)) ≤ cos (2 * g) := by
      rw [hg]
      have e : Cc (2 * k1) = cos (2 * (k1 * hE)) := by unfold Cc; push_cast; congr 1; ring
      rw [← e]
      refine le_of_mul_le_mul_right ?_ S0
      norm_num at c1 a' m ⊢; linarith
    by_contra n
    have n := not_le.1 n
    exact absurd (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith : 2 * (k1 * hE) < 2 * g)) (not_lt.2 this)
  have e2 : β ≤ ((BL.getD j 0 : ℕ) : ℝ) * hE := beta_step c2 (by exact_mod_cast hb.2) b1 hβ c3
  have low := mark_low c2 b0 e2 hf e0 e1 k0'
  rw [cond_true]
  refine (fdiv_le _ _).trans (le_trans (le_of_eq ?_) low)
  have w : Wd.length ≤ 240 := by decide +kernel
  have : ((goN k0 (min k1 240) 0 Wd (Rows.getD j []) : ℕ) : ℝ) = (Hs (Rows.getD j []) k0 (min k1 240) : ℝ) := by
    unfold Hs; rw [← goN_eq k0 (min k1 240) Wd (Rows.getD j []) 0 (by omega)]; push_cast; rfl
  push_cast; rw [this]; ring

/-! ### The whole square -/

section
variable {t : ℕ → ℝ} (ht : Ring5 t) {ch : List (ℕ × ℕ)} (hc5 : ∀ c ∈ ch, c.1 < 5 ∧ c.2 < 5) {h : ℕ × ℕ → ℝ}
  (hh : ∀ c ∈ ch, ∀ y b, InB y (t c.1) → InB b (t c.2) → (chainLow y b : ℝ) ≤ h c) {r : Rw} {hl : ℝ} (hl0 : 0 ≤ hl)
  (hlf : r.lf = true → ∀ b, InB b (t 0) → (2 * leafLow b : ℝ) ≤ hl)
include ht hc5 hh hl0 hlf

lemma fails_sound {d u v : ℕ} (H : fails ch r d u v = true) (hu : u < 2 ^ d) (hv : v < 2 ^ d) (u0 : (u : ℝ) ≤ t 0 * 2 ^ d) (u1 : t 0 * 2 ^ d ≤ u + 1)
    (v0 : (v : ℝ) ≤ t 1 * 2 ^ d) (v1 : t 1 * 2 ^ d ≤ v + 1) : (r.R1 : ℝ) < WW r t ∨ (r.R2 : ℝ) < 17 * WW r t + (ch.map h).sum + hl := by
  have b := bounds_ok ht hu hv u0 u1 v0 v1
  have w := winL_le r b
  simp only [fails, Bool.or_eq_true, Nat.blt_eq] at H
  rcases H with H | H
  · left; exact lt_of_lt_of_le (by exact_mod_cast H) w
  · right
    have s : (((ch.map fun c => chainLow ((bounds d u v).getD c.1 (0, 0)) ((bounds d u v).getD c.2 (0, 0))).sum : ℕ) : ℝ) ≤ (ch.map h).sum := by
      rw [Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum fun c hc => hh c hc _ _ (b _ (hc5 c hc).1) (b _ (hc5 c hc).2)
    have l : (((bif r.lf then 2 * leafLow ((bounds d u v).getD 0 (0, 0)) else 0 : ℕ)) : ℝ) ≤ hl := by
      cases e : r.lf
      · simpa using hl0
      · have := hlf e _ (b 0 (by norm_num)); simpa using this
    have H : (r.R2 : ℝ) < 17 * (winL r (bounds d u v) : ℝ) + (((ch.map fun c => chainLow ((bounds d u v).getD c.1 (0, 0)) ((bounds d u v).getD c.2 (0, 0))).sum : ℕ) : ℝ) +
        ((bif r.lf then 2 * leafLow ((bounds d u v).getD 0 (0, 0)) else 0 : ℕ) : ℝ) := by
      exact_mod_cast H
    linarith

lemma run_sound : ∀ (f d u v : ℕ), run ch r f d u v = true → u < 2 ^ d → v < 2 ^ d → (u : ℝ) ≤ t 0 * 2 ^ d → t 0 * 2 ^ d ≤ u + 1 →
    (v : ℝ) ≤ t 1 * 2 ^ d → t 1 * 2 ^ d ≤ v + 1 → (r.R1 : ℝ) < WW r t ∨ (r.R2 : ℝ) < 17 * WW r t + (ch.map h).sum + hl
  | 0, d, u, v, H, hu, hv, u0, u1, v0, v1 => fails_sound ht hc5 hh hl0 hlf H hu hv u0 u1 v0 v1
  | f + 1, d, u, v, H, hu, hv, u0, u1, v0, v1 => by
    rw [run, Bool.or_eq_true] at H
    rcases H with H | H
    · exact fails_sound ht hc5 hh hl0 hlf H hu hv u0 u1 v0 v1
    simp only [Bool.and_eq_true] at H
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
    have e : ∀ X : ℝ, X * 2 ^ (d + 1) = 2 * (X * 2 ^ d) := fun X => by ring
    have e' : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rcases le_total (t 0 * 2 ^ d) (u + 1 / 2) with a | a <;> rcases le_total (t 1 * 2 ^ d) (v + 1 / 2) with b | b
    · exact run_sound f _ _ _ h1 (by omega) (by omega) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith)
    · exact run_sound f _ _ _ h2 (by omega) (by omega) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith)
    · exact run_sound f _ _ _ h3 (by omega) (by omega) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith)
    · exact run_sound f _ _ _ h4 (by omega) (by omega) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith) (by rw [e]; push_cast; linarith)

theorem run_square {f : ℕ} (H : run ch r f 0 0 0 = true) : (r.R1 : ℝ) < WW r t ∨ (r.R2 : ℝ) < 17 * WW r t + (ch.map h).sum + hl := by
  have a := ht.mem 0 (by norm_num); have b := ht.mem 1 (by norm_num)
  exact run_sound ht hc5 hh hl0 hlf f 0 0 0 H (by norm_num) (by norm_num) (by simpa using a.1) (by simpa using a.2) (by simpa using b.1) (by simpa using b.2)
end

end ExcludedRows
