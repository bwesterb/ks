import HorizontalCentres.Main

/-! # Directed records of a projection chain (091t, section 1) -/

open Real
open HorizontalCentres

namespace SeventeenPairs

theorem cos_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : cos x ≤ exp (-(x ^ 2 / 2)) := by
  have anti : AntitoneOn (fun x : ℝ => cos x * exp (x ^ 2 / 2)) (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have d : HasDerivAt (fun x : ℝ => cos x * exp (x ^ 2 / 2)) (-sin y * exp (y ^ 2 / 2) + cos y * (exp (y ^ 2 / 2) * y)) y := by
      refine (hasDerivAt_cos y).mul ?_
      have := ((hasDerivAt_pow 2 y).div_const 2).exp
      convert this using 2; simp
    rw [d.deriv]
    have c := cos_pos_of_mem_Ioo (x := y) ⟨by linarith [hy.1, pi_pos], hy.2⟩
    have t := lt_tan hy.1 hy.2
    rw [tan_eq_sin_div_cos, lt_div_iff₀ c] at t
    have e := exp_pos (y ^ 2 / 2)
    nlinarith
  have := anti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [cos_zero, one_mul] at this
  norm_num at this
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact this

/-- `cos(s/n)ⁿ ≤ exp(-s²/(2n))`. -/
theorem q_le_exp {n : ℕ} (hn : 0 < n) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ n * (π / 2)) : q n s ≤ exp (-(s ^ 2 / (2 * n))) := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have h1 : s / n ≤ π / 2 := by rw [div_le_iff₀ n0]; linarith
  have h0 := div_nonneg s0 n0.le
  have c0 : 0 ≤ cos (s / n) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  refine (pow_le_pow_left₀ c0 (cos_le_exp h0 h1) n).trans (le_of_eq ?_)
  rw [← exp_nat_mul]; congr 1; field_simp

theorem q_lt_one {n : ℕ} (hn : 0 < n) {s : ℝ} (s0 : 0 < s) (s1 : s ≤ n * (π / 2)) : q n s < 1 := by
  refine (q_le_exp hn s0.le s1).trans_lt ?_
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  rw [exp_lt_one_iff]; have : 0 < s ^ 2 / (2 * n) := by positivity
  linarith

/-- **A projection chain from a root to its partner**, cut off when it has turned through `π`: angles `t`, lengths `ρ`; the intermediate slopes are leaves. -/
structure Track (R : ℝ) (N : ℕ) (t ρ : ℕ → ℝ) (leaf : ℝ → ℝ → Prop) : Prop where
  t0 : t 0 = 0
  r0 : ρ 0 = R
  tN : t N = π
  rN : 1 / R ≤ ρ N
  lt : ∀ k < N, t k < π
  turn : ∀ k < N, |t (k + 1) - t k| ≤ π / 2
  pos : ∀ k ≤ N, 0 < ρ k
  step : ∀ k < N, ρ (k + 1) ≤ ρ k * cos (t (k + 1) - t k)
  leaf : ∀ k, 0 < k → k < N → leaf (t k) (ρ k)

/-- Strict new maxima of the angle. -/
def New (t : ℕ → ℝ) (k : ℕ) : Prop := ∀ j < k, t j < t k

open Classical in
/-- The number of new maxima after `a` up to `b`. -/
noncomputable def cnt (t : ℕ → ℝ) (a b : ℕ) : ℕ := ((Finset.Ioc a b).filter (New t)).card

variable {R : ℝ} {N : ℕ} {t ρ : ℕ → ℝ} {leaf : ℝ → ℝ → Prop}

theorem Track.newN (T : Track R N t ρ leaf) : New t N := fun j hj => by rw [T.tN]; exact T.lt j hj
theorem new0 : New t 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem cnt_succ_new {a k : ℕ} (h : a ≤ k) (n : New t (k + 1)) : cnt t a (k + 1) = cnt t a k + 1 := by
  classical
  unfold cnt
  rw [show Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) by ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.filter_insert, if_pos n, Finset.card_insert_of_notMem (by simp)]

theorem cnt_succ_old {a k : ℕ} (h : a ≤ k) (n : ¬New t (k + 1)) : cnt t a (k + 1) = cnt t a k := by
  classical
  unfold cnt
  rw [show Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) by ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.filter_insert, if_neg n]

/-- **The loss of length along the records**: between two records (or ends) the length falls at least by the factor `q n s`, `s` the difference of the angles, `n` the number of gaps. -/
theorem Track.loss (T : Track R N t ρ leaf) {a b : ℕ} (ab : a ≤ b) (bN : b ≤ N) (ha : New t a) (hb : New t b) :
    t b - t a ≤ cnt t a b * (π / 2) ∧ ρ b ≤ ρ a * q (cnt t a b) (t b - t a) := by
  have pp := pi_pos
  have inv : ∀ k, a ≤ k → k ≤ N → ∃ Θ, (∀ j ≤ k, t j ≤ Θ) ∧ (∃ j ≤ k, t j = Θ) ∧ t a ≤ Θ ∧ Θ - t a ≤ cnt t a k * (π / 2) ∧ ρ k ≤ ρ a * q (cnt t a k) (Θ - t a) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      refine ⟨t a, fun j hj => ?_, ⟨a, le_rfl, rfl⟩, le_rfl, by rw [sub_self]; positivity, by simp [cnt, q]⟩
      rcases hj.eq_or_lt with rfl | h
      exacts [le_rfl, (ha j h).le]
    | succ k hk ih =>
      intro kN
      obtain ⟨Θ, h1, ⟨j, jk, e⟩, h2, h3, h4⟩ := ih (by omega)
      have st := T.step k (by omega)
      have ρa := T.pos a (by omega)
      have ρk := T.pos k (by omega)
      obtain ⟨q0, q1⟩ := q_le_one (sub_nonneg.2 h2) h3
      by_cases n : New t (k + 1)
      · have up : Θ < t (k + 1) := by rw [← e]; exact n j (by omega)
        rw [cnt_succ_new hk n]
        have tk := h1 k le_rfl
        have tu := T.turn k (by omega)
        rw [abs_of_nonneg (by linarith)] at tu
        have c : cos (t (k + 1) - t k) ≤ cos (t (k + 1) - Θ) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
        have c0 : 0 ≤ cos (t (k + 1) - Θ) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        have tt := HorizontalCentres.turn (sub_nonneg.2 h2) h3 (t := t (k + 1) - Θ) (by linarith) (by linarith)
        rw [show Θ - t a + (t (k + 1) - Θ) = t (k + 1) - t a by ring] at tt
        refine ⟨t (k + 1), fun i hi => ?_, ⟨_, le_rfl, rfl⟩, by linarith, by push_cast; linarith, ?_⟩
        · rcases hi.eq_or_lt with rfl | h
          exacts [le_rfl, (n i h).le]
        · calc ρ (k + 1) ≤ ρ k * cos (t (k + 1) - Θ) := st.trans (mul_le_mul_of_nonneg_left c ρk.le)
            _ ≤ (ρ a * q (cnt t a k) (Θ - t a)) * cos (t (k + 1) - Θ) := mul_le_mul_of_nonneg_right h4 c0
            _ = ρ a * (q (cnt t a k) (Θ - t a) * cos (t (k + 1) - Θ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left tt ρa.le
      · rw [cnt_succ_old hk n]
        have low : t (k + 1) ≤ Θ := by
          unfold New at n; push Not at n
          obtain ⟨i, hi, hle⟩ := n
          exact hle.trans (h1 i (by omega))
        refine ⟨Θ, fun i hi => ?_, ⟨j, by omega, e⟩, h2, h3, (st.trans (mul_le_of_le_one_right ρk.le (cos_le_one _))).trans h4⟩
        rcases hi.eq_or_lt with rfl | h
        exacts [low, h1 i (by omega)]
  obtain ⟨Θ, h1, ⟨j, jb, e⟩, -, h3, h4⟩ := inv b ab bN
  have : Θ = t b := le_antisymm (by rw [← e]; rcases jb.eq_or_lt with rfl | h; exacts [le_rfl, (hb j h).le]) (h1 b le_rfl)
  rw [this] at h3 h4
  exact ⟨h3, h4⟩

theorem cnt_pos {a b : ℕ} (ab : a < b) (hb : New t b) : 0 < cnt t a b := by
  classical
  exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨ab, le_rfl⟩, hb⟩⟩

/-- Lengths strictly decrease through the records. -/
theorem Track.anti (T : Track R N t ρ leaf) {a b : ℕ} (ab : a < b) (bN : b ≤ N) (ha : New t a) (hb : New t b) : ρ b < ρ a := by
  obtain ⟨h1, h2⟩ := T.loss ab.le bN ha hb
  have := q_lt_one (cnt_pos ab hb) (sub_pos.2 (hb a ab)) h1
  have p := T.pos a (by omega)
  nlinarith

/-- The loss as an exponential. -/
theorem Track.loss_exp (T : Track R N t ρ leaf) {a b : ℕ} (ab : a < b) (bN : b ≤ N) (ha : New t a) (hb : New t b) : ρ b ≤ ρ a * exp (-((t b - t a) ^ 2 / (2 * cnt t a b))) := by
  obtain ⟨h1, h2⟩ := T.loss ab.le bN ha hb
  exact h2.trans (mul_le_mul_of_nonneg_left (q_le_exp (cnt_pos ab hb) (sub_nonneg.2 (hb a ab).le) h1) (T.pos a (by omega)).le)

open Classical in
/-- The records. -/
noncomputable def recs (t : ℕ → ℝ) (N : ℕ) : Finset ℕ := (Finset.Ioo 0 N).filter (New t)

theorem mem_rec {k : ℕ} : k ∈ recs t N ↔ (0 < k ∧ k < N) ∧ New t k := by
  classical
  unfold recs; rw [Finset.mem_filter, Finset.mem_Ioo]

theorem Track.cnt_all (T : Track R N t ρ leaf) : cnt t 0 N = (recs t N).card + 1 := by
  classical
  have N0 : 0 < N := Nat.pos_of_ne_zero fun h => by have := T.tN; rw [h, T.t0] at this; exact pi_pos.ne this
  unfold cnt recs
  rw [show Finset.Ioc 0 N = insert N (Finset.Ioo 0 N) by ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega, Finset.filter_insert, if_pos T.newN, Finset.card_insert_of_notMem (by simp)]

theorem Track.cnt_up (T : Track R N t ρ leaf) {a : ℕ} (ha : a < N) : cnt t a N = ((recs t N).filter (a < ·)).card + 1 := by
  classical
  unfold cnt recs
  rw [show Finset.Ioc a N = insert N (Finset.Ioo a N) by ext x; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega, Finset.filter_insert, if_pos T.newN, Finset.card_insert_of_notMem (by simp)]
  congr 2; ext x; simp only [Finset.mem_filter, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, h2⟩, h3⟩, h1⟩
  · rintro ⟨⟨⟨_, h2⟩, h3⟩, h1⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem cnt_between {a b : ℕ} (hb : b < N) : cnt t a b = ((recs t N).filter fun k => a < k ∧ k ≤ b).card := by
  classical
  unfold cnt recs
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨by omega, by omega⟩, h3⟩, h1, h2⟩
  · rintro ⟨⟨⟨_, _⟩, h3⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- **(1) of 091t**: `1/R² ≤ cos(π/(m+1))^(m+1)` for `m` records, and `m ≥ 1`. -/
theorem Track.height (T : Track R N t ρ leaf) (R0 : 0 < R) : 1 ≤ (recs t N).card ∧ 1 / R ^ 2 ≤ q ((recs t N).card + 1) π := by
  obtain ⟨h1, h2⟩ := T.loss (Nat.zero_le N) le_rfl new0 T.newN
  rw [T.cnt_all, T.tN, T.t0, sub_zero] at h1 h2
  rw [T.r0] at h2
  constructor
  · by_contra h
    have : (recs t N).card = 0 := by omega
    rw [this] at h1; push_cast at h1; linarith [pi_pos]
  · have := T.rN.trans h2
    rw [div_le_iff₀ R0] at this
    rw [div_le_iff₀ (by positivity)]; linarith

end SeventeenPairs
