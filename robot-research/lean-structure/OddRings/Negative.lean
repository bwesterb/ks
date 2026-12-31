import OddRings.Move

/-!
# Negative product: at least 270 degrees

Induction on the length.  A ring of least total turn exists (compactness).  A diagonal 0 gives three rays orthogonal two by two; a turn 0
removes two rays; otherwise the least ring is regular (`Move.lean`, `Regular.lean`).
-/

open scoped InnerProductSpace
open TriangleRules (E)
open BowTies Finset Real

namespace OddRings
variable {m : ℕ} {s : ℕ → E}

lemma sum_even (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (2 * n), f i = ∑ j ∈ range n, f (2 * j) + ∑ j ∈ range n, f (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun j => f (2 * j)), sum_range_succ (fun j => f (2 * j + 1))]; ring

section remove
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s : ℕ → F}

/-- **A turn 0 at the last but one pivot**: two rays can be removed, or the ring costs at least 270 degrees. -/
lemma remove (p : ℕ) (h : Seq (2 * p + 3) s) (hp : 1 ≤ p) (h0 : W s (2 * p + 1) = 0) (hP : ∏ i ∈ range (2 * p + 3), D s i ≤ 0) :
    3 * π / 2 ≤ ∑ i ∈ range (2 * p + 3), W s i ∨
      ∃ s' : ℕ → F, Seq (2 * p + 1) s' ∧ ∏ i ∈ range (2 * p + 1), D s' i ≤ 0 ∧ ∑ i ∈ range (2 * p + 1), W s' i ≤ ∑ i ∈ range (2 * p + 3), W s i := by
  have e3 : s (2 * p + 3) = s 0 := by have := h.per 0; rwa [zero_add] at this
  have e4 : s (2 * p + 4) = s 1 := by have := h.per 1; rwa [show 1 + (2 * p + 3) = 2 * p + 4 by ring] at this
  obtain ⟨c, hc, ec⟩ := eq_of_om_zero (h.unit _) (h.unit _) h0
  rw [show 2 * p + 1 + 2 = 2 * p + 3 by ring, e3] at ec
  have cc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have ec' : s (2 * p + 1) = c • s 0 := by rw [ec, smul_smul, cc, one_smul]
  have o0 : ⟪s (2 * p), s 0⟫_ℝ = 0 := by rw [ec, real_inner_smul_right, h.orth]; ring
  have tri := om_triangle (h.unit (2 * p)) (h.unit (2 * p + 2)) (h.unit 1)
  have w1 : W s (2 * p) = om (s (2 * p)) (s (2 * p + 2)) := rfl
  have w2 : W s (2 * p + 2) = om (s (2 * p + 2)) (s 1) := by rw [W, show 2 * p + 2 + 2 = 2 * p + 4 by ring, e4]
  have S : ∑ i ∈ range (2 * p + 3), W s i = ∑ i ∈ range (2 * p), W s i + W s (2 * p) + W s (2 * p + 2) := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, h0]; ring
  by_cases big : π / 2 ≤ om (s (2 * p)) (s (2 * p + 2)) + om (s (2 * p + 2)) (s 1)
  · left
    have a := h.path 0 p (by omega)
    have b := h.path 1 p (by omega)
    rw [zero_add, om_comm, om_orth o0] at a
    rw [show 1 + 2 * p = 2 * p + 1 by ring, om_same hc ec', om_comm, om_orth (h.orth 0)] at b
    have e1 : ∑ j ∈ range p, W s (0 + 2 * j) = ∑ j ∈ range p, W s (2 * j) := sum_congr rfl fun j _ => by congr 1; ring
    have e2 : ∑ j ∈ range p, W s (1 + 2 * j) = ∑ j ∈ range p, W s (2 * j + 1) := sum_congr rfl fun j _ => by congr 1; ring
    rw [S, sum_even, w1, w2, ← e1, ← e2]; linarith
  · right
    push Not at big
    have sg := sign_triangle (h.unit (2 * p)) (h.unit (2 * p + 2)) (h.unit 1) big
    let s' : ℕ → F := fun i => s (i % (2 * p + 1))
    have ss : ∀ i, i < 2 * p + 1 → s' i = s i := fun i hi => by simp only [s']; rw [Nat.mod_eq_of_lt hi]
    have s0 : s' (2 * p + 1) = s 0 := by simp only [s']; rw [Nat.mod_self]
    have s1 : s' (2 * p + 2) = s 1 := by simp only [s']; rw [show 2 * p + 2 = 1 + (2 * p + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have Dd : ∀ i ∈ range (2 * q + 1), D s' i = D s i := fun i hi => by
      have := mem_range.1 hi
      simp only [D]; rw [ss i (by omega), ss (i + 2) (by omega)]
    have D1 : D s' (2 * q + 1) = c * D s (2 * q + 1) := by
      simp only [D]; rw [ss _ (by omega), show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, s0, ec, real_inner_smul_right]
    have D2 : D s' (2 * q + 1 + 1) = ⟪s (2 * (q + 1)), s 1⟫_ℝ := by
      simp only [D]; rw [ss _ (by omega), show 2 * q + 1 + 1 + 2 = 2 * (q + 1) + 2 by ring, s1]; rfl
    refine ⟨s', ⟨fun i => by simp only [s', Nat.add_mod_right], fun i => h.unit _, fun i => ?_⟩, ?_, ?_⟩
    · have lt := Nat.mod_lt i (show 0 < 2 * (q + 1) + 1 by omega)
      have e1 : (i + 1) % (2 * (q + 1) + 1) = (i % (2 * (q + 1) + 1) + 1) % (2 * (q + 1) + 1) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * (q + 1) + 1 by omega)]
      simp only [s']; rw [e1]
      generalize i % (2 * (q + 1) + 1) = j at *
      rcases Nat.lt_or_ge (j + 1) (2 * (q + 1) + 1) with k | k
      · rw [Nat.mod_eq_of_lt k]; exact h.orth j
      · rw [show j = 2 * (q + 1) by omega, Nat.mod_self]; exact o0
    · rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ, prod_congr rfl Dd, D1, D2]
      rw [show 2 * (q + 1) + 3 = 2 * q + 1 + 1 + 1 + 1 + 1 by ring, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ] at hP
      have a1 : D s (2 * q + 1 + 1 + 1) = c := by
        simp only [D]; rw [show 2 * q + 1 + 1 + 1 = 2 * (q + 1) + 1 by ring, e3, ec', real_inner_smul_left, real_inner_self_eq_norm_sq, h.unit]; ring
      have a2 : D s (2 * q + 1 + 1 + 1 + 1) = ⟪s (2 * (q + 1) + 2), s 1⟫_ℝ := by
        simp only [D]; rw [show 2 * q + 1 + 1 + 1 + 1 + 2 = 2 * (q + 1) + 4 by ring, e4]; rfl
      have a3 : D s (2 * q + 1 + 1) = ⟪s (2 * (q + 1)), s (2 * (q + 1) + 2)⟫_ℝ := rfl
      rw [a1, a2, a3] at hP
      generalize ∏ i ∈ range (2 * q + 1), D s i = P at *
      generalize D s (2 * q + 1) = d at *
      generalize ⟪s (2 * (q + 1)), s (2 * (q + 1) + 2)⟫_ℝ = x at *
      generalize ⟪s (2 * (q + 1) + 2), s 1⟫_ℝ = y at *
      generalize ⟪s (2 * (q + 1)), s 1⟫_ℝ = z at *
      by_contra k; push Not at k
      have xy : x * y ≠ 0 := fun e => by rw [e, zero_mul] at sg; exact lt_irrefl _ sg
      have : 0 < P * (c * d) * z * (x * y) ^ 2 := by positivity
      have k2 : P * d * x * c * y * (x * y * z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP sg.le
      nlinarith
    · have W1 : ∀ i ∈ range (2 * (q + 1)), W s' i = W s i := fun i hi => by
        have hi := mem_range.1 hi
        rcases Nat.lt_or_ge i (2 * q + 1) with k | k
        · simp only [W]; rw [ss i (by omega), ss (i + 2) (by omega)]
        · obtain rfl : i = 2 * q + 1 := by omega
          simp only [W]; rw [ss _ (by omega), show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, s0]; exact (om_same hc ec').symm
      have W2 : W s' (2 * (q + 1)) = om (s (2 * (q + 1))) (s 1) := by simp only [W]; rw [ss _ (by omega), s1]
      rw [S, sum_range_succ, sum_congr rfl W1, W2, w1, w2]; linarith

end remove

/-! ### A least ring exists -/

lemma isCompact_rings (m : ℕ) : IsCompact {s : ℕ → E | Seq m s ∧ ∏ i ∈ range m, D s i ≤ 0} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : ℕ => isCompact_closedBall (0:E) 1) ?_ fun s hs => ?_
  · have : {s : ℕ → E | Seq m s ∧ ∏ i ∈ range m, D s i ≤ 0} =
        ((⋂ i, {s : ℕ → E | s (i + m) = s i}) ∩ (⋂ i, {s : ℕ → E | ‖s i‖ = 1}) ∩ (⋂ i, {s : ℕ → E | ⟪s i, s (i + 1)⟫_ℝ = 0})) ∩
          {s : ℕ → E | ∏ i ∈ range m, ⟪s i, s (i + 2)⟫_ℝ ≤ 0} := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨⟨h.1.per, h.1.unit⟩, h.1.orth⟩, h.2⟩, fun h => ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩⟩
    rw [this]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_le (by fun_prop) (by fun_prop)
  · simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, mem_closedBall_zero_iff]
    exact fun i => (hs.1.unit i).le

lemma exists_least (h : Seq m s) (hP : ∏ i ∈ range m, D s i ≤ 0) :
    ∃ s₀ : ℕ → E, Seq m s₀ ∧ ∏ i ∈ range m, D s₀ i ≤ 0 ∧ ∀ s' : ℕ → E, Seq m s' → ∏ i ∈ range m, D s' i ≤ 0 → ∑ i ∈ range m, W s₀ i ≤ ∑ i ∈ range m, W s' i := by
  have c : Continuous fun s : ℕ → E => ∑ i ∈ range m, W s i := by unfold W om; fun_prop
  obtain ⟨s₀, h₀, k⟩ := (isCompact_rings m).exists_isMinOn ⟨s, h, hP⟩ c.continuousOn
  exact ⟨s₀, h₀.1, h₀.2, fun s' a b => k ⟨a, b⟩⟩

/-- **Product at most 0: the total turn is at least 270 degrees.** -/
theorem negative_bound : ∀ (n : ℕ) {s : ℕ → E}, Seq (2 * n + 1) s → ∏ i ∈ range (2 * n + 1), D s i ≤ 0 →
    3 * π / 2 ≤ ∑ i ∈ range (2 * n + 1), W s i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hP
    obtain ⟨r, hr, rP, least⟩ := exists_least hs hP
    refine le_trans ?_ (least s hs hP)
    have odd : Odd (2 * n + 1) := ⟨n, rfl⟩
    by_cases h0 : ∃ i, D r i = 0
    · obtain ⟨i, hi⟩ := h0; exact three_orth hr odd hi
    push Not at h0
    have n2 : 2 ≤ n := by
      obtain ⟨k, hk, k1⟩ := hr.pos odd
      by_contra q
      obtain rfl : n = 1 := by omega
      apply h0 0
      have a := hr.orth 2
      have b : r (2 + 1) = r 0 := hr.per 0
      rw [b] at a
      change ⟪r 0, r 2⟫_ℝ = 0
      rw [real_inner_comm]; exact a
    by_cases h1 : ∃ i, W r i = 0
    · obtain ⟨i, hi⟩ := h1
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      have hr' := hr.shift (i + 2)
      have z : W (fun j => r (j + (i + 2))) (2 * p + 1) = 0 := by
        rw [W_shift, show 2 * p + 1 + (i + 2) = i + (2 * (p + 1) + 1) by ring, hr.W_per]; exact hi
      have z2 : ∏ j ∈ range (2 * (p + 1) + 1), D (fun j => r (j + (i + 2))) j ≤ 0 := by
        simp only [D_shift]; rw [prod_shift hr.D_per]; exact rP
      have z3 : ∑ j ∈ range (2 * (p + 1) + 1), W (fun j => r (j + (i + 2))) j = ∑ j ∈ range (2 * (p + 1) + 1), W r j := by
        simp only [W_shift]; rw [sum_shift hr.W_per]
      rw [← z3]
      rcases remove p hr' (by omega) z z2 with k | ⟨s', a, b, c⟩
      · exact k
      · exact (ih p (by omega) a b).trans c
    push Not at h1
    have L : Least (2 * n + 1) r := by
      refine ⟨hr, lt_of_le_of_ne rP ?_, least⟩
      exact prod_ne_zero_iff.2 fun i _ => h0 i
    refine (L.bound odd (by omega) fun i hi => h1 i ?_).le
    have := hr.sq_add i
    rw [hi] at this
    rw [W_eq, arccos_eq_zero, ← one_le_sq_iff₀ (abs_nonneg _), sq_abs]; linarith

/-- **Product negative and no turn 0: more than 270 degrees.** -/
theorem negative_strict {n : ℕ} {s : ℕ → E} (hs : Seq (2 * n + 1) s) (hP : ∏ i ∈ range (2 * n + 1), D s i < 0) (hW : ∀ i, W s i ≠ 0) :
    3 * π / 2 < ∑ i ∈ range (2 * n + 1), W s i := by
  have odd : Odd (2 * n + 1) := ⟨n, rfl⟩
  refine lt_of_le_of_ne (negative_bound n hs hP.le) fun e => ?_
  have L : Least (2 * n + 1) s := ⟨hs, hP, fun s' a b => by rw [← e]; exact negative_bound n a b⟩
  have n2 : 2 ≤ n := by
    obtain ⟨k, hk, k1⟩ := hs.pos odd
    by_contra q
    obtain rfl : n = 1 := by omega
    apply L.ne (by norm_num) 0
    have a := hs.orth 2
    have b : s (2 + 1) = s 0 := hs.per 0
    rw [b] at a
    change ⟪s 0, s 2⟫_ℝ = 0
    rw [real_inner_comm]; exact a
  refine absurd e (L.bound odd (by omega) fun i hi => hW i ?_).ne
  have := hs.sq_add i
  rw [hi] at this
  rw [W_eq, arccos_eq_zero, ← one_le_sq_iff₀ (abs_nonneg _), sq_abs]; linarith

end OddRings
