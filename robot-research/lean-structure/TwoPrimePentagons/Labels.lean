import TwoPrimePentagons.Rows

/-!
# The labels `A`, `D`, `B`, `C`, `W` (math-model 110f, sections 1 and 2)
-/

open PrimeClearing

namespace TwoPrimePentagons

theorem o_zero {q : ℕ} (hq : q.Prime) {m n : ℤ} (hm : ¬(q : ℤ) ∣ m) (hn : ¬(q : ℤ) ∣ n) : o q (m / n : ℚ) = 0 := by
  have := o_val hq 0 hm hn; simpa using this

theorem quarter_orders {t : ℚ} (h : Quarter t) : Pos (o 3 t) (o 3 (1 - t)) (o 5 t) (o 5 (1 - t)) 0 := by
  have a : o 3 (1 / 4) = 0 := by have := o_zero p3 (m := 1) (n := 4) (by decide) (by decide); simpa using this
  have b : o 3 (1 / 2) = 0 := by have := o_zero p3 (m := 1) (n := 2) (by decide) (by decide); simpa using this
  have c : o 3 (3 / 4) = 1 := by
    have := o_val p3 1 (m := 1) (n := 4) (by decide) (by decide)
    rw [show ((3 : ℕ) : ℚ) ^ 1 * (((1 : ℤ) : ℚ) / ((4 : ℤ) : ℚ)) = 3 / 4 by norm_num] at this; simpa using this
  have a' : o 5 (1 / 4) = 0 := by have := o_zero p5 (m := 1) (n := 4) (by decide) (by decide); simpa using this
  have b' : o 5 (1 / 2) = 0 := by have := o_zero p5 (m := 1) (n := 2) (by decide) (by decide); simpa using this
  have c' : o 5 (3 / 4) = 0 := by have := o_zero p5 (m := 3) (n := 4) (by decide) (by decide); simpa using this
  left
  rcases h with rfl | rfl | rfl
  · rw [show (1 - 1 / 4 : ℚ) = 3 / 4 by norm_num, a, c, a', c']; decide
  · rw [show (1 - 1 / 2 : ℚ) = 1 / 2 by norm_num, b, b']; decide
  · rw [show (1 - 3 / 4 : ℚ) = 1 / 4 by norm_num, a, c, a', c']; decide

/-- If the basic solution is one modulo `q`, only the power itself can come close to one. -/
theorem other_of {p q : ℤ} (hq : Prime q) (q3 : 3 ≤ q) (pq : ¬q ∣ p) {d α β : ℤ} (d0 : 0 < d) {k : ℕ} (h1 : q ∣ p ^ k - α) (h2 : q ∣ d * β) {u v : ℤ} (un : u ^ 2 + d * v ^ 2 = 1) (h : q ∣ p ^ k - (u * α - d * v * β)) : u = 1 ∧ v = 0 := by
  have a : q ∣ p ^ k * (1 - u) := by
    rw [show p ^ k * (1 - u) = p ^ k - (u * α - d * v * β) - u * (p ^ k - α) - v * (d * β) by ring]
    exact dvd_sub (dvd_sub h (h1.mul_left _)) (h2.mul_left _)
  have b : q ∣ 1 - u := (hq.dvd_or_dvd a).resolve_left fun k => pq (hq.dvd_of_dvd_pow k)
  have v0 : 0 ≤ d * v ^ 2 := by positivity
  have u1 : u ≤ 1 := by nlinarith
  have u2 : -1 ≤ u := by nlinarith
  have u' : u = 1 := by
    by_contra n
    have := Int.le_of_dvd (by omega) b; omega
  refine ⟨u', ?_⟩
  have : d * v ^ 2 = 0 := by rw [u'] at un; linarith
  rcases mul_eq_zero.1 this with e | e
  · omega
  · exact pow_eq_zero_iff two_ne_zero |>.1 e

theorem modA (k : ℕ) : (3 : ℤ) ∣ 5 ^ k - (pw 1 (-4) 3 k).1 ∧ (3 : ℤ) ∣ 1 * (pw 1 (-4) 3 k).2 := by
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    exact ⟨⟨5 * x + 3 * (pw 1 (-4) 3 k).1 + (pw 1 (-4) 3 k).2, by simp only [pw]; rw [pow_succ]; linear_combination 5 * hx⟩, ⟨-4 * y + (pw 1 (-4) 3 k).1, by simp only [pw]; linear_combination -4 * hy⟩⟩

theorem modD (k : ℕ) : (3 : ℤ) ∣ 5 ^ k - (pw 6 (-1) 2 k).1 ∧ (3 : ℤ) ∣ 6 * (pw 6 (-1) 2 k).2 := by
  refine ⟨?_, ⟨2 * (pw 6 (-1) 2 k).2, by ring⟩⟩
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨5 * x + 2 * (pw 6 (-1) 2 k).1 + 4 * (pw 6 (-1) 2 k).2, by simp only [pw]; rw [pow_succ]; linear_combination 5 * hx⟩

theorem modB (k : ℕ) : (5 : ℤ) ∣ 3 ^ k - (pw 5 (-2) 1 k).1 ∧ (5 : ℤ) ∣ 5 * (pw 5 (-2) 1 k).2 := by
  refine ⟨?_, dvd_mul_right _ _⟩
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨3 * x + (pw 5 (-2) 1 k).1 + (pw 5 (-2) 1 k).2, by simp only [pw]; rw [pow_succ]; linear_combination 3 * hx⟩

theorem modC (m : ℕ) : (5 : ℤ) ∣ 3 ^ (3 * m) - (pw 2 1 2 (3 * m)).1 ∧ (5 : ℤ) ∣ 2 * (pw 2 1 2 (3 * m)).2 := by
  induction m with
  | zero => simp [pw]
  | succ m ih =>
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    refine ⟨⟨27 * x + 10 * (pw 2 1 2 (3 * m)).1 - 4 * (pw 2 1 2 (3 * m)).2, ?_⟩, ⟨-23 * y - 4 * (pw 2 1 2 (3 * m)).1, ?_⟩⟩
    · simp only [pw]; rw [pow_succ, pow_succ, pow_succ]; linear_combination 27 * hx
    · simp only [pw]; linear_combination (-23) * hy

/-- Three steps of the basic solution of `C`. -/
theorem cubeC (m : ℕ) : pw 2 1 2 (3 * m) = pw 2 (-23) (-10) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]; simp only [pw]; rw [ih]; ext <;> simp only <;> ring

theorem awayC {k : ℕ} (hk : ¬3 ∣ k) : ¬(5 : ℤ) ∣ 3 ^ k - (pw 2 1 2 k).1 ∧ ¬(5 : ℤ) ∣ 3 ^ k + (pw 2 1 2 k).1 := by
  have h5 : Prime (5 : ℤ) := Nat.prime_iff_prime_int.1 p5
  have n3 : ∀ j : ℕ, ¬(5 : ℤ) ∣ 3 ^ j := fun j h => by have := h5.dvd_of_dvd_pow h; omega
  have cop : ∀ (c : ℤ) (j : ℕ), ¬(5 : ℤ) ∣ c → ¬(5 : ℤ) ∣ c * 3 ^ j := fun c j hc h => (h5.dvd_or_dvd h).elim hc (n3 j)
  obtain ⟨m, hm⟩ : ∃ m, k = 3 * m + 1 ∨ k = 3 * m + 2 := ⟨k / 3, by omega⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := modC m
  rcases hm with rfl | rfl
  · constructor
    · intro h
      refine cop 2 (3 * m) (by decide) ?_
      obtain ⟨z, hz⟩ := h; simp only [pw] at hz; rw [pow_succ] at hz
      exact ⟨z - x - 2 * y, by linear_combination hz - hx - 2 * hy⟩
    · intro h
      refine cop 4 (3 * m) (by decide) ?_
      obtain ⟨z, hz⟩ := h; simp only [pw] at hz; rw [pow_succ] at hz
      exact ⟨z + x + 2 * y, by linear_combination hz + hx + 2 * hy⟩
  · constructor
    · intro h
      refine cop 16 (3 * m) (by decide) ?_
      obtain ⟨z, hz⟩ := h; simp only [pw] at hz; rw [pow_succ, pow_succ] at hz
      exact ⟨z + 7 * x - 4 * y, by linear_combination hz + 7 * hx - 4 * hy⟩
    · intro h
      refine cop 2 (3 * m) (by decide) ?_
      obtain ⟨z, hz⟩ := h; simp only [pw] at hz; rw [pow_succ, pow_succ] at hz
      exact ⟨z - 7 * x + 4 * y, by linear_combination hz - 7 * hx + 4 * hy⟩

/-- The hypotheses on one position: `t` is in the unit interval, `t (1 - t)` is `d` times a square, and the trace is integral away from `p`. -/
structure Turn' (d : ℤ) (p : ℕ) (t : ℚ) : Prop where
  pos : 0 < t
  lt : t < 1
  sq : ∃ s : ℚ, t * (1 - t) = d * s ^ 2
  away : ∀ r : ℕ, r.Prime → r ≠ p → At r (4 * t)

theorem th3 {x : ℚ} (n : ℤ) (m : ℤ) (hn : ¬((3 : ℕ) : ℤ) ∣ n) (hm : ¬((3 : ℕ) : ℤ) ∣ m) (h : x = 3 * (n / m)) : padicNorm 3 x = ((3 : ℕ) : ℚ)⁻¹ := by
  haveI := Fact.mk p3
  rw [h, padicNorm.mul, padicNorm.div, (padicNorm.int_eq_one_iff (p := 3) n).2 hn, (padicNorm.int_eq_one_iff (p := 3) m).2 hm]
  have := padicNorm.padicNorm_p_of_prime (p := 3); push_cast at this ⊢; rw [this]; norm_num

theorem o_three {k : ℕ} (h : (k : ℤ) = 3) : o 3 (k : ℚ) = 1 := by
  have : k = 3 := by exact_mod_cast h
  subst this
  have := o_val p3 1 (m := 1) (n := 1) (by decide) (by decide)
  rw [show ((3 : ℕ) : ℚ) ^ 1 * (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) = ((3 : ℕ) : ℚ) by norm_num] at this; simpa using this

/-- **The row of `A`.** -/
theorem rowA {t : ℚ} (h : Turn' 1 5 t) : ∃ k : ℕ, Pos (o 3 t) (o 3 (1 - t)) (o 5 t) (o 5 (1 - t)) k ∧ (k = 0 ∧ Quarter t ∨ 0 < k ∧ Value 1 (5 : ℕ) (-4) 3 k t) := by
  obtain ⟨s, hs⟩ := h.sq
  rcases shape p5 (by decide) (by decide) h.pos h.lt hs h.away with q | ⟨k, a, b, k0, ab, na, ta⟩
  · exact ⟨0, quarter_orders q, Or.inl ⟨rfl, q⟩⟩
  have L := lifted (p := 5) (q := 3) (d := 1) (a0 := -4) (b0 := 3) (by decide) p3 (by decide) (by decide) (by norm_num) (Or.inl rfl) (c := 2) (by decide) (m := 2) (n := 5) (by decide) (by decide) (by norm_num)
    (fun _ => th3 (-1) 5 (by decide) (by decide) (by norm_num)) k0
  obtain ⟨v, e1, e2, e3, e4⟩ := orders (d := 1) (a0 := -4) (b0 := 3) p5 p3 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) 2 h.pos h.lt k0 ab na ta fun u v un hv => by
    obtain ⟨rfl, rfl⟩ := other_of (Nat.prime_iff_prime_int.1 p3) (by decide) (by decide) (by decide) (by exact_mod_cast (modA k).1) (by exact_mod_cast (modA k).2) un hv
    rw [show (1 : ℤ) * (pw 1 (-4) 3 k).1 - 1 * 0 * (pw 1 (-4) 3 k).2 = (pw 1 (-4) 3 k).1 by ring]; exact L
  have O := ord_nat p3 (by decide) k0
  have O3 := fun e => o_three (k := k) e
  refine ⟨k, Or.inr (Or.inr ⟨by exact_mod_cast k0, e1, e2, e3, ?_, ⟨o 3 k, O, ?_⟩, fun e => ?_⟩), Or.inr ⟨k0, v⟩⟩
  · unfold Ord at O; push_cast at e4; omega
  · unfold Ord at O; push_cast at e4; omega
  · have := O3 e; push_cast at e4; omega

/-- **The row of `D`.** -/
theorem rowD {t : ℚ} (h : Turn' 6 5 t) : ∃ k : ℕ, Pos (o 3 t) (o 3 (1 - t)) (o 5 t) (o 5 (1 - t)) k ∧ (k = 0 ∧ Quarter t ∨ 0 < k ∧ Value 6 (5 : ℕ) (-1) 2 k t) := by
  obtain ⟨s, hs⟩ := h.sq
  rcases shape p5 (by decide) (by decide) h.pos h.lt hs h.away with q | ⟨k, a, b, k0, ab, na, ta⟩
  · exact ⟨0, quarter_orders q, Or.inl ⟨rfl, q⟩⟩
  have L := lifted (p := 5) (q := 3) (d := 6) (a0 := -1) (b0 := 2) (by decide) p3 (by decide) (by decide) (by norm_num) (Or.inl rfl) (c := 1) (by decide) (m := 4) (n := 5) (by decide) (by decide) (by norm_num)
    (fun _ => th3 1 5 (by decide) (by decide) (by norm_num)) k0
  obtain ⟨v, e1, e2, e3, e4⟩ := orders (d := 6) (a0 := -1) (b0 := 2) p5 p3 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) 1 h.pos h.lt k0 ab na ta fun u v un hv => by
    obtain ⟨rfl, rfl⟩ := other_of (Nat.prime_iff_prime_int.1 p3) (by decide) (by decide) (by decide) (by exact_mod_cast (modD k).1) (by exact_mod_cast (modD k).2) un hv
    rw [show (1 : ℤ) * (pw 6 (-1) 2 k).1 - 6 * 0 * (pw 6 (-1) 2 k).2 = (pw 6 (-1) 2 k).1 by ring]; exact L
  have O := ord_nat p3 (by decide) k0
  have O3 := fun e => o_three (k := k) e
  refine ⟨k, Or.inr (Or.inr ⟨by exact_mod_cast k0, e1, e2, e3, ?_, ⟨o 3 k, O, ?_⟩, fun e => ?_⟩), Or.inr ⟨k0, v⟩⟩
  · unfold Ord at O; push_cast at e4; omega
  · unfold Ord at O; push_cast at e4; omega
  · have := O3 e; push_cast at e4; omega

/-- **The row of `B`.** -/
theorem rowB {t : ℚ} (h : Turn' 5 3 t) : ∃ k : ℕ, Pos (o 3 t) (o 3 (1 - t)) (o 5 t) (o 5 (1 - t)) k ∧ (k = 0 ∧ Quarter t ∨ 0 < k ∧ Value 5 (3 : ℕ) (-2) 1 k t) := by
  obtain ⟨s, hs⟩ := h.sq
  rcases shape p3 (by decide) (by decide) h.pos h.lt hs h.away with q | ⟨k, a, b, k0, ab, na, ta⟩
  · exact ⟨0, quarter_orders q, Or.inl ⟨rfl, q⟩⟩
  have L := lifted (p := 3) (q := 5) (d := 5) (a0 := -2) (b0 := 1) (by decide) p5 (by decide) (by decide) (by norm_num) (Or.inr rfl) (c := 1) (by decide) (m := 2) (n := 3) (by decide) (by decide) (by norm_num)
    (fun e => absurd e (by decide)) k0
  obtain ⟨v, e1, e2, e3, e4⟩ := orders (d := 5) (a0 := -2) (b0 := 1) p3 p5 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) 1 h.pos h.lt k0 ab na ta fun u v un hv => by
    obtain ⟨rfl, rfl⟩ := other_of (Nat.prime_iff_prime_int.1 p5) (by decide) (by decide) (by decide) (by exact_mod_cast (modB k).1) (by exact_mod_cast (modB k).2) un hv
    rw [show (1 : ℤ) * (pw 5 (-2) 1 k).1 - 5 * 0 * (pw 5 (-2) 1 k).2 = (pw 5 (-2) 1 k).1 by ring]; exact L
  have O := ord_nat p5 (by decide) k0
  refine ⟨k, Or.inr (Or.inl ⟨by exact_mod_cast k0, e1, e2, e3, ?_, o 5 k, O, ?_⟩), Or.inr ⟨k0, v⟩⟩
  · unfold Ord at O; push_cast at e4; omega
  · unfold Ord at O; push_cast at e4; omega

/-- **The row of `C`.** -/
theorem rowC {t : ℚ} (h : Turn' 2 3 t) : ∃ k : ℕ, Pos (o 3 t) (o 3 (1 - t)) (o 5 t) (o 5 (1 - t)) k ∧ (k = 0 ∧ Quarter t ∨ 0 < k ∧ Value 2 (3 : ℕ) 1 2 k t) := by
  haveI := Fact.mk p5
  obtain ⟨s, hs⟩ := h.sq
  rcases shape p3 (by decide) (by decide) h.pos h.lt hs h.away with q | ⟨k, a, b, k0, ab, na, ta⟩
  · exact ⟨0, quarter_orders q, Or.inl ⟨rfl, q⟩⟩
  obtain ⟨v, e1, e2, e3, e4⟩ := orders (d := 2) (a0 := 1) (b0 := 2) p3 p5 (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) 2 h.pos h.lt k0 ab na ta fun u v un hv => by
    by_cases k3 : 3 ∣ k
    · obtain ⟨m, rfl⟩ := k3
      have m0 : 0 < m := by omega
      obtain ⟨rfl, rfl⟩ := other_of (Nat.prime_iff_prime_int.1 p5) (by decide) (by decide) (by decide) (by exact_mod_cast (modC m).1) (by exact_mod_cast (modC m).2) un hv
      rw [show (1 : ℤ) * (pw 2 1 2 (3 * m)).1 - 2 * 0 * (pw 2 1 2 (3 * m)).2 = (pw 2 1 2 (3 * m)).1 by ring, cubeC]
      have L := lifted (p := 27) (q := 5) (d := 2) (a0 := -23) (b0 := -10) (by decide) p5 (by decide) (by decide) (by norm_num) (Or.inr rfl) (c := 2) (by decide) (m := 4) (n := 27) (by decide) (by decide) (by norm_num)
        (fun e => absurd e (by decide)) m0
      have mQ : (m : ℚ) ≠ 0 := by exact_mod_cast m0.ne'
      have om : o 5 ((3 * m : ℕ) : ℚ) = o 5 (m : ℚ) := by
        have t3 : o 5 (3 : ℚ) = 0 := by have := o_zero p5 (m := 3) (n := 1) (by decide) (by decide); simpa using this
        push_cast; unfold o at *; rw [padicValRat.mul (by norm_num) mQ, t3, zero_add]
      rw [om, ← L]; congr 2; push_cast; rw [pow_mul]; norm_num
    · exfalso
      have v0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, show v ^ 2 < 1 by nlinarith [sq_nonneg u]] |> fun h : v ^ 2 = 0 => pow_eq_zero_iff two_ne_zero |>.1 h
      subst v0
      have : (u - 1) * (u + 1) = 0 := by linear_combination un
      obtain ⟨n1, n2⟩ := awayC k3
      rcases mul_eq_zero.1 this with e | e
      · have : u = 1 := by linarith
        subst this; refine n1 ?_; convert hv using 1; push_cast; ring
      · have : u = -1 := by linarith
        subst this; refine n2 ?_; convert hv using 1; push_cast; ring
  have O := ord_nat p5 (by decide) k0
  refine ⟨k, Or.inr (Or.inl ⟨by exact_mod_cast k0, e1, e2, e3, ?_, o 5 k, O, ?_⟩), Or.inr ⟨k0, v⟩⟩
  · unfold Ord at O; push_cast at e4; omega
  · unfold Ord at O; push_cast at e4; omega
end TwoPrimePentagons
