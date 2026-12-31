import SignedOrders.Statement

/-!
# The lemma and the five rules

READ THIS.  `param`: with `P = |xᵢyᵢ|`, `Q = |xⱼyⱼ|`, `R = |xₖyₖ|` one has `P = Q + R`; for `t = Q / R` the three quantities are `log t`, `log (1 + t)` and `log t - log (1 + t)`, all strictly increasing in `t`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace SignedOrders

theorem inner_co (b : Frame) (v w : E) : ⟪v, w⟫_ℝ = co b v 0 * co b w 0 + co b v 1 * co b w 1 + co b v 2 * co b w 2 := by
  rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three]; simp only [co, real_inner_comm]

theorem inner_cyc (b : Frame) (i : Fin 3) (v w : E) : ⟪v, w⟫_ℝ = co b v i * co b w i + co b v (i + 1) * co b w (i + 1) + co b v (i + 2) * co b w (i + 2) := by
  rw [inner_co b]; fin_cases i <;> simp <;> ring

variable {b : Frame} {i a : Fin 3} {x y z w : E}

theorem l_sub (h : Interior b x) (i : Fin 3) : l b i x = Real.log |co b x (i + 1)| - Real.log |co b x (i + 2)| := by
  rw [l, abs_div, Real.log_div (abs_ne_zero.2 (h _)) (abs_ne_zero.2 (h _))]

/-- The three sum to zero. -/
theorem l_zero (h : Interior b x) (i : Fin 3) : l b i x + l b (i + 1) x + l b (i + 2) x = 0 := by
  rw [l_sub h, l_sub h, l_sub h, show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i by omega, show i + 2 + 1 = i by omega, show i + 2 + 2 = i + 1 by omega]; ring

theorem three (i a : Fin 3) : a = i ∨ a = i + 1 ∨ a = i + 2 := by omega
theorem ne1 (i : Fin 3) : i + 1 ≠ i := by omega
theorem ne2 (i : Fin 3) : i + 2 ≠ i := by omega

/-- **One parameter.** -/
theorem param (h : Pair b i x y) : ∃ t : ℝ, 0 < t ∧ l b i x + l b i y = Real.log t ∧ -(l b (i + 1) x + l b (i + 1) y) = Real.log (1 + t) ∧ -(l b (i + 2) x + l b (i + 2) y) = Real.log t - Real.log (1 + t) := by
  have o := h.perp
  rw [inner_cyc b i] at o
  obtain ⟨e1, e2⟩ := h.exc
  have X := h.left; have Y := h.right
  have p0 := mul_ne_zero (X i) (Y i); have p1 := mul_ne_zero (X (i + 1)) (Y (i + 1)); have p2 := mul_ne_zero (X (i + 2)) (Y (i + 2))
  have lg : ∀ a, Real.log |co b x a| + Real.log |co b y a| = Real.log |co b x a * co b y a| := fun a => by rw [abs_mul, Real.log_mul (abs_ne_zero.2 (X a)) (abs_ne_zero.2 (Y a))]
  have L0 := lg i; have L1 := lg (i + 1); have L2 := lg (i + 2)
  rw [l_sub X, l_sub Y, l_sub X, l_sub Y, l_sub X, l_sub Y, show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i by omega, show i + 2 + 1 = i by omega, show i + 2 + 2 = i + 1 by omega]
  generalize co b x i * co b y i = P at *
  generalize co b x (i + 1) * co b y (i + 1) = q at *
  generalize co b x (i + 2) * co b y (i + 2) = r at *
  have s : |P| = |q| + |r| := by
    rcases lt_or_gt_of_ne p0 with k | k
    · have q0 : 0 < q := pos_of_mul_neg_right e1 k.le
      have r0 : 0 < r := pos_of_mul_neg_right e2 k.le
      rw [abs_of_neg k, abs_of_pos q0, abs_of_pos r0]; linarith
    · have q0 : q < 0 := neg_of_mul_neg_right e1 k.le
      have r0 : r < 0 := neg_of_mul_neg_right e2 k.le
      rw [abs_of_pos k, abs_of_neg q0, abs_of_neg r0]; linarith
  have q0 := abs_pos.2 p1; have r0 := abs_pos.2 p2
  have e : 1 + |q| / |r| = |P| / |r| := by rw [s]; field_simp; ring
  refine ⟨|q| / |r|, div_pos q0 r0, ?_, ?_, ?_⟩
  · rw [Real.log_div q0.ne' r0.ne']; linarith
  · rw [e, Real.log_div (abs_ne_zero.2 p0) r0.ne']; linarith
  · rw [e, Real.log_div (abs_ne_zero.2 p0) r0.ne', Real.log_div q0.ne' r0.ne']; linarith

/-- The three increasing functions. -/
theorem mono {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (Real.log s < Real.log t ↔ s < t) ∧ (Real.log (1 + s) < Real.log (1 + t) ↔ s < t) ∧ (Real.log s - Real.log (1 + s) < Real.log t - Real.log (1 + t) ↔ s < t) := by
  refine ⟨Real.log_lt_log_iff hs ht, by rw [Real.log_lt_log_iff (by linarith) (by linarith)]; constructor <;> intro <;> linarith, ?_⟩
  rw [← Real.log_div hs.ne' (by linarith), ← Real.log_div ht.ne' (by linarith), Real.log_lt_log_iff (by positivity) (by positivity), div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro <;> nlinarith

/-- The order of the sums is the order of the parameters. -/
theorem order (h : Pair b i x y) (h' : Pair b i z w) : ∃ s t : ℝ, ∀ a, (Q b i a x y < Q b i a z w ↔ s < t) ∧ (Q b i a z w < Q b i a x y ↔ t < s) := by
  obtain ⟨s, s0, s1, s2, s3⟩ := param h; obtain ⟨t, t0, t1, t2, t3⟩ := param h'
  refine ⟨s, t, fun a => ?_⟩
  have m := mono s0 t0; have m' := mono t0 s0
  rcases three i a with rfl | rfl | rfl
  · simp only [Q, ite_true]; rw [s1, t1]; exact ⟨m.1, m'.1⟩
  · simp only [Q, ne1, ite_false]; rw [s2, t2]; exact ⟨m.2.1, m'.2.1⟩
  · simp only [Q, ne2, ite_false]; rw [s3, t3]; exact ⟨m.2.2, m'.2.2⟩

theorem eq_of_order {p q s t : ℝ} (h : (p < q ↔ s < t) ∧ (q < p ↔ t < s)) : p = q ↔ s = t := by
  rw [le_antisymm_iff, le_antisymm_iff (a := s), ← not_lt, ← not_lt, ← not_lt (a := t), ← not_lt (a := s), h.1, h.2]

/-- **The lemma.** -/
theorem sameOrder : SameOrder := fun b i x y z w h h' a a' => by
  obtain ⟨s, t, o⟩ := order h h'
  exact ⟨(o a).1.trans (o a').1.symm, (eq_of_order (o a)).trans (eq_of_order (o a')).symm⟩

theorem expSum : ExpSum := fun b i x y h => by
  obtain ⟨t, t0, -, h2, h3⟩ := param h
  rw [h3, show l b (i + 1) x + l b (i + 1) y = -Real.log (1 + t) by linarith, Real.exp_neg, Real.exp_sub, Real.exp_log t0, Real.exp_log (by linarith)]
  have : 1 + t ≠ 0 := by linarith
  field_simp

theorem rule1 : Rule1 := fun b i x y h => by
  obtain ⟨t, t0, -, h2, h3⟩ := param h
  have a : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  have c : Real.log t < Real.log (1 + t) := Real.log_lt_log t0 (by linarith)
  constructor <;> linarith

theorem lv_flip (b : Frame) (a : Fin 3) (v : E) (m : Bool) : lv b a v (!m) = -lv b a v m := by cases m <;> simp [lv]

theorem lv_zero (h : Interior b x) (m : Bool) {a a' a'' : Fin 3} (h1 : a ≠ a') (h2 : a'' ≠ a) (h3 : a'' ≠ a') : lv b a x m + lv b a' x m + lv b a'' x m = 0 := by
  have e := l_zero h 0
  have : l b a x + l b a' x + l b a'' x = 0 := by
    simp only [zero_add] at e
    fin_cases a <;> fin_cases a' <;> fin_cases a'' <;> simp_all <;> linarith
  cases m <;> simp only [lv, ite_true, ite_false, Bool.false_eq_true] <;> linarith

theorem rule3 : Rule3 := fun b x y m m' a a' a'' X Y h1 h2 h3 => by
  have e := lv_zero X m h1 h2 h3; have f := lv_zero Y m' h1 h2 h3
  exact ⟨fun _ _ => by linarith, fun _ _ => by linarith, fun _ _ => by linarith⟩

/-- The sum of the two signed summands. -/
theorem Q_lv (b : Frame) (i a : Fin 3) (x y : E) : Q b i a x y = lv b a x (side i a) + lv b a y (side i a) := by
  by_cases h : a = i
  · simp [Q, lv, side, h]
  · simp [Q, lv, side, h]; ring

theorem rule4 : Rule4 := fun b i a x y z w h h' h1 h2 a' => by
  have k := (sameOrder b i x y z w h h' a a').2
  have k' := (sameOrder b i z w x y h' h a a').1
  have le : Q b i a x y ≤ Q b i a z w := by rw [Q_lv, Q_lv]; linarith
  refine ⟨not_lt.1 fun c => absurd (k'.2 c) (not_lt.2 le), ?_⟩
  rw [← k, Q_lv, Q_lv]
  exact ⟨fun e => ⟨by linarith, by linarith⟩, fun e => by rw [e.1, e.2]⟩

theorem rule5 : Rule5 := fun b i a a' x y z w h h' => by
  have k := sameOrder b i x y z w h h' a' a
  rw [Q_lv b i a, Q_lv b i a] at k
  refine ⟨fun lt le => by have := k.1.1 lt; linarith, fun e => ?_⟩
  have := k.2.1 e
  exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

end SignedOrders
