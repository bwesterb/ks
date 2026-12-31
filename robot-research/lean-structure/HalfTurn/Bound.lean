import HalfTurn.Step

/-! # Words of turns: a cycling frame costs at least 180 degrees -/

open Real Quaternion

set_option linter.unnecessarySeqFocus false

namespace HalfTurn

/-- `Within` for a quaternion. -/
def WithinQ (q : ℍ[ℝ]) (T : ℝ) : Prop := Within q.re q.imI q.imJ q.imK T

theorem mul_turn0 (q : ℍ[ℝ]) (t : ℝ) : q * turn 0 t = ⟨tw q.re q.imI t, tx q.re q.imI t, ty q.imJ q.imK t, tz q.imJ q.imK t⟩ := by
  ext <;> simp [turn, tw, tx, ty, tz] <;> ring

theorem mul_turn1 (q : ℍ[ℝ]) (t : ℝ) : q * turn 1 t = ⟨tw q.re q.imJ t, tz q.imK q.imI t, tx q.re q.imJ t, ty q.imK q.imI t⟩ := by
  ext <;> simp [turn, tw, tx, ty, tz] <;> ring

theorem mul_turn2 (q : ℍ[ℝ]) (t : ℝ) : q * turn 2 t = ⟨tw q.re q.imK t, ty q.imI q.imJ t, tz q.imI q.imJ t, tx q.re q.imK t⟩ := by
  ext <;> simp [turn, tw, tx, ty, tz] <;> ring

variable {w x y z T : ℝ}

theorem Pair.swap {a b c : ℝ} (h : Pair w a b c T) : Pair w b a c T := by
  unfold Pair at *; rwa [mul_comm b a, add_comm]

theorem Within.cyc (h : Within w x y z T) : Within w y z x T := ⟨by linarith [h.low], h.yz, h.zx, h.xy⟩

/-- Half a turn about the second axis changes two signs. -/
theorem Within.flip (h : Within w x y z T) : Within w (-x) y (-z) T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_neg, abs_neg]; exact h.low
  · have := h.xy; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this
  · have := h.yz; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this
  · have := h.zx; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this

/-- Turning backwards is turning forwards after the half turn. -/
theorem at_neg (w x y z h T' : ℝ) (k : At w (-x) y (-z) h T') : At w x y z (-h) T' := by
  have k := Within.flip k
  have e1 : tw w (-x) h = tw w x (-h) := by unfold tw; rw [neg_div, cos_neg, sin_neg]; ring
  have e2 : -tx w (-x) h = tx w x (-h) := by unfold tx; rw [neg_div, cos_neg, sin_neg]; ring
  have e3 : ty y (-z) h = ty y z (-h) := by unfold ty; rw [neg_div, cos_neg, sin_neg]; ring
  have e4 : -tz y (-z) h = tz y z (-h) := by unfold tz; rw [neg_div, cos_neg, sin_neg]; ring
  rw [e1, e2, e3, e4] at k
  exact k

theorem step_abs {t : ℝ} (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (T0 : 0 ≤ T) (T1 : T + |t| ≤ π / 2)
    (hW : Within w x y z T) : At w x y z t (T + |t|) := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at T1 ⊢; exact step_x h1 T0 h T1 hW
  · rw [abs_of_nonpos h] at T1 ⊢
    have := at_neg _ _ _ _ _ _ (step_x (by linarith [neg_sq x, neg_sq z]) T0 (neg_nonneg.2 h) T1 hW.flip)
    rwa [neg_neg] at this

/-- **One turn about any axis.** -/
theorem step {q : ℍ[ℝ]} {i : Fin 3} {t : ℝ} (h1 : normSq q = 1) (T0 : 0 ≤ T) (T1 : T + |t| ≤ π / 2)
    (hW : WithinQ q T) : WithinQ (q * turn i t) (T + |t|) := by
  rw [normSq_def'] at h1
  fin_cases i
  · show WithinQ (q * turn 0 t) _
    rw [mul_turn0]; exact step_abs h1 T0 T1 hW
  · show WithinQ (q * turn 1 t) _
    rw [mul_turn1]; exact (step_abs (by linarith) T0 T1 hW.cyc).cyc.cyc
  · show WithinQ (q * turn 2 t) _
    rw [mul_turn2]; exact (step_abs (by linarith) T0 T1 hW.cyc.cyc).cyc

theorem start : WithinQ 1 0 := by
  refine ⟨?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;> simp

/-! ### Words -/

theorem normSq_turn (i : Fin 3) (t : ℝ) : normSq (turn i t) = 1 := by
  rw [normSq_def']; fin_cases i <;> simp [turn]

theorem turn_add (i : Fin 3) (s t : ℝ) : turn i (s + t) = turn i s * turn i t := by
  have e : (s + t) / 2 = s / 2 + t / 2 := by ring
  fin_cases i <;> ext <;> simp [turn, e, cos_add, sin_add] <;> ring

theorem star_turn (i : Fin 3) (t : ℝ) : star (turn i t) = turn i (-t) := by
  fin_cases i <;> ext <;> simp [turn, neg_div]

theorem val_nil : val [] = 1 := rfl
theorem cost_nil : cost [] = 0 := rfl
theorem val_cons (a : Fin 3 × ℝ) (l : Word) : val (a :: l) = turn a.1 a.2 * val l := by simp [val]
theorem cost_cons (a : Fin 3 × ℝ) (l : Word) : cost (a :: l) = |a.2| + cost l := by simp [cost]
theorem val_append (l m : Word) : val (l ++ m) = val l * val m := by simp [val]
theorem cost_append (l m : Word) : cost (l ++ m) = cost l + cost m := by simp [cost]
theorem val_one (i : Fin 3) (t : ℝ) : val [(i, t)] = turn i t := by simp [val]
theorem cost_one (i : Fin 3) (t : ℝ) : cost [(i, t)] = |t| := by simp [cost]

theorem cost_nonneg (l : Word) : 0 ≤ cost l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [cost_cons]; positivity

theorem normSq_val (l : Word) : normSq (val l) = 1 := by
  induction l with
  | nil => simp [val_nil]
  | cons a l ih => rw [val_cons, map_mul, ih, normSq_turn, one_mul]

/-- The word that undoes `l`. -/
def undo (l : Word) : Word := (l.map fun a => (a.1, -a.2)).reverse

theorem val_undo (l : Word) : val (undo l) = star (val l) := by
  induction l with
  | nil => simp [undo, val_nil]
  | cons a l ih =>
    have : undo (a :: l) = undo l ++ [(a.1, -a.2)] := by simp [undo]
    rw [this, val_append, ih, val_one, val_cons, star_mul, star_turn]

theorem cost_undo (l : Word) : cost (undo l) = cost l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : undo (a :: l) = undo l ++ [(a.1, -a.2)] := by simp [undo]
    rw [this, cost_append, ih, cost_one, cost_cons, abs_neg, add_comm]

/-- After a word the bound has grown by its cost. -/
theorem after_word {q : ℍ[ℝ]} (h1 : normSq q = 1) (T0 : 0 ≤ T) (hW : WithinQ q T) (l : Word) (hl : T + cost l ≤ π / 2) :
    WithinQ (q * val l) (T + cost l) := by
  induction l generalizing q T with
  | nil => rw [val_nil, cost_nil, mul_one, add_zero]; exact hW
  | cons a l ih =>
    rw [cost_cons, ← add_assoc] at hl ⊢
    have := cost_nonneg l
    rw [val_cons, ← mul_assoc]
    exact ih (by rw [map_mul, h1, normSq_turn, one_mul]) (by positivity) (step h1 T0 (by linarith) hW) hl

/-- **Every frame reached at a cost of at most 90 degrees.** -/
theorem within_val (l : Word) (hl : cost l ≤ π / 2) : WithinQ (val l) (cost l) := by
  have := after_word (map_one _) le_rfl start l (by rwa [zero_add])
  rwa [one_mul, zero_add] at this

/-- A turn can be cut at any point. -/
theorem cut_turn (t : ℝ) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ |t|) : ∃ s, |s| = m ∧ |t - s| = |t| - m := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at h1 ⊢
    exact ⟨m, abs_of_nonneg h0, abs_of_nonneg (by linarith)⟩
  · rw [abs_of_nonpos h] at h1 ⊢
    exact ⟨-m, by rw [abs_neg, abs_of_nonneg h0], by rw [abs_of_nonpos (by linarith)]; ring⟩

/-- A word can be cut at any cost. -/
theorem cut_word (l : Word) {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ cost l) :
    ∃ l₁ l₂, val l = val l₁ * val l₂ ∧ cost l₁ = m ∧ cost l₂ = cost l - m := by
  induction l generalizing m with
  | nil => rw [cost_nil] at h1; exact ⟨[], [], by simp [val_nil], by rw [cost_nil]; linarith, by rw [cost_nil]; linarith⟩
  | cons a l ih =>
    rw [cost_cons] at h1 ⊢
    rcases le_total m |a.2| with h | h
    · obtain ⟨s, h2, h3⟩ := cut_turn a.2 h0 h
      refine ⟨[(a.1, s)], (a.1, a.2 - s) :: l, ?_, by rw [cost_one, h2], by rw [cost_cons]; simp only [h3]; ring⟩
      rw [val_one, val_cons, val_cons, ← mul_assoc, ← turn_add, add_sub_cancel]
    · obtain ⟨l₁, l₂, h2, h3, h4⟩ := ih (m := m - |a.2|) (by linarith) (by linarith)
      exact ⟨a :: l₁, l₂, by rw [val_cons, val_cons, h2, mul_assoc], by rw [cost_cons, h3]; ring, by rw [h4]; ring⟩

/-! ### The two halves of the way -/

/-- The first part of `Within`, seen from the two ends of the way. -/
theorem opposite {p : ℍ[ℝ]} (hp : IsCycling p) (q : ℍ[ℝ]) (hq : 0 ≤ q.re - |q.imI| - |q.imJ| - |q.imK|) :
    (star p * q).re - |(star p * q).imI| - |(star p * q).imJ| - |(star p * q).imK| ≤
      -(q.re - |q.imI| - |q.imJ| - |q.imK|) := by
  have s : ∀ a : ℝ, a ^ 2 = 1 / 4 → a = 1 / 2 ∨ a = -(1 / 2) := fun a h => by
    have : (a - 1 / 2) * (a + 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨w, x, y, z⟩ := q
  obtain ⟨h0, h1, h2, h3⟩ := hp
  simp only at h0 h1 h2 h3 hq
  simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
  have x1 := le_abs_self x
  have x2 := neg_abs_le x
  have y1 := le_abs_self y
  have y2 := neg_abs_le y
  have z1 := le_abs_self z
  have z2 := neg_abs_le z
  generalize |x| = X at *
  generalize |y| = Y at *
  generalize |z| = Z at *
  have t : ∀ a : ℝ, a ^ 2 = 1 / 4 → -(2 * a) = 1 ∨ -(2 * a) = -1 := fun a h => by
    rcases s a h with rfl | rfl <;> norm_num
  have b1 := fun a : ℝ => sign_le (x := a) (t _ h1)
  have b2 := fun a : ℝ => sign_le (x := a) (t _ h2)
  have b3 := fun a : ℝ => sign_le (x := a) (t _ h3)
  refine (sub_le_sub (sub_le_sub (sub_le_sub_left (b1 _) _) (b2 _)) (b3 _)).trans ?_
  clear b1 b2 b3 t
  rcases s _ h1 with rfl | rfl <;> rcases s _ h2 with rfl | rfl <;> rcases s _ h3 with rfl | rfl <;>
    rcases s _ h0 with rfl | rfl <;> linarith

/-- The two halves exclude each other: if the first one stays below its bound 90 degrees, the second one costs more
than 90 degrees. -/
theorem no_halves {q : ℍ[ℝ]} (h1 : normSq q = 1) (T0 : 0 ≤ T) (T1 : T < π / 2) (hW : WithinQ q T) (l : Word)
    (hl : cost l ≤ π / 2) (hp : IsCycling (q * val l)) : False := by
  have e : star (q * val l) * q = val (undo l) := by
    rw [star_mul, mul_assoc, star_mul_self, h1, val_undo]; simp
  have a := within_val (undo l) (by rwa [cost_undo])
  have b := (wall_nonneg (by rw [cost_undo]; exact cost_nonneg l) (by rwa [cost_undo])).trans a.low
  rw [← e] at b
  have c : 0 < cos (T / 2) - sin (T / 2) := by
    have h2 := wall_nonneg T0 T1.le
    refine lt_of_le_of_ne h2 fun h => ?_
    have h3 := pi_pos
    have h4 := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ T / 2) (by linarith : π / 4 ≤ π) (by linarith)
    have h5 := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ T / 2) (by linarith : π / 4 ≤ π / 2)
      (by linarith)
    rw [cos_pi_div_four] at h4
    rw [sin_pi_div_four] at h5
    linarith
  have d := opposite hp q (c.le.trans hW.low)
  linarith [hW.low]

/-- **At least 180 degrees.**  A sequence of turns about current axes that ends with every axis on the first line of
another one costs at least 180 degrees. -/
theorem pi_le_cost (l : Word) (hp : IsCycling (val l)) : π ≤ cost l := by
  by_contra hn
  push Not at hn
  have := cost_nonneg l
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := cut_word l (m := cost l / 2) (by linarith) (by linarith)
  rw [h1] at hp
  exact no_halves (normSq_val l₁) (cost_nonneg l₁) (by linarith) (within_val l₁ (by linarith)) l₂ (by linarith) hp

end HalfTurn
