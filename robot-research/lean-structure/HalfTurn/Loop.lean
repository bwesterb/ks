import HalfTurn.Strict

/-! # Words: more than 180 degrees if the first two changes of axis are less than 90 degrees apart -/

open Real Quaternion Filter Topology

set_option linter.unnecessarySeqFocus false

namespace HalfTurn

variable {w x y z T : ℝ}

/-- `At` for a quaternion. -/
def AtQ (q : ℍ[ℝ]) (h T : ℝ) : Prop := At q.re q.imI q.imJ q.imK h T

theorem withinQ_turn0 {q : ℍ[ℝ]} {h : ℝ} : WithinQ (q * turn 0 h) T ↔ AtQ q h T := by rw [mul_turn0]; rfl

/-- Half a turn about the second axis. -/
def flipQ (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
/-- The axes renamed cyclically. -/
def cycQ (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, q.imJ, q.imK, q.imI⟩

theorem flipQ_mul (p q : ℍ[ℝ]) : flipQ (p * q) = flipQ p * flipQ q := by
  ext <;> simp [flipQ] <;> ring
theorem cycQ_mul (p q : ℍ[ℝ]) : cycQ (p * q) = cycQ p * cycQ q := by
  ext <;> simp [cycQ] <;> ring
theorem flipQ_turn (i : Fin 3) (t : ℝ) : flipQ (turn i t) = turn i (if i = 1 then t else -t) := by
  fin_cases i <;> ext <;> simp [flipQ, turn, neg_div]
theorem cycQ_turn (i : Fin 3) (t : ℝ) : cycQ (turn i t) = turn (i + 2) t := by
  fin_cases i <;> ext <;> simp [cycQ, turn]

theorem withinQ_cyc {q : ℍ[ℝ]} (h : WithinQ (cycQ q) T) : WithinQ q T := Within.cyc (Within.cyc h)

/-- The second axis goes to the third one by a quarter-turn about the first. -/
theorem at_rot {h T' : ℝ} (k : At w x (-z) y h T') : At w x y z h T' := by
  have e1 : ty (-z) y h = -tz y z h := by unfold ty tz; ring
  have e2 : tz (-z) y h = ty y z h := by unfold ty tz; ring
  unfold At at k
  rw [e1, e2] at k
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := k.low; rw [abs_neg] at this; linarith
  · have := k.zx.swap; unfold Pair at *; simpa only [mul_neg, abs_neg, neg_sq] using this
  · have := k.yz.swap; unfold Pair at *; simpa only [mul_neg, abs_neg, neg_sq] using this
  · have := k.xy.swap; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this

theorem within_rot (h : Within w x y z T) : Within w x (-z) y T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.low; rw [abs_neg]; linarith
  · have := h.zx.swap; unfold Pair at *; simpa only [mul_neg, abs_neg, neg_sq] using this
  · have := h.yz.swap; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this
  · have := h.xy.swap; unfold Pair at *; simpa only [neg_mul, mul_neg, abs_neg, neg_sq] using this

theorem axes_cases : ∀ i j : Fin 3, i ≠ j → j ≠ 0 →
    (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide

theorem axis_cases : ∀ k : Fin 3, k = 0 ∨ k + 2 = 0 ∨ k + 2 + 2 = 0 := by decide

/-- Third turn forwards about the first axis. -/
theorem slack0 {i j : Fin 3} (hij : i ≠ j) (hj : j ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| + |b| < π / 2) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), AtQ (turn i a * turn j b) h (|a| + |b| + ρ * h) := by
  have hW : WithinQ (turn i a * turn j b) (|a| + |b|) := by
    have := within_val [(i, a), (j, b)] (by rw [cost_cons, cost_one]; exact hab.le)
    rwa [cost_cons, cost_one, val_cons, val_one] at this
  have hb' : -b ≠ 0 := neg_ne_zero.2 hb
  have e : cos (-b / 2) = cos (b / 2) ∧ sin (-b / 2) = -sin (b / 2) := by rw [neg_div, cos_neg, sin_neg]; exact ⟨rfl, rfl⟩
  rcases axes_cases i j hij hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact slack_A ha hb hab (by simp [turn]) (by simp [turn]) (by simp [turn]) (by simp [turn]) hW
  · exact slack_B ha hb hab (by simp [turn]) (by simp [turn]) (by simp [turn]) (by simp [turn]) hW
  · obtain ⟨ρ, h0, h1, h2⟩ := slack_A (w := (turn 0 a * turn 2 b).re) (x := (turn 0 a * turn 2 b).imI) (y := -(turn 0 a * turn 2 b).imK)
      (z := (turn 0 a * turn 2 b).imJ) ha hb' (by rwa [abs_neg]) (by rw [e.1]; simp [turn]) (by rw [e.1]; simp [turn])
      (by rw [e.2]; simp [turn]) (by rw [e.2]; simp [turn]) (by rw [abs_neg]; exact within_rot hW)
    exact ⟨ρ, h0, h1, h2.mono fun h h3 => at_rot (by rwa [abs_neg] at h3)⟩
  · obtain ⟨ρ, h0, h1, h2⟩ := slack_B (w := (turn 1 a * turn 2 b).re) (x := (turn 1 a * turn 2 b).imI) (y := -(turn 1 a * turn 2 b).imK)
      (z := (turn 1 a * turn 2 b).imJ) ha hb' (by rwa [abs_neg]) (by rw [e.1]; simp [turn]) (by rw [e.2]; simp [turn])
      (by rw [e.2]; simp [turn]) (by rw [e.1]; simp [turn]) (by rw [abs_neg]; exact within_rot hW)
    exact ⟨ρ, h0, h1, h2.mono fun h h3 => at_rot (by rwa [abs_neg] at h3)⟩

/-- Third turn about the first axis, forwards or backwards. -/
theorem slack1 {i j : Fin 3} (hij : i ≠ j) (hj : j ≠ 0) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| + |b| < π / 2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), WithinQ (turn i a * turn j b * turn 0 (s * h)) (|a| + |b| + ρ * h) := by
  rcases hs with rfl | rfl
  · obtain ⟨ρ, h0, h1, h2⟩ := slack0 hij hj ha hb hab
    exact ⟨ρ, h0, h1, h2.mono fun h h3 => by rw [one_mul]; exact withinQ_turn0.2 h3⟩
  · have n : ∀ (i : Fin 3) (a : ℝ), |if i = 1 then a else -a| = |a| := fun i a => by split_ifs <;> simp
    have m : ∀ (i : Fin 3) {a : ℝ}, a ≠ 0 → (if i = 1 then a else -a) ≠ 0 := fun i a h => by split_ifs <;> simpa
    obtain ⟨ρ, h0, h1, h2⟩ := slack0 hij hj (m i ha) (m j hb) (by rwa [n, n])
    refine ⟨ρ, h0, h1, h2.mono fun h h3 => ?_⟩
    rw [n, n, ← flipQ_turn, ← flipQ_turn, ← flipQ_mul] at h3
    rw [neg_one_mul]
    exact withinQ_turn0.2 (at_neg _ _ _ _ _ _ h3)

/-- **Slack**: after two turns about different axes, less than 90 degrees together, a third turn about another axis
raises the bound slower than the cost. -/
theorem slack {i j k : Fin 3} (hij : i ≠ j) (hj : j ≠ k) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : |a| + |b| < π / 2)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), WithinQ (turn i a * turn j b * turn k (s * h)) (|a| + |b| + ρ * h) := by
  rcases axis_cases k with rfl | c | c
  · exact slack1 hij hj ha hb hab hs
  · obtain ⟨ρ, h0, h1, h2⟩ := slack1 (i := i + 2) (j := j + 2) (by simpa using hij) (by rw [← c]; simpa using hj) ha hb hab hs
    refine ⟨ρ, h0, h1, h2.mono fun h h3 => withinQ_cyc ?_⟩
    rwa [cycQ_mul, cycQ_mul, cycQ_turn, cycQ_turn, cycQ_turn, c]
  · obtain ⟨ρ, h0, h1, h2⟩ := slack1 (i := i + 2 + 2) (j := j + 2 + 2) (by simpa using hij) (by rw [← c]; simpa using hj) ha hb
      hab hs
    refine ⟨ρ, h0, h1, h2.mono fun h h3 => withinQ_cyc (withinQ_cyc ?_)⟩
    simpa only [cycQ_mul, cycQ_turn, c] using h3

theorem sign_abs (c : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ c = s * |c| := by
  rcases abs_choice c with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h]; ring⟩

/-- **More than 180 degrees**: the first three turns are about axes `i ≠ j ≠ k`, and the first two together less than
90 degrees. -/
theorem pi_lt_cost {i j k : Fin 3} (hij : i ≠ j) (hj : j ≠ k) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : |a| + |b| < π / 2) (l : Word) (hp : IsCycling (val ((i, a) :: (j, b) :: (k, c) :: l))) :
    π < cost ((i, a) :: (j, b) :: (k, c) :: l) := by
  by_contra hn
  push Not at hn
  have hn := le_antisymm hn (pi_le_cost _ hp)
  rw [cost_cons, cost_cons, cost_cons] at hn
  simp only at hn
  obtain ⟨s, hs, hc'⟩ := sign_abs c
  obtain ⟨ρ, h0, h1, h2⟩ := slack hij hj ha hb hab hs
  have b1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < |c| := (gt_mem_nhds (abs_pos.2 hc)).filter_mono nhdsWithin_le_nhds
  have b2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < π / 2 - (|a| + |b|) :=
    (gt_mem_nhds (sub_pos.2 hab)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, h3, h4, h5, h6⟩ := (h2.and (b1.and (b2.and self_mem_nhdsWithin))).exists
  have h6 : 0 < h := h6
  set q := turn i a * turn j b * turn k (s * h) with hq
  have q1 : normSq q = 1 := by rw [hq, map_mul, map_mul, normSq_turn, normSq_turn, normSq_turn, one_mul, one_mul]
  have hr : |c - s * h| = |c| - h := by
    conv_lhs => rw [hc', ← mul_sub, abs_mul]
    rw [abs_of_pos (sub_pos.2 h4)]
    rcases hs with rfl | rfl <;> simp
  have T0 : 0 ≤ |a| + |b| + ρ * h := by positivity
  have hpi := pi_pos
  obtain ⟨l₁, l₂, e1, e2, e3⟩ := cut_word ((k, c - s * h) :: l) (m := π / 2 - (|a| + |b| + h)) (by linarith) (by
    rw [cost_cons]; simp only [hr]; linarith)
  rw [cost_cons] at e3
  simp only [hr] at e3
  have T1 : ρ * h < h := by nlinarith
  have w1 := after_word q1 T0 h3 l₁ (by rw [e2]; linarith)
  refine no_halves (by rw [map_mul, q1, normSq_val, one_mul]) (add_nonneg T0 (cost_nonneg _)) (by rw [e2]; linarith) w1 l₂
    (by rw [e3]; linarith) ?_
  have : val ((i, a) :: (j, b) :: (k, c) :: l) = q * val l₁ * val l₂ := by
    rw [mul_assoc, ← e1, val_cons, val_cons, val_cons, val_cons, hq]
    simp only
    rw [show turn k c = turn k (s * h) * turn k (c - s * h) by rw [← turn_add, add_sub_cancel]]
    simp only [mul_assoc]
  rwa [← this]

/-! ### Cycling frames permute the axes -/

set_option maxHeartbeats 4000000 in
/-- A turn after a cycling frame is a turn about another axis before it. -/
theorem turn_mul_cycling {p : ℍ[ℝ]} (hp : IsCycling p) (i : Fin 3) :
    ∃ (j : Fin 3) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t, turn i t * p = p * turn j (s * t) := by
  have r : ∀ a : ℝ, a ^ 2 = 1 / 4 → a = 1 / 2 ∨ a = -(1 / 2) := fun a h => by
    have : (a - 1 / 2) * (a + 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    exacts [Or.inl (by linarith), Or.inr (by linarith)]
  obtain ⟨p0, p1, p2, p3⟩ := p
  obtain ⟨h0, h1, h2, h3⟩ := hp
  simp only at h0 h1 h2 h3
  have o : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have m : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  rcases r _ h0 with rfl | rfl <;> rcases r _ h1 with rfl | rfl <;> rcases r _ h2 with rfl | rfl <;>
    rcases r _ h3 with rfl | rfl <;> fin_cases i <;>
    first
    | (refine ⟨0, 1, o, fun t => ?_⟩; ext <;> simp [turn] <;> ring1)
    | (refine ⟨1, 1, o, fun t => ?_⟩; ext <;> simp [turn] <;> ring1)
    | (refine ⟨2, 1, o, fun t => ?_⟩; ext <;> simp [turn] <;> ring1)
    | (refine ⟨0, -1, m, fun t => ?_⟩; ext <;> simp [turn, neg_div] <;> ring1)
    | (refine ⟨1, -1, m, fun t => ?_⟩; ext <;> simp [turn, neg_div] <;> ring1)
    | (refine ⟨2, -1, m, fun t => ?_⟩; ext <;> simp [turn, neg_div] <;> ring1)

/-- Two turns of less than 90 degrees never give a cycling frame. -/
theorem not_two {i j : Fin 3} (hij : i ≠ j) {a b : ℝ} (ha : a ≠ 0) (ha' : |a| < π / 2)
    (hp : IsCycling (turn i a * turn j b)) : False := by
  obtain ⟨h1, h2, -, -⟩ := half_bounds ha ha'
  have h3 := pow_lt_pow_left₀ h2 h1.le two_ne_zero
  rw [sq_abs] at h3
  have key : (cos (a / 2) * cos (b / 2)) ^ 2 = 1 / 4 → (sin (a / 2) * cos (b / 2)) ^ 2 = 1 / 4 → False := by
    intro k1 k2
    have k3 : (cos (a / 2) ^ 2 - sin (a / 2) ^ 2) * cos (b / 2) ^ 2 = 0 := by linear_combination k1 - k2
    rcases mul_eq_zero.1 k3 with k | k
    · linarith
    · rw [mul_pow, k, mul_zero] at k1; norm_num at k1
  obtain ⟨p0, p1, p2, p3⟩ := hp
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  all_goals simp [turn] at p0 p1 p2 p3
  all_goals first | exact key (by simpa using p0) (by simpa using p1) | exact key (by simpa using p0) (by simpa using p2) |
    exact key (by simpa using p0) (by simpa using p3)

/-- **More than 180 degrees for a loop**: the first three turns are about axes `i ≠ j ≠ k` and all three are less than
90 degrees.  (The loop is started again a little before the first change of axis.) -/
theorem loop_lt {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hb' : |b| < π / 2) (l : Word) (hp : IsCycling (val ((i, a) :: (j, b) :: (k, c) :: l))) :
    π < cost ((i, a) :: (j, b) :: (k, c) :: l) := by
  obtain ⟨m, m0, m1⟩ := exists_between (lt_min (abs_pos.2 ha) (sub_pos.2 hb'))
  have m2 := lt_of_lt_of_le m1 (min_le_left _ _)
  have m3 := lt_of_lt_of_le m1 (min_le_right _ _)
  obtain ⟨s, s1, s2⟩ := cut_turn a m0.le m2.le
  obtain ⟨i', e, he, h⟩ := turn_mul_cycling hp i
  have h := h (a - s)
  set X := val ((i, s) :: (j, b) :: (k, c) :: l) with hX
  have e1 : val ((i, a) :: (j, b) :: (k, c) :: l) = turn i (a - s) * X := by
    rw [hX, val_cons, val_cons (i, s), ← mul_assoc]
    simp only
    rw [← turn_add, sub_add_cancel]
  have e2 : val ((i, s) :: (j, b) :: (k, c) :: (l ++ [(i', e * (a - s))])) = val ((i, a) :: (j, b) :: (k, c) :: l) := by
    have h1 : val ((i, s) :: (j, b) :: (k, c) :: (l ++ [(i', e * (a - s))])) = X * turn i' (e * (a - s)) := by
      rw [hX, ← val_one i', ← val_append]; rfl
    rw [h1]
    have h2 : turn i (a - s) * (X * turn i' (e * (a - s))) = turn i (a - s) * val ((i, a) :: (j, b) :: (k, c) :: l) := by
      rw [h, e1, mul_assoc]
    have h3 : star (turn i (a - s)) * turn i (a - s) = 1 := by rw [star_mul_self, normSq_turn]; simp
    have h4 := congrArg (fun q => star (turn i (a - s)) * q) h2
    simp only [← mul_assoc] at h4
    rwa [h3, one_mul, one_mul] at h4
  have h5 := pi_lt_cost (a := s) hij hjk (by rw [← abs_pos, s1]; exact m0) hb hc (by rw [s1]; linarith)
    (l ++ [(i', e * (a - s))]) (by rw [e2]; exact hp)
  have e3 : |e * (a - s)| = |a| - m := by rw [abs_mul, s2]; rcases he with rfl | rfl <;> simp
  simp only [cost_cons, cost_append, cost_nil, e3, s1] at h5 ⊢
  linarith

end HalfTurn
