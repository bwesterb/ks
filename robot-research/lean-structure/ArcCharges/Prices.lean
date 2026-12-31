import ArcCharges.Count
import OddRings.Main

/-!
# The prices of A and H

`fan_le`, `fan_lt`: lines `y 0, ..., y k` with `y 0 ⟂ y k`: the steps add up to at least (more than) a quarter-turn.  This is H.
`all_A`: the bound of OddRings (060d) for the arcs A of an odd ring, for every sign of the product.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings Real

namespace ArcCharges

/-! ### Two steps -/

theorem angle_signs (a b : E) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ lineAngle a b = InnerProductGeometry.angle a (s • b) := by
  unfold lineAngle
  rcases min_choice (InnerProductGeometry.angle a b) (InnerProductGeometry.angle a (-b)) with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩

theorem lineAngle_le_angle (a b : E) {s : ℝ} (hs : s = 1 ∨ s = -1) : lineAngle a b ≤ InnerProductGeometry.angle a (s • b) := by
  rcases hs with rfl | rfl
  · rw [one_smul]; exact min_le_left _ _
  · rw [neg_one_smul]; exact min_le_right _ _

theorem lineAngle_sign (a b : E) {s : ℝ} (hs : s = 1 ∨ s = -1) : lineAngle (s • a) b = lineAngle a b := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, lineAngle, lineAngle, InnerProductGeometry.angle_neg_neg, min_comm]
    congr 1
    rw [InnerProductGeometry.angle_neg_left, InnerProductGeometry.angle_neg_right]

/-- Two vectors at right angles to two different lines are parallel. -/
theorem parallel_of_orth {b c p q : E} (hb : b ≠ 0) (hp : p ≠ 0) (hbc : ¬Parallel b c) (pb : ⟪p, b⟫_ℝ = 0) (pc : ⟪p, c⟫_ℝ = 0)
    (qb : ⟪q, b⟫_ℝ = 0) (qc : ⟪q, c⟫_ℝ = 0) : Parallel p q := by
  have bb : ⟪b, b⟫_ℝ ≠ 0 := fun h => hb (inner_self_eq_zero.1 h)
  have pp : ⟪p, p⟫_ℝ ≠ 0 := fun h => hp (inner_self_eq_zero.1 h)
  set d := c - (⟪c, b⟫_ℝ / ⟪b, b⟫_ℝ) • b with hd
  have d0 : d ≠ 0 := fun h => hbc ⟨_, sub_eq_zero.1 h⟩
  have db : ⟪d, b⟫_ℝ = 0 := by rw [hd, inner_sub_left, real_inner_smul_left]; field_simp; ring
  have pd : ⟪p, d⟫_ℝ = 0 := by rw [hd, inner_sub_right, real_inner_smul_right, pb, pc]; ring
  have qd : ⟪q, d⟫_ℝ = 0 := by rw [hd, inner_sub_right, real_inner_smul_right, qb, qc]; ring
  have hA : IsAxes ![p, b, d] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | rwa [real_inner_comm]
  refine ⟨⟪q, p⟫_ℝ / ⟪p, p⟫_ℝ, ?_⟩
  rw [← sub_eq_zero]
  refine hA.eq_zero fun i => ?_
  rw [inner_sub_left, real_inner_smul_left]
  fin_cases i
  · show ⟪q, p⟫_ℝ - _ * ⟪p, p⟫_ℝ = 0
    field_simp; ring
  · show ⟪q, b⟫_ℝ - _ * ⟪p, b⟫_ℝ = 0
    rw [qb, pb]; ring
  · show ⟪q, d⟫_ℝ - _ * ⟪p, d⟫_ℝ = 0
    rw [qd, pd]; ring

/-- **Two steps about different pivots are not on one great circle**: the triangle inequality is strict. -/
theorem two_steps {a b c p q : E} (hb : b ≠ 0) (hp : p ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (pb : ⟪p, b⟫_ℝ = 0) (qb : ⟪q, b⟫_ℝ = 0)
    (qc : ⟪q, c⟫_ℝ = 0) (hpq : ¬Parallel p q) (hab : ¬Parallel a b) (hbc : ¬Parallel b c) :
    lineAngle a c < lineAngle a b + lineAngle b c := by
  refine lt_of_le_of_ne (lineAngle_triangle a b c) fun he => hpq ?_
  obtain ⟨s, hs, e1⟩ := angle_signs a b
  obtain ⟨t, ht, e2⟩ := angle_signs (s • b) c
  rw [lineAngle_sign b c hs] at e2
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have t0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have h1 := lineAngle_le_angle a c ht
  have h2 := InnerProductGeometry.angle_le_angle_add_angle a (s • b) (t • c)
  have h3 : InnerProductGeometry.angle a (t • c) = InnerProductGeometry.angle a (s • b) + InnerProductGeometry.angle (s • b) (t • c) :=
    le_antisymm h2 (by rw [← e1, ← e2, ← he]; exact h1)
  have h4 := lineAngle_le a c
  rcases (InnerProductGeometry.angle_eq_angle_add_angle_iff (smul_ne_zero s0 hb)).1 h3 with h | h
  · exfalso
    rw [h3, ← e1, ← e2, ← he] at h
    linarith [pi_pos]
  · obtain ⟨k, l, h⟩ := Submodule.mem_span_pair.1 h
    have h : (k : ℝ) • a + ((l : ℝ) * t) • c = s • b := by rw [mul_smul]; exact h
    have l0 : (l : ℝ) * t ≠ 0 := by
      intro z
      rw [z, zero_smul, add_zero] at h
      exact hab ⟨s⁻¹ * k, by rw [mul_smul, h, smul_smul, inv_mul_cancel₀ s0, one_smul]⟩
    have pc : ⟪p, c⟫_ℝ = 0 := by
      have := congrArg (fun z => ⟪p, z⟫_ℝ) h
      simp only [inner_add_right, real_inner_smul_right, pa, pb, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_left l0
    exact parallel_of_orth hb hp hbc pb pc qb qc

/-! ### Fans: the charge H -/

theorem chain_le (y : ℕ → E) : ∀ k, 0 < k → lineAngle (y 0) (y k) ≤ ∑ j ∈ Finset.range k, lineAngle (y j) (y (j + 1))
  | 0, h => absurd h (lt_irrefl _)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [Finset.sum_range_succ]
    exact (lineAngle_triangle _ (y (k + 1)) _).trans (add_le_add (chain_le y (k + 1) (Nat.succ_pos _)) le_rfl)

/-- **A line that is moved to a line at a right angle turns by at least 90 degrees.** -/
theorem fan_le {y : ℕ → E} {k : ℕ} (hk : 0 < k) (h : ⟪y 0, y k⟫_ℝ = 0) : π / 2 ≤ ∑ j ∈ Finset.range k, lineAngle (y j) (y (j + 1)) := by
  rw [← lineAngle_orth h]; exact chain_le y k hk

/-- **More than 90 degrees**, if the first two steps are not 0 and have different pivots `p`, `q`. -/
theorem fan_lt {y : ℕ → E} {k : ℕ} (hk : 2 ≤ k) (h : ⟪y 0, y k⟫_ℝ = 0) {p q : E} (h1 : y 1 ≠ 0) (hp : p ≠ 0)
    (p0 : ⟪p, y 0⟫_ℝ = 0) (p1 : ⟪p, y 1⟫_ℝ = 0) (q1 : ⟪q, y 1⟫_ℝ = 0) (q2 : ⟪q, y 2⟫_ℝ = 0) (hpq : ¬Parallel p q)
    (h01 : ¬Parallel (y 0) (y 1)) (h12 : ¬Parallel (y 1) (y 2)) : π / 2 < ∑ j ∈ Finset.range k, lineAngle (y j) (y (j + 1)) := by
  have s := two_steps h1 hp p0 p1 q1 q2 hpq h01 h12
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', ← lineAngle_orth h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [add_comm] using s
  · have := chain_le (fun j => y (j + 2)) n hn
    have t := lineAngle_triangle (y 0) (y 2) (y (n + 2))
    simp only [zero_add] at this ⊢
    have e : ∑ j ∈ Finset.range n, lineAngle (y (j + 1 + 1)) (y (j + 1 + 1 + 1)) = ∑ j ∈ Finset.range n, lineAngle (y (j + 2)) (y (j + 1 + 2)) := rfl
    rw [e]; linarith

/-! ### Rings: from a charge to a sequence with a period -/

variable {V : Type*} {x : V → E} {c : Charge V}

theorem Charge.at_add_len (c : Charge V) (i : ℕ) : c.at (i + c.len) = c.at i := by unfold Charge.at; rw [Nat.add_mod_right]

/-- The turn at the ray after `i`. -/
noncomputable def step (x : V → E) (c : Charge V) (i : ℕ) : ℝ := lineAngle (x (c.at i)) (x (c.at (i + 2)))

theorem step_per (i : ℕ) : step x c (i + c.len) = step x c i := by
  unfold step; rw [c.at_add_len, show i + c.len + 2 = i + 2 + c.len by ring, c.at_add_len]

theorem length_turnAt (hm : 0 < c.len) (i : ℕ) : (c.turnAt false i).length x = step x c (i + (c.len - 1)) := by
  unfold Turn.length Charge.turnAt step
  simp only [Bool.false_eq_true, ite_false]
  rw [show i + (c.len - 1) + 2 = i + 1 + c.len by omega, c.at_add_len]

theorem sum_map_range (f : ℕ → ℝ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem lengths_A (hk : c.kind = .A) (hm : 0 < c.len) : lengths x c.turns = ∑ i ∈ Finset.range c.len, step x c i := by
  unfold lengths Charge.turns
  rw [hk]
  simp only [List.map_map]
  rw [← OddRings.sum_shift (f := step x c) step_per (c.len - 1), sum_map_range]
  exact Finset.sum_congr rfl fun i _ => length_turnAt hm i

theorem lengths_H (hk : c.kind = .H) (hm : 0 < c.len) :
    lengths x c.turns = ∑ j ∈ Finset.range (c.len / 2), step x c (c.len - 1 + 2 * j) := by
  unfold lengths Charge.turns
  rw [hk]
  simp only [List.map_map]
  rw [sum_map_range]
  exact Finset.sum_congr rfl fun i _ => by
    show (c.turnAt false (2 * i)).length x = _
    rw [length_turnAt hm, add_comm]

/-- The unit vectors of the ring, for the library OddRings. -/
noncomputable def units (x : V → E) (c : Charge V) (i : ℕ) : E := (‖x (c.at i)‖⁻¹ : ℝ) • x (c.at i)

theorem om_units {a b : E} : OddRings.om ((‖a‖⁻¹ : ℝ) • a) ((‖b‖⁻¹ : ℝ) • b) = lineAngle a b := by
  rw [lineAngle_eq, OddRings.om]
  congr 1
  rw [← sqrt_sq_eq_abs]
  congr 1
  unfold cosSq
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_inv]
  ring

theorem units_seq (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) : OddRings.Seq c.len (units x c) := by
  refine ⟨fun i => by unfold units; rw [c.at_add_len], fun i => ?_, fun i => ?_⟩
  · unfold units; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 i))]
  · unfold units; rw [real_inner_smul_left, real_inner_smul_right, h]; ring

/-- **All arcs A of an odd ring** (060d, without a condition on signs): at least `m · best m`, with
`best m = arccos (2 cos (π/m) - 1)`. -/
theorem all_A (hm : Odd c.len) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) :
    c.len * OddRings.best c.len ≤ ∑ i ∈ Finset.range c.len, step x c i := by
  have hs := units_seq h0 h
  have : NeZero c.len := ⟨hm.pos.ne'⟩
  let r : ZMod c.len → E := fun j => units x c j.val
  have e : ∀ i : ℕ, r (i : ZMod c.len) = units x c i := fun i => by
    show units x c _ = _
    unfold units Charge.at; rw [ZMod.val_natCast, Nat.mod_mod]
  have hr : OddRings.IsRing c.len r := by
    refine ⟨hm, fun i => hs.unit _, fun i => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod c.len) = i := ⟨i.val, ZMod.natCast_zmod_val i⟩
    have : ((n : ZMod c.len) + 1) = ((n + 1 : ℕ) : ZMod c.len) := by push_cast; rfl
    rw [this, e, e]; exact hs.orth n
  have b := (OddRings.bounds hr).2.1
  rw [OddRings.sum_zmod] at b
  refine b.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← OddRings.W_turn]
  unfold OddRings.W step
  simp only [e]
  exact (om_units).le

/-! ### The numbers 115 and 114 -/

/-- If `cos` of a smaller angle is larger... : a lower bound for `best m` from an upper bound for `2 cos (π/m) - 1`. -/
theorem lt_best {m : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) (h : 2 * cos (π / m) - 1 < cos t) (hl : -1 ≤ 2 * cos (π / m) - 1) :
    t < OddRings.best m := by
  unfold OddRings.best
  rw [← arccos_cos h0 h1]
  exact arccos_lt_arccos hl h (cos_le_one _)

/-- Half angles: a lower bound for the cosine of `t`. -/
theorem cos_low_half {t a : ℝ} (h : a ≤ cos (t / 2)) (ha : 0 ≤ a) : 2 * a ^ 2 - 1 ≤ cos t := by
  have e : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  rw [e]; have := pow_le_pow_left₀ ha h 2; linarith

theorem cos_up_half {t a : ℝ} (h : cos (t / 2) ≤ a) (h0 : 0 ≤ cos (t / 2)) : cos t ≤ 2 * a ^ 2 - 1 := by
  have e : cos t = 2 * cos (t / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  rw [e]; have := pow_le_pow_left₀ h0 h 2; linarith

theorem best_five : 115 * π / 400 < OddRings.best 5 := by
  have p := pi_pos
  have p1 := pi_lt_d6
  refine lt_best (by positivity) (by linarith) ?_ ?_
  · rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, cos_pi_div_five]
    have s : √5 < 2.23607 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    have a0 : 0.9996016 ≤ cos (115 * π / 400 / 2 / 2 / 2 / 2 / 2) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos)
      nlinarith
    have a1 := cos_low_half (a := 0.9996016) a0 (by norm_num)
    have a2 := cos_low_half (a := 0.9984067) (le_trans (by norm_num) a1) (by norm_num)
    have a3 := cos_low_half (a := 0.9936318) (le_trans (by norm_num) a2) (by norm_num)
    have a4 := cos_low_half (a := 0.9746083) (le_trans (by norm_num) a3) (by norm_num)
    have a5 := cos_low_half (a := 0.8997226) (le_trans (by norm_num) a4) (by norm_num)
    norm_num at a5 ⊢
    linarith
  · rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]
    linarith [cos_nonneg_of_neg_pi_div_two_le_of_le (x := π / 5) (by linarith) (by linarith)]

theorem best_seven : 114 * π / 560 < OddRings.best 7 := by
  have p := pi_pos
  have p1 := pi_lt_d6
  have p2 := pi_gt_d6
  refine lt_best (by positivity) (by linarith) ?_ ?_
  · rw [show ((7 : ℕ) : ℝ) = 7 by norm_num]
    have b0 : cos (π / 7 / 2 / 2) ≤ 0.993720 := by
      have h := (abs_le.1 (cos_bound (x := π / 7 / 2 / 2) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
      rw [abs_of_nonneg (by positivity)] at h
      have h1 : 0.1121997 ≤ π / 7 / 2 / 2 := by linarith
      have h2 : π / 7 / 2 / 2 ≤ 0.1122 := by linarith
      have h3 := pow_le_pow_left₀ (by norm_num) h1 2
      have h4 := pow_le_pow_left₀ (by positivity) h2 4
      norm_num at h3 h4 ⊢; linarith
    have nn : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → 0 ≤ cos t := fun t h1 h2 => cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
    have b1 := cos_up_half b0 (nn _ (by positivity) (by linarith))
    have b2 := cos_up_half (a := 0.974959) (b1.trans (by norm_num)) (nn _ (by positivity) (by linarith))
    have a0 : 0.9992011 ≤ cos (114 * π / 560 / 2 / 2 / 2 / 2) := by
      refine le_trans ?_ (one_sub_sq_div_two_le_cos)
      nlinarith
    have a1 := cos_low_half a0 (by norm_num)
    have a2 := cos_low_half (a := 0.9968056) (le_trans (by norm_num) a1) (by norm_num)
    have a3 := cos_low_half (a := 0.9872428) (le_trans (by norm_num) a2) (by norm_num)
    have a4 := cos_low_half (a := 0.9492966) (le_trans (by norm_num) a3) (by norm_num)
    norm_num at b2 a4 ⊢
    linarith
  · rw [show ((7 : ℕ) : ℝ) = 7 by norm_num]
    linarith [cos_nonneg_of_neg_pi_div_two_le_of_le (x := π / 7) (by linarith) (by linarith)]

/-- **Prices of A**: 115 for five rays, 114 for seven, 113 for every odd length (`2√2 = 113.13.../40` is the infimum). -/
theorem price_A {m : ℕ} (hm : 3 ≤ m) : ((if m = 5 then 115 else if m = 7 then 114 else 113 : ℕ) : ℝ) / 40 * (π / 2) < m * OddRings.best m := by
  split_ifs with h h
  · subst h; have := best_five; push_cast; linarith
  · subst h; have := best_seven; push_cast; linarith
  · have h1 := OddRings.best_gt hm
    have s : 1.4125 < √2 := lt_sqrt_of_sq_lt (by norm_num)
    have := pi_pos
    push_cast; nlinarith

/-- A ring has at least three places. -/
theorem three_le (hm : Odd c.len) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) : 3 ≤ c.len := by
  obtain ⟨n, e, hn⟩ := (units_seq h0 h).pos hm
  omega

theorem cost_A (hk : c.kind = .A) (hm : Odd c.len) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) :
    (c.price : ℝ) / 40 * (π / 2) < lengths x c.turns := by
  rw [lengths_A hk hm.pos]
  refine lt_of_lt_of_le ?_ (all_A hm h0 h)
  have := price_A (three_le hm h0 h)
  unfold Charge.price; rw [hk]; exact this

/-- **The price of H**, not strict: no condition besides the ring. -/
theorem cost_H_le (hk : c.kind = .H) (hm : Odd c.len) (h0 : ∀ i, x (c.at i) ≠ 0) (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) :
    (c.price : ℝ) / 40 * (π / 2) ≤ lengths x c.turns := by
  have m3 := three_le hm h0 h
  obtain ⟨n, hn⟩ := hm
  rw [lengths_H hk (by omega)]
  have e : ⟪x (c.at (c.len - 1 + 2 * 0)), x (c.at (c.len - 1 + 2 * (c.len / 2)))⟫_ℝ = 0 := by
    rw [show c.len - 1 + 2 * (c.len / 2) = c.len - 2 + c.len by omega, c.at_add_len, real_inner_comm]
    have := h (c.len - 2)
    rwa [show c.len - 2 + 1 = c.len - 1 + 2 * 0 by omega] at this
  have := fan_le (y := fun j => x (c.at (c.len - 1 + 2 * j))) (k := c.len / 2) (by omega) e
  unfold Charge.price; rw [hk]
  norm_num
  exact this

/-- **The price of H**, strict. -/
theorem cost_H (hk : c.kind = .H) (hm : Odd c.len) (m5 : 5 ≤ c.len) (h0 : ∀ i, x (c.at i) ≠ 0)
    (h : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0) (hs : ∀ i, ¬Parallel (x (c.at i)) (x (c.at (i + 2)))) :
    (c.price : ℝ) / 40 * (π / 2) < lengths x c.turns := by
  obtain ⟨n, hn⟩ := hm
  rw [lengths_H hk (by omega)]
  have e : ⟪x (c.at (c.len - 1 + 2 * 0)), x (c.at (c.len - 1 + 2 * (c.len / 2)))⟫_ℝ = 0 := by
    rw [show c.len - 1 + 2 * (c.len / 2) = c.len - 2 + c.len by omega, c.at_add_len, real_inner_comm]
    have := h (c.len - 2)
    rwa [show c.len - 2 + 1 = c.len - 1 + 2 * 0 by omega] at this
  have h' : ∀ i, ⟪x (c.at (i + 1)), x (c.at i)⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact h i
  have := fan_lt (y := fun j => x (c.at (c.len - 1 + 2 * j))) (k := c.len / 2) (by omega) e (p := x (c.at (c.len - 1 + 1)))
    (q := x (c.at (c.len - 1 + 1 + 2))) (h0 _) (h0 _) (h' _) (h _) (h' (c.len - 1 + 2)) (h (c.len - 1 + 3)) (hs _) (hs _) (hs _)
  unfold Charge.price; rw [hk]
  norm_num
  exact this

end ArcCharges
