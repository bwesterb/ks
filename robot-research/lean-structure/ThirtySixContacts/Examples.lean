import ThirtySixContacts.Main

/-!
# Controls

`turn_point`: the inequality of `TurnLocal` holds at a point with all four angles `π/8` (hence it is not contradictory there), and
`turn_region`: at all angles with `Q₁(α₁) + Q₁(α₂) ≤ 29760` and `s ≥ tu`.  `turn_not_trivial`: with `17000` in place of `29760` it is
false, so the hypothesis is not trivially true.  `PP_ge`: `P(α, β) ≥ M(X, Y)`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace
open TriangleRules (E)

namespace ThirtySixContacts

open Polygon (Frame)
open Mates (at')
open PatternRule (dir)
open TwoWinners (gapF Win)
open TwoAverages (h0 h0_num K kv kT K_table K_nonneg Cand BothA BeatA Ang mem_Ang pair_h0)
open TenRequired (hD hD_pos FI Fv cosI cosI_ok)
open ExceptionalTurn (price rew)

/-- `TurnLocal` with another constant. -/
def TurnBound (C : ℝ) : Prop :=
  ∀ α₁ α₂ β₁ β₂ s : ℝ, 0 < α₁ → α₁ ≤ π / 4 → 0 < α₂ → α₂ ≤ π / 4 → 0 < β₁ → β₁ ≤ π / 4 → 0 < β₂ → β₂ ≤ π / 4 →
    (s = cos (α₁ + α₂) ∨ s = |sin (α₁ - α₂)|) → 0 < s →
      PP α₁ β₁ + PP α₂ β₂ - 400 * rew s (tan β₂) (tan β₁) ≤ C

example : TurnLocal ↔ TurnBound 29760 := Iff.rfl

lemma tri_nonneg {θ φ : ℝ} (p0 : 0 < φ) (h1 : θ < π / 2) : 0 ≤ tri θ φ := by
  have hπ := pi_pos
  unfold tri
  split_ifs with h
  · have a := (triH_facts p0 h h1).1
    have b : tan (φ / 2) < tan (θ / 2) := tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
    have := sub_pos.2 b
    positivity
  · exact le_rfl

lemma loss_nonneg {α β : ℝ} (a0 : 0 < α) (a1 : α ≤ π / 4) (b0 : 0 < β) (b1 : β ≤ π / 4) : 0 ≤ loss α β := by
  have hπ := pi_pos
  unfold loss
  have := tri_nonneg (θ := α) b0 (by linarith)
  have := tri_nonneg (θ := α) (φ := π / 2 - β) (by linarith) (by linarith)
  have := tri_nonneg (θ := π / 2 - α) b0 (by linarith)
  have := tri_nonneg (θ := π / 2 - α) (φ := π / 2 - β) (by linarith) (by linarith)
  linarith

lemma XX_mem (t : ℝ) : 0 ≤ XX t ∧ XX t ≤ 1 := ⟨sq_nonneg _, by unfold XX; rw [sq_le_one_iff_abs_le_one]; exact abs_cos_le_one _⟩

lemma PP_le {α β : ℝ} (a0 : 0 < α) (a1 : α ≤ π / 4) (b0 : 0 < β) (b1 : β ≤ π / 4) : PP α β ≤ Q1 α := by
  have := loss_nonneg a0 a1 b0 b1
  have := price_le (XX_mem α).2 (XX_mem β).1
  unfold PP EE; linarith

/-- A region where the hypothesis is a theorem. -/
theorem turn_region {α₁ α₂ β₁ β₂ s : ℝ} (a0 : 0 < α₁) (a1 : α₁ ≤ π / 4) (c0 : 0 < α₂) (c1 : α₂ ≤ π / 4) (b0 : 0 < β₁) (b1 : β₁ ≤ π / 4)
    (d0 : 0 < β₂) (d1 : β₂ ≤ π / 4) (hs : tan β₂ * tan β₁ ≤ s) (hQ : Q1 α₁ + Q1 α₂ ≤ 29760) :
    PP α₁ β₁ + PP α₂ β₂ - 400 * rew s (tan β₂) (tan β₁) ≤ 29760 := by
  have := PP_le a0 a1 b0 b1
  have := PP_le c0 c1 d0 d1
  unfold ExceptionalTurn.rew
  rw [ite_eq_right (not_lt.2 hs)]; linarith

lemma Q1_eighth : Q1 (π / 8) ≤ 13950 := by
  have hπ := pi_pos
  have q := Q1_eq (t := π / 8) (by linarith) (by linarith)
  have a := b_grid (show 60 ≤ 240 by norm_num)
  have b := b_grid (show 180 ≤ 240 by norm_num)
  have e := (abs_le.1 (eI_ok 60)).1
  have hh := (abs_le.1 h0_num).2
  rw [show ((60 : ℕ) : ℝ) * hD = π / 8 by unfold hD; push_cast; ring] at a e
  rw [show ((180 : ℕ) : ℝ) * hD = π / 2 - π / 8 by unfold hD; push_cast; ring] at b
  have c := (Int.cast_le (R := ℝ)).2 (show 10 ^ 14 * (BT.getD 60 0 + BT.getD 180 0) - eI 60 ≤ 343975 * 10 ^ 18 by decide +kernel)
  push_cast at c
  unfold bv at a b
  linarith

lemma tan8 : 0 < tan (π / 8) ∧ tan (π / 8) ≤ 1 / 2 := by
  have hπ := pi_pos
  obtain ⟨h0, -, h2, -⟩ := half_facts (θ := π / 4) (by linarith) (by linarith)
  rw [show π / 4 / 2 = π / 8 by ring] at h0 h2
  rw [cos_pi_div_four, sin_pi_div_four] at h2
  have r1 : 1.4 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  exact ⟨h0, by nlinarith⟩

lemma s_eighth : √2 / 2 = cos (π / 8 + π / 8) := by rw [← cos_pi_div_four]; congr 1; ring

/-- The hypothesis holds at the point `α₁ = α₂ = β₁ = β₂ = π/8`, `s = cos(π/4)`. -/
theorem turn_point : PP (π / 8) (π / 8) + PP (π / 8) (π / 8) - 400 * rew (cos (π / 8 + π / 8)) (tan (π / 8)) (tan (π / 8)) ≤ 29760 := by
  have hπ := pi_pos
  have := Q1_eighth
  have r : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have r1 : 1.4 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have r2 : √2 ≤ 1.5 := sqrt_le_iff.2 (by norm_num)
  refine turn_region (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ (by linarith)
  rw [← s_eighth]; nlinarith [tan8.1, tan8.2]

/-! ### Not trivially true -/

lemma exists_frame : ∃ a b c : E, Frame a b c := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  exact ⟨B 0, B 1, B 2, B.norm_eq_one _, B.norm_eq_one _, B.norm_eq_one _, B.inner_eq_zero (by decide), B.inner_eq_zero (by decide),
    B.inner_eq_zero (by decide)⟩

lemma turned {a b c : E} (h : Frame a b c) (t : ℝ) : Frame a (at' b c t) (at' b c (t + π / 2)) :=
  ⟨h.na, (at_norm h t).1, (at_norm h _).1, (at_norm h t).2, (at_norm h _).2, by
    rw [inner_atat h, show t - (t + π / 2) = -(π / 2) by ring, cos_neg, cos_pi_div_two]⟩

/-- **`P(α, β) ≥ M(X, Y)`**: a probability is at least 0. -/
theorem PP_ge {α β : ℝ} (a0 : 0 < α) (a1 : α ≤ π / 4) (b0 : 0 < β) (b1 : β ≤ π / 4) : price (XX α) (XX β) ≤ PP α β := by
  have hπ := pi_pos
  obtain ⟨a, b, c, h⟩ := exists_frame
  have m1 : Marks [α] := ⟨by simp, by simp; constructor <;> linarith⟩
  have m0 : Marks [] := ⟨by simp, by simp⟩
  have an : Ang [α].toFinset ([] : List ℝ).toFinset = {α} := by ext t; simp [mem_Ang]
  -- the first experiment
  have f := turned h α
  have f' : Frame (at' b c α) a (at' b c (α + π / 2)) := ⟨f.nb, f.na, f.nc, by rw [real_inner_comm]; exact f.ab, f.bc, f.ac⟩
  have t := triangleLoss a b c (at' b c α) _ _ h (turned f' β) f.ab α β a0 a1 b0 b1 (by
      have := inner_atat h α 0
      rw [show at' b c 0 = b by simp [at'], sub_zero] at this
      rw [this, cos_two_mul]; ring) (by
      have := inner_atat f' 0 β
      rw [show at' a (at' b c (α + π / 2)) 0 = a by simp [at'], zero_sub, cos_neg] at this
      rw [this, cos_two_mul]; ring)
  have one := beat_eq h m1 m0
  rw [an] at one
  simp only [gapSum] at one
  rw [sub_zero, sub_zero, gapF_half] at one
  have le1 := t.trans (measureReal_mono (μ := dir) (s₂ := BeatA a b c {α}) fun p hp => ⟨hp.1.1, hp.1.2, α, by simp, hp.2.1⟩)
  -- the second experiment
  have two := both_ge h m1 m0
  rw [an] at two
  simp only [ends, ite_eq_right (List.cons_ne_nil _ _), ite_eq_left, List.headD_cons, List.getLastD_cons, List.getLastD_nil] at two
  have le2 : dir.real (BothA a b c {α}) ≤ h0 := by
    rw [← pair_h0 h α]
    refine measureReal_mono ?_
    rintro p ⟨h1, -, t, ht, h2⟩
    rw [Finset.mem_singleton] at ht
    exact ⟨h1, ht ▸ h2⟩
  unfold PP Q1
  linarith

lemma PP_fourth : 15900 ≤ PP (π / 4) (π / 4) := by
  have hπ := pi_pos
  have l : loss (π / 4) (π / 4) = 0 := by
    have : π / 2 - π / 4 = π / 4 := by ring
    unfold loss tri; rw [this]; simp
  have x : XX (π / 4) = 0 := by unfold XX; rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two]; norm_num
  have g := gap_low
  have hh := (abs_le.1 h0_num).1
  have k := (abs_le.1 (K_table (show 120 ≤ 240 by norm_num))).2
  have v : kv 120 = 16181031051 / 10 ^ 12 := by unfold kv; rw [show kT.getD 120 0 = 16181031051 by decide +kernel]; norm_num
  have d : dd (π / 4) ≤ 2 * (K ((120 : ℕ) * (hD / 2)) / π) := by
    have p := K_nonneg (y := π / 4) (by linarith)
    rw [dd_eq (by linarith) (by linarith), show ((120 : ℕ) : ℝ) * (hD / 2) = π / 4 / 2 by unfold hD; push_cast; ring, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hπ.le
  rw [v] at k
  unfold PP EE
  rw [l, x]
  unfold Q1 EE
  rw [x, show π / 2 - π / 4 = π / 4 by ring]
  have : price 0 0 = -481.25 := by unfold ExceptionalTurn.price ExceptionalTurn.JXY; norm_num
  rw [this]; linarith

/-- **Not trivially true**: with `17000` in place of `29760` the statement is false. -/
theorem turn_not_trivial : ¬TurnBound 17000 := by
  intro H
  have hπ := pi_pos
  have s : (1 / 2 : ℝ) = cos (π / 4 + π / 12) := by rw [← cos_pi_div_three]; congr 1; ring
  have h := H (π / 4) (π / 12) (π / 4) (π / 8) (1 / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (Or.inl s) (by norm_num)
  have r : √2 ≤ 1.5 := sqrt_le_iff.2 (by norm_num)
  have a := PP_fourth
  have b := PP_ge (α := π / 12) (β := π / 8) (by linarith) (by linarith) (by linarith) (by linarith)
  have x : XX (π / 12) = 3 / 4 := by
    unfold XX; rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six, div_pow, sq_sqrt (by norm_num)]; norm_num
  have y : XX (π / 8) = 1 / 2 := by
    unfold XX; rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
  have p : price (3 / 4) (1 / 2) ≥ 1200 := by unfold ExceptionalTurn.price ExceptionalTurn.JXY; norm_num
  rw [x, y] at b
  unfold ExceptionalTurn.rew at h
  rw [ite_eq_right (by rw [tan_pi_div_four, not_lt]; linarith [tan8.2])] at h
  linarith

/-- The gap formula for no blockers on the circle of the two mates: a ray wins its base with the probability `1/3`. -/
example {a b c : E} (h : Frame a b c) : dir.real (Wins a b c {0, π / 2}) = 1 / 3 := by
  have hπ := pi_pos
  rw [gapFormula a b c h {0, π / 2} ⟨0, by simp⟩ (by
    intro s hs t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith)]
  have := GG_pair h 0
  rw [add_zero] at this
  rw [this]; norm_num

end ThirtySixContacts
