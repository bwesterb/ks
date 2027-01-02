import WeightedCircle.Equal
import Independent.Loss
import EveryRay.Slack
import TwoChoices.Table

/-!
# The function `p` (math-model 107zh, section 1) and its values (section 4)
-/

open Set

namespace LayersOfWeight

open Independent WeightedCircle

/-- **`p d = 1 - d f (π / d)`** for `d ≥ 1`, `1 - d / 2` below, with `f t = (2/π) asin (sin (t/2) / √2)`. -/
noncomputable def pp (d : ℝ) : ℝ := if 1 ≤ d then 1 - d * ft (Real.pi / d) else 1 - d / 2

theorem ft_pi : ft Real.pi = 1 / 2 := by
  have hπ := Real.pi_pos
  unfold ft th
  rw [Real.sin_pi_div_two, show (1:ℝ) / √2 = Real.sin (Real.pi / 4) by rw [Real.sin_pi_div_four]; field_simp; exact (Real.sq_sqrt (by norm_num)).symm,
    Real.arcsin_sin (by linarith) (by linarith)]
  field_simp; norm_num

theorem ft_zero : ft 0 = 0 := by simp [ft, th]

theorem ft_le_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : ft t ≤ 1 / 2 := by
  have hπ := Real.pi_pos
  have := (th_facts h0 h1).2.1
  unfold ft
  calc 2 / Real.pi * th t ≤ 2 / Real.pi * (Real.pi / 4) := by gcongr
    _ = 1 / 2 := by field_simp; norm_num

/-- The integral of `gg` against a constant. -/
theorem ft_diff {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ Real.pi) :
    gg (t / 2) / Real.pi * (t - s) ≤ ft t - ft s ∧ ft t - ft s ≤ gg (s / 2) / Real.pi * (t - s) := by
  have hπ := Real.pi_pos
  have i := fun u v => gg_cont.intervalIntegrable (μ := MeasureTheory.volume) u v
  have e : ft t - ft s = 2 / Real.pi * ∫ y in (s / 2)..(t / 2), gg y := by
    unfold ft th
    rw [← int_gg (by linarith) (by linarith), ← int_gg (by linarith) (by linarith), ← mul_sub, intervalIntegral.integral_interval_sub_left (i _ _) (i _ _)]
  have l := intervalIntegral.integral_mono_on (a := s / 2) (b := t / 2) (by linarith) intervalIntegrable_const (i _ _)
    fun y hy => gg_mono (s := t / 2) (t := y) (abs_cos_le (by linarith [hy.1]) hy.2 (by linarith [hy.2]))
  have u := intervalIntegral.integral_mono_on (a := s / 2) (b := t / 2) (by linarith) (i _ _) intervalIntegrable_const
    fun y hy => gg_mono (s := y) (t := s / 2) (abs_cos_le (by linarith) hy.1 (by linarith [hy.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at l u
  rw [e]
  constructor
  · calc gg (t / 2) / Real.pi * (t - s) = 2 / Real.pi * ((t / 2 - s / 2) * gg (t / 2)) := by field_simp
      _ ≤ _ := by gcongr
  · calc _ ≤ 2 / Real.pi * ((t / 2 - s / 2) * gg (s / 2)) := by gcongr
      _ = gg (s / 2) / Real.pi * (t - s) := by field_simp

/-- The tangent of `f`. -/
theorem tangent {T : ℝ} (T0 : 0 ≤ T) (T1 : T ≤ Real.pi) : ∃ g, 0 ≤ g ∧ g * T ≤ ft T ∧ ∀ t, 0 ≤ t → t ≤ Real.pi → ft t ≤ ft T + g * (t - T) := by
  have hπ := Real.pi_pos
  have key : ∀ t, 0 ≤ t → t ≤ Real.pi → ft t ≤ ft T + gg (T / 2) / Real.pi * (t - T) := by
    intro t t0 t1
    rcases le_total t T with h | h
    · linarith [(ft_diff t0 h T1).1]
    · linarith [(ft_diff T0 h t1).2]
  refine ⟨gg (T / 2) / Real.pi, div_nonneg (gg_nonneg _) hπ.le, ?_, key⟩
  have := key 0 le_rfl hπ.le
  rw [ft_zero] at this; linarith

/-- **A line below `p` through every point of its graph.** -/
theorem support {d : ℝ} (hd : 0 ≤ d) : ∃ A B, 0 ≤ B ∧ pp d = A - B * d ∧ ∀ e, 0 ≤ e → A - B * e ≤ pp e := by
  have hπ := Real.pi_pos
  have rng : ∀ e, 1 ≤ e → 0 ≤ Real.pi / e ∧ Real.pi / e ≤ Real.pi := fun e h => ⟨by positivity, div_le_self hπ.le h⟩
  by_cases h : 1 ≤ d
  · obtain ⟨g, g0, g1, g2⟩ := tangent (rng d h).1 (rng d h).2
    refine ⟨1 - g * Real.pi, ft (Real.pi / d) - g * (Real.pi / d), by linarith, ?_, fun e e0 => ?_⟩
    · unfold pp; rw [ite_eq_left h]; field_simp; ring
    · unfold pp
      split_ifs with he
      · have k := g2 _ (rng e he).1 (rng e he).2
        have : e * ft (Real.pi / e) ≤ e * (ft (Real.pi / d) + g * (Real.pi / e - Real.pi / d)) := by gcongr
        have e2 : e * (ft (Real.pi / d) + g * (Real.pi / e - Real.pi / d)) = (ft (Real.pi / d) - g * (Real.pi / d)) * e + g * Real.pi := by
          have : e ≠ 0 := by positivity
          field_simp; ring
        linarith
      · have k := g2 Real.pi hπ.le le_rfl
        rw [ft_pi] at k
        have he := (not_le.1 he).le
        have : 0 ≤ g * Real.pi * (1 - e) := mul_nonneg (by positivity) (by linarith)
        nlinarith
  · refine ⟨1, 1 / 2, by norm_num, by unfold pp; rw [ite_eq_right h]; ring, fun e e0 => ?_⟩
    unfold pp
    split_ifs with he
    · have := ft_le_half (rng e he).1 (rng e he).2
      nlinarith
    · linarith

/-- **`p` is convex** on `[0, ∞)`. -/
theorem pp_convex : ConvexOn ℝ (Ici 0) pp := by
  refine ⟨convex_Ici 0, fun a ha b hb s t hs ht st => ?_⟩
  simp only [smul_eq_mul]
  have ha : 0 ≤ a := ha
  have hb : 0 ≤ b := hb
  obtain ⟨A, B, -, e, h⟩ := support (d := s * a + t * b) (by positivity)
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (h a ha) hs
  have h2 := mul_le_mul_of_nonneg_left (h b hb) ht
  calc A - B * (s * a + t * b) = s * (A - B * a) + t * (A - B * b) := by linear_combination (-A) * st
    _ ≤ _ := add_le_add h1 h2

/-- **`p` decreases.** -/
theorem pp_anti : AntitoneOn pp (Ici 0) := by
  intro a ha b hb ab
  obtain ⟨A, B, B0, e, h⟩ := support (d := b) hb
  rw [e]
  exact le_trans (by have := mul_le_mul_of_nonneg_left ab B0; linarith) (h a ha)

/-- `p d > 1 - 1/√2` for all `d`; the bound by the open cap. -/
theorem pp_cap {d : ℝ} (hd : 0 ≤ d) : 1 - 1 / √2 ≤ pp d := by
  have hπ := Real.pi_pos
  obtain ⟨g, g0, -, g2⟩ := tangent le_rfl hπ.le
  have r : (1:ℝ) / 2 ≤ 1 / √2 := half_le_inv
  unfold pp
  split_ifs with h
  · have := (ft_diff le_rfl (show 0 ≤ Real.pi / d by positivity) (div_le_self hπ.le h)).2
    rw [ft_zero, zero_div, show gg 0 = 1 / √2 by unfold gg; norm_num] at this
    have : d * ft (Real.pi / d) ≤ d * (1 / √2 / Real.pi * (Real.pi / d - 0) + 0) := by gcongr; linarith
    have e : d * (1 / √2 / Real.pi * (Real.pi / d - 0) + 0) = 1 / √2 := by field_simp; ring
    linarith
  · linarith [not_le.1 h]

/-! ### Values -/

theorem root : (0.7071067:ℝ) < 1 / √2 ∧ 1 / √2 < 0.7071068 := by
  have h := c_bounds
  have e : 1 / √2 = √2 / 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    field_simp; linarith
  rw [e]; constructor <;> linarith

theorem pp_eq {d : ℝ} (h : 1 ≤ d) : pp d = 1 - 2 * d / Real.pi * Real.arcsin (Real.sin (Real.pi / (2 * d)) * (1 / √2)) := by
  unfold pp ft th
  rw [ite_eq_left h, show Real.pi / d / 2 = Real.pi / (2 * d) by field_simp]; ring_nf

/-- The lower bounds of section 4. -/
theorem pp_ge {d c L H : ℝ} (hd : 3 / 2 < d) (c0 : 0 < c) (c1 : c ≤ 0.71) (hL : 0 ≤ L) (hl : L * (2 * d) ^ 2 ≤ 3.14159 ^ 2) (hh : 3.1416 ^ 2 ≤ H * (2 * d) ^ 2)
    (k : 0 ≤ c - 0.7071068 + (0.7071068 - c ^ 3) * L / 6 - (0.7071068 - c ^ 5) * H ^ 2 / 120 - c ^ 7 * H ^ 3 / 5040) : 1 - c ≤ pp d := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  obtain ⟨r1, r2⟩ := root
  rw [pp_eq (by linarith)]
  set u := Real.pi / (2 * d) with hu
  have d0 : 0 < 2 * d := by linarith
  have u0 : 0 < u := by positivity
  have ud : u * (2 * d) = Real.pi := by rw [hu]; field_simp
  have q1 : L ≤ u ^ 2 := by
    refine le_of_mul_le_mul_right (a := (2 * d) ^ 2) ?_ (by positivity)
    rw [← mul_pow, ud]; refine hl.trans ?_; gcongr; linarith
  have q2 : u ^ 2 ≤ H := by
    refine le_of_mul_le_mul_right (a := (2 * d) ^ 2) ?_ (by positivity)
    rw [← mul_pow, ud]; refine le_trans ?_ hh; gcongr; linarith
  have u1 : u < 1.0472 := by
    rw [hu, div_lt_iff₀ d0]; nlinarith
  have s1 : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
    have hs := (CapCircles.taylor 2).2 u u0.le
    simp only [CapCircles.sinSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs; linarith
  have s0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi u0.le (by linarith)
  have c5 : c ^ 5 ≤ 0.7071068 := by
    calc c ^ 5 ≤ 0.71 ^ 5 := by gcongr
      _ ≤ _ := by norm_num
  have c3 : c ^ 3 ≤ 0.7071068 := by
    calc c ^ 3 ≤ 0.71 ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  have key : Real.sin u * (1 / √2) ≤ c * u - (c * u) ^ 3 / 6 + (c * u) ^ 5 / 120 - (c * u) ^ 7 / 5040 := by
    calc Real.sin u * (1 / √2) ≤ Real.sin u * 0.7071068 := by gcongr
      _ ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) * 0.7071068 := by gcongr
      _ ≤ _ := by
        have t1 : (0.7071068 - c ^ 3) * L ≤ (0.7071068 - c ^ 3) * u ^ 2 := by gcongr
        have t2 : (0.7071068 - c ^ 5) * (u ^ 2) ^ 2 ≤ (0.7071068 - c ^ 5) * H ^ 2 := by gcongr
        have t3 : c ^ 7 * (u ^ 2) ^ 3 ≤ c ^ 7 * H ^ 3 := by gcongr
        have f : 0 ≤ u * (c - 0.7071068 + (0.7071068 - c ^ 3) * u ^ 2 / 6 - (0.7071068 - c ^ 5) * (u ^ 2) ^ 2 / 120 - c ^ 7 * (u ^ 2) ^ 3 / 5040) :=
          mul_nonneg u0.le (by linarith)
        linarith [f]
  have a := EveryRay.arcsin_le (t := c * u) (by positivity) (by nlinarith) (by positivity) key
  have e : 2 * d / Real.pi * (c * u) = c := by rw [← ud]; field_simp
  have : 2 * d / Real.pi * Real.arcsin (Real.sin u * (1 / √2)) ≤ 2 * d / Real.pi * (c * u) := by gcongr
  linarith

/-- The upper bounds of section 4. -/
theorem pp_le {d c L H : ℝ} (hd : 3 / 2 < d) (c0 : 0 < c) (c1 : c ≤ 0.71) (hL : 0 ≤ L) (hl : L * (2 * d) ^ 2 ≤ 3.14159 ^ 2) (hh : 3.1416 ^ 2 ≤ H * (2 * d) ^ 2)
    (k : 0 ≤ 0.7071067 - c - (0.7071067 - c ^ 3) * H / 6 + (0.7071067 - c ^ 5) * L ^ 2 / 120 - 0.7071067 * H ^ 3 / 5040) : pp d ≤ 1 - c := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  obtain ⟨r1, r2⟩ := root
  rw [pp_eq (by linarith)]
  set u := Real.pi / (2 * d) with hu
  have d0 : 0 < 2 * d := by linarith
  have u0 : 0 < u := by positivity
  have ud : u * (2 * d) = Real.pi := by rw [hu]; field_simp
  have q1 : L ≤ u ^ 2 := by
    refine le_of_mul_le_mul_right (a := (2 * d) ^ 2) ?_ (by positivity)
    rw [← mul_pow, ud]; refine hl.trans ?_; gcongr; linarith
  have q2 : u ^ 2 ≤ H := by
    refine le_of_mul_le_mul_right (a := (2 * d) ^ 2) ?_ (by positivity)
    rw [← mul_pow, ud]; refine le_trans ?_ hh; gcongr; linarith
  have u1 : u < 1.0472 := by
    rw [hu, div_lt_iff₀ d0]; nlinarith
  have s1 := TwoChoices.sin_ge u0.le
  have s0 : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi u0.le (by linarith)
  have c5 : c ^ 5 ≤ 0.7071067 := by
    calc c ^ 5 ≤ 0.71 ^ 5 := by gcongr
      _ ≤ _ := by norm_num
  have c3 : c ^ 3 ≤ 0.7071067 := by
    calc c ^ 3 ≤ 0.71 ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  have key : c * u - (c * u) ^ 3 / 6 + (c * u) ^ 5 / 120 ≤ Real.sin u * (1 / √2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r1.le s0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right s1 (by norm_num))
    have t1 : (0.7071067 - c ^ 3) * u ^ 2 ≤ (0.7071067 - c ^ 3) * H := by gcongr
    have t2 : (0.7071067 - c ^ 5) * L ^ 2 ≤ (0.7071067 - c ^ 5) * (u ^ 2) ^ 2 := by gcongr
    have t3 : (u ^ 2) ^ 3 ≤ H ^ 3 := by gcongr
    have f : 0 ≤ u * (0.7071067 - c - (0.7071067 - c ^ 3) * u ^ 2 / 6 + (0.7071067 - c ^ 5) * (u ^ 2) ^ 2 / 120 - 0.7071067 * (u ^ 2) ^ 3 / 5040) :=
      mul_nonneg u0.le (by linarith)
    linarith [f]
  have y1 : Real.sin u * (1 / √2) ≤ 1 := by
    have := Real.sin_le_one u
    nlinarith
  have a := EveryRay.arcsin_ge (t := c * u) (by positivity) (by nlinarith) y1 key
  have e : 2 * d / Real.pi * (c * u) = c := by rw [← ud]; field_simp
  have : 2 * d / Real.pi * (c * u) ≤ 2 * d / Real.pi * Real.arcsin (Real.sin u * (1 / √2)) := by gcongr
  linarith

/-- **The table of section 4**, in the form used. -/
theorem table : 1 - 0.7034 ≤ pp 6 ∧ 1 - 0.69991 ≤ pp (68 / 15) ∧ 1 - 0.69785 ≤ pp 4 ∧ 1 - 0.70125 ≤ pp 5 ∧ 1 - 0.7 ≤ pp (9 / 2) ∧
    pp 4 ≤ 1 - 0.6976 ∧ pp 5 ≤ 1 - 0.7011 := by
  refine ⟨pp_ge (L := 3.14159 ^ 2 / (2 * 6) ^ 2) (H := 3.1416 ^ 2 / (2 * 6) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_ge (L := 3.14159 ^ 2 / (2 * (68 / 15)) ^ 2) (H := 3.1416 ^ 2 / (2 * (68 / 15)) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_ge (L := 3.14159 ^ 2 / (2 * 4) ^ 2) (H := 3.1416 ^ 2 / (2 * 4) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_ge (L := 3.14159 ^ 2 / (2 * 5) ^ 2) (H := 3.1416 ^ 2 / (2 * 5) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_ge (L := 3.14159 ^ 2 / (2 * (9 / 2)) ^ 2) (H := 3.1416 ^ 2 / (2 * (9 / 2)) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_le (L := 3.14159 ^ 2 / (2 * 4) ^ 2) (H := 3.1416 ^ 2 / (2 * 4) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    pp_le (L := 3.14159 ^ 2 / (2 * 5) ^ 2) (H := 3.1416 ^ 2 / (2 * 5) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num

end LayersOfWeight
